#include "tree_sitter/parser.h"

#include <stddef.h>
#include <string.h>

enum Token {
  QUANTITY_UNIT,
  INTERVAL_UNIT,
  TYPE_UNIT,
  WHERE_GAP,
  INCLUDE_GAP,
  ERROR_RECOVERY,
};

static bool digit(int32_t ch) { return ch >= '0' && ch <= '9'; }

static bool word_char(int32_t ch) {
  if (ch < 128)
    return (ch >= 'A' && ch <= 'Z') || (ch >= 'a' && ch <= 'z') || ch == '_' ||
           digit(ch);
  static const wchar_t greek[] = L"αβγδεζηθικλμνξπρστυφχψωΓΔΘΛΞΠΣΦΨΩ";
  for (size_t i = 0; greek[i]; i++)
    if (ch == greek[i])
      return true;
  return false;
}

static bool horizontal_space(int32_t ch) {
  return ch == ' ' || ch == '\t';
}

static bool whitespace(int32_t ch) {
  return horizontal_space(ch) || ch == '\r' || ch == '\n';
}

static bool scan_word(TSLexer *lexer, char *word, size_t capacity) {
  size_t length = 0;
  while (word_char(lexer->lookahead) && length < capacity - 1) {
    // Every unit and contextual word is ASCII. Never truncate a Greek letter.
    if (lexer->lookahead >= 128)
      return false;
    word[length++] = (char)lexer->lookahead;
    lexer->advance(lexer, false);
  }
  word[length] = '\0';
  return length != 0 && !word_char(lexer->lookahead);
}

static bool scan_symbol(TSLexer *lexer) {
  // Kept in sync with the embedded std.core by the Rust editor grammar test.
  static const char *const units[] = {
      "1",     "m",    "km",    "um",   "nm",    "cm",     "mm",    "fm",
      "AU",    "pc",   "kpc",   "Mpc",  "s",     "ms",     "us",    "ns",
      "d",     "yr",   "Gyr",   "Hz",   "kHz",   "MHz",    "GHz",   "kg",
      "g",     "Msun", "J",     "erg",  "eV",    "meV",    "keV",   "MeV",
      "GeV",   "TeV",  "mag",   "K",    "mK",    "uK",     "arcsec", "mas",
      "uas",   "deg",  "rad",   "N",    "W",     "Pa",     "A",     "C",
      "V",     "Ohm",  "T",     "gauss", "barn", "mbarn",  "ubarn", "nbarn",
      "pbarn", "fbarn", "Jy",   "mJy",  "kJy",   "mol"};
  char symbol[8];
  if (!scan_word(lexer, symbol, sizeof(symbol)))
    return false;
  for (size_t i = 0; i < sizeof(units) / sizeof(*units); i++) {
    if (strcmp(symbol, units[i]) == 0)
      return true;
  }
  return false;
}

static bool scan_power(TSLexer *lexer) {
  if (lexer->lookahead != '^')
    return true;
  lexer->advance(lexer, false);
  if (lexer->lookahead == '-')
    lexer->advance(lexer, false);
  if (!digit(lexer->lookahead))
    return false;
  do {
    lexer->advance(lexer, false);
  } while (digit(lexer->lookahead));
  return true;
}

static bool scan_clause_gap(TSLexer *lexer, enum Token token) {
  lexer->mark_end(lexer);
  while (horizontal_space(lexer->lookahead)) {
    lexer->advance(lexer, false);
  }
  int32_t first = lexer->lookahead;
  if (first == '-' && token == WHERE_GAP) {
    lexer->advance(lexer, false);
    return lexer->lookahead != '-';
  }
  if (lexer->eof(lexer) || first == '\r' || first == '\n' || first == ':' ||
      first == '}' || first == 0x2208) {
    return false;
  }
  if (!word_char(first) || digit(first))
    return token == WHERE_GAP || first == 0x221e;

  char word[8];
  if (!scan_word(lexer, word, sizeof(word)))
    return true;
  if (strcmp(word, "in") == 0 || strcmp(word, "def") == 0 ||
      strcmp(word, "predict") == 0 || strcmp(word, "assume") == 0)
    return false;
  return token == INCLUDE_GAP || strcmp(word, "from") != 0;
}

void *tree_sitter_plumb_external_scanner_create(void) { return NULL; }

void tree_sitter_plumb_external_scanner_destroy(void *payload) {
  (void)payload;
}

unsigned tree_sitter_plumb_external_scanner_serialize(void *payload,
                                                      char *buffer) {
  (void)payload;
  (void)buffer;
  return 0;
}

void tree_sitter_plumb_external_scanner_deserialize(void *payload,
                                                    const char *buffer,
                                                    unsigned length) {
  (void)payload;
  (void)buffer;
  (void)length;
}

bool tree_sitter_plumb_external_scanner_scan(void *payload, TSLexer *lexer,
                                             const bool *valid) {
  (void)payload;
  if (valid[ERROR_RECOVERY])
    return false;

  // A contextual clause head can also be a theory parameter name.
  if (valid[WHERE_GAP] || valid[INCLUDE_GAP]) {
    enum Token token = valid[WHERE_GAP] ? WHERE_GAP : INCLUDE_GAP;
    lexer->result_symbol = (TSSymbol)token;
    return scan_clause_gap(lexer, token);
  }

  // A trailing Gaussian unit applies to both the center and sigma.
  enum Token token = valid[INTERVAL_UNIT]   ? INTERVAL_UNIT
                     : valid[QUANTITY_UNIT] ? QUANTITY_UNIT
                                            : TYPE_UNIT;
  if (!valid[token])
    return false;

  // A suffix stays on the same line. A reciprocal suffix also needs a gap
  // before the slash or the explicit 1/ prefix.
  bool gap = false;
  while (token == TYPE_UNIT ? whitespace(lexer->lookahead)
                            : horizontal_space(lexer->lookahead)) {
    gap = true;
    lexer->advance(lexer, true);
  }
  bool reciprocal = token == QUANTITY_UNIT &&
                    (lexer->lookahead == '/' || lexer->lookahead == '1');
  if (reciprocal) {
    if (!gap)
      return false;
    if (lexer->lookahead == '1')
      lexer->advance(lexer, false);
    if (lexer->lookahead != '/')
      return false;
    lexer->advance(lexer, false);
    if (digit(lexer->lookahead))
      return false;
  }
  if (!scan_symbol(lexer))
    return false;

  // A dotted name or call can follow arithmetic division. A bare type head
  // can also start a parameterized type or a dotted type argument.
  if ((reciprocal || token == TYPE_UNIT) && lexer->lookahead != '^' &&
      lexer->lookahead != '/' && lexer->lookahead != '*') {
    lexer->mark_end(lexer);
    while (whitespace(lexer->lookahead)) {
      lexer->advance(lexer, false);
    }
    if (lexer->lookahead == '.' || lexer->lookahead == '[' ||
        (reciprocal && lexer->lookahead == '(')) {
      return false;
    }
    lexer->result_symbol = (TSSymbol)token;
    return true;
  }

  if (!scan_power(lexer))
    return false;
  lexer->mark_end(lexer);
  while (lexer->lookahead == '/' || lexer->lookahead == '*') {
    lexer->advance(lexer, false);
    if (digit(lexer->lookahead) || !scan_symbol(lexer) || !scan_power(lexer))
      break;
    lexer->mark_end(lexer);
  }

  lexer->result_symbol = (TSSymbol)token;
  return true;
}
