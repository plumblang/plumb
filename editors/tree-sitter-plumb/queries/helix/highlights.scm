(identifier) @variable
(number) @constant.numeric
(unit) @type
(string) @string
(escape_sequence) @constant.character.escape
(comment) @comment

(type name: (identifier) @type)
(assumption_kind (identifier) @type)
(observable_type "Vector" @type)

(definition name: (identifier) @function)
(condition_declaration name: (identifier) @function)
(rule_declaration name: (identifier) @function)
(call_expression function: (path (identifier) @function .))
(fold_expression function: (path (identifier) @function .))
(method_clause method: (identifier) @function)

(parameter name: (identifier) @variable.parameter)
(theory_parameter name: (identifier) @variable.parameter)
(transform_clause parameter: (identifier) @variable.parameter)
(fold_expression parameter: (identifier) @variable.parameter)
(quantified_proposition parameter: (identifier) @variable.parameter)
(named_argument name: (identifier) @variable.other.member)
(table_declaration column: (identifier) @variable.other.member)
(index_expression column: (string) @variable.other.member)

(convention_declaration name: (identifier) @constant)
(expect_clause verdict: (identifier) @constant)
((identifier) @constant.builtin
  (#match? @constant.builtin "^(inf|∞)$"))

[
  "import" "role" "roles" "assumption" "assumptions" "catalogue" "release"
  "artifact" "table" "convention" "nuisance" "measurement" "inference"
  "prediction" "correlated" "theory" "extends" "predict" "rule" "def"
  "condition" "fit" "claim" "compare" "scope" "audit" "against" "open" "check"
  "from" "delimiter" "objects" "covariance" "labels" "layout" "rows" "axes" "includes"
  "value" "transform" "shared" "bounded" "noise" "none" "select" "model"
  "coordinate" "mask" "covariate" "censor" "truncate" "observed" "latent"
  "conditioned" "on" "derived" "supersedes_for" "along" "valid" "when" "cov"
  "assuming" "assume" "requires" "grants" "states" "discharged"
  "at" "witness" "accept" "expect" "projected" "emit" "view" "pin" "free" "linear"
  "by" "theorem" "lake" "module"
  "limit" "free_parameters" "price" "backend" "baseline" "allow" "alpha" "after"
  "supports" "conflicts" "invariant" "under" "as" "in" "∈"
  "if" "then" "else" "let" "forall" "∀" "exists" "∃"
] @keyword

[
  "=" "~" "+-" "+" "-" "*" "/" "^" "==" "!=" "≠" "<" "<=" "≤" ">" ">=" "≥"
  "->" "→" "=>" "⇒"
] @operator

["and" "or" "not"] @keyword.operator

["(" ")" "[" "]" "{" "}"] @punctuation.bracket
["," "." ":" "|"] @punctuation.delimiter
