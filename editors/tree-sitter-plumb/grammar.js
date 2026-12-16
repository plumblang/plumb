const list = rule => seq(rule, repeat(seq(',', rule)));
const parens = rule => seq('(', rule, ')');
const block = rule => seq('{', rule, '}');
const arrow = choice('->', '→');
const fatArrow = choice('=>', '⇒');
const inWord = choice('in', '∈');
const lessEqual = choice('<=', '≤');
const greek = '[αβγδεζηθικλμνξπρστυφχψωΓΔΘΛΞΠΣΦΨΩ]';
const subscript = `_(?:[A-Za-z0-9]*|${greek}[0-9]*)`;
const identifier = new RegExp(`(?:[A-Za-z][A-Za-z0-9]*|${greek}[0-9]*|${subscript})(?:${subscript})*|∞`);
const assumptionKinds = choice('ontology', 'regime', 'numerical', 'calibration', 'statistical', 'mathematical');
const path = ($, head) => seq(head, repeat(seq('.', field('segment', choice(
  $.identifier, alias(choice('∀', '∃', '∈'), $.identifier),
)))));

module.exports = grammar({
  name: 'plumb',
  word: $ => $.identifier,
  extras: $ => [/[ \t\r\n]/, $.comment],

  externals: $ => [
    $._quantity_unit,
    $._interval_unit,
    $._type_unit,
    $._error_recovery,
  ],

  conflicts: $ => [
    // A release pin and a release declaration share the "release name" prefix.
    [$.artifact_declaration],
    // Lookup can also be the name of an ordinary function.
    [$._lookup_function, $.path],
    // A scope-wide threshold can follow a check with its own accept clauses.
    [$.scope_check],
  ],

  rules: {
    source_file: $ => choice(
      $.study_declaration,
      seq(repeat($.import_declaration), repeat($._declaration)),
    ),

    _declaration: $ => choice(
      $.role_declaration, $.roles_declaration,
      $.assumption_declaration, $.assumptions_declaration, $.assumption_bundle,
      $.catalogue_declaration, $.release_declaration, $.artifact_declaration,
      $.table_declaration, $.convention_declaration, $.nuisance_declaration,
      $.bounded_declaration, $.observable_declaration, $.correlated_declaration,
      $.theory_declaration, $.mixin_declaration,
      $.rule_declaration, $.definition, $.condition_declaration,
      $.fit_declaration, $.claim_declaration, $.compare_declaration,
      $.scope_declaration, $.audit_declaration, $.unit_declaration, $.units_declaration,
    ),

    import_declaration: $ => seq(
      'import', field('module', alias($._ascii_path, $.path)), optional(parens(list($.import_item))),
    ),
    import_item: $ => seq(field('name', $.path), optional(seq('as', field('alias', $.identifier)))),

    role_declaration: $ => seq(
      'role', field('name', $.path), optional($.role_coordinates), optional(seq(':', $.type)), optional($.string),
    ),
    roles_declaration: $ => seq('roles', field('prefix', $.path), block(repeat($.role_entry))),
    role_entry: $ => seq(
      field('name', $.identifier), optional($.role_coordinates), optional(seq(':', $.type)), optional($.string),
    ),
    role_coordinates: $ => parens(list($.coordinate)),
    coordinate: $ => seq(field('name', $.identifier), ':', field('role', $.path)),
    axis_coordinate: $ => seq($.coordinate, optional(seq('from', field('source', $.string)))),

    assumption_declaration: $ => seq(
      'assumption', field('name', $.path), ':', field('kind', $.assumption_kind),
      optional($.string), optional($.states_clause),
    ),
    assumptions_declaration: $ => seq(
      'assumptions', field('kind', $.assumption_kind), block(repeat($.assumption_entry)),
    ),
    assumption_bundle: $ => seq(
      'assumptions', field('name', alias($._bundle_path, $.path)), '=', list(field('member', $.path)),
    ),
    _bundle_path: $ => path($, choice($.identifier, alias(assumptionKinds, $.identifier))),
    assumption_kind: $ => alias(assumptionKinds, $.identifier),
    assumption_entry: $ => seq(field('name', $.path), optional($.string)),
    states_clause: $ => seq('states', field('proposition', $._proposition)),

    unit_declaration: $ => seq('unit', $.unit_entry),
    units_declaration: $ => seq('units', block(repeat($.unit_entry))),
    unit_entry: $ => seq(
      field('symbol', $.identifier),
      optional(seq(field('display_name', $.string), ':', field('dimension', alias($._type_unit, $.unit)))),
      optional(seq('=', field('scale', $._expression))),
      field('authority', $.string),
    ),

    catalogue_declaration: $ => seq('catalogue', field('name', $.identifier), ':', $.string),
    release_declaration: $ => seq(
      'release', field('name', $.identifier), ':', $.string,
      repeat(choice(seq('objects', field('objects', $.path)), seq('covariance', field('covariance', $.path)))),
    ),
    artifact_declaration: $ => seq('artifact', field('name', $.identifier), ':', $.type, repeat($.artifact_clause)),
    artifact_clause: $ => choice(
      seq('coordinates', parens(list($.axis_coordinate))),
      seq(choice('producer', 'input'), optional('from'), $.string, 'sha256', $.string),
      seq(choice('from', 'delimiter', 'objects'), $.string),
      seq('hdu', choice($.string, alias($._integer, $.number))),
      seq('labels', list($.string)),
      seq('layout', choice('table', $.identifier)),
      seq('release', $.path),
      seq(choice('axes', 'includes'), list($.path)),
      seq('rows', alias($._integer, $.number)),
    ),

    table_declaration: $ => seq(
      'table', field('name', $.identifier), parens(list(field('column', $.identifier))), repeat($.table_row),
    ),
    table_row: $ => seq('|', field('label', $.identifier), fatArrow, list(field('cell', $._expression))),

    convention_declaration: $ => seq(
      'convention', field('name', $.identifier), ':', $.type, '=', field('value', $._expression), optional($.string),
    ),
    nuisance_declaration: $ => seq(
      'nuisance', field('name', $.identifier), ':', $.type, '~', field('prior', $._expression),
      optional($.assuming_clause),
    ),
    bounded_declaration: $ => seq(
      'bounded', field('name', $.identifier), ':', field('bound', $._expression), optional($.assuming_clause),
    ),
    correlated_declaration: $ => seq(
      'correlated', field('name', $.identifier), ':', field('left', $.path), ',', field('right', $.path),
      'cov', field('covariance', $._expression), optional($.assuming_clause),
    ),

    observable_declaration: $ => seq(
      field('layer', choice('measurement', 'inference', 'benchmark')), field('name', $.identifier), ':',
      choice(
        seq($.observable_type, $.observable_block),
        seq($.observable_role, $.gaussian_reading, optional(choice($.observable_block, $.assuming_clause))),
      ),
    ),
    observable_type: $ => choice(
      $.observable_role,
      seq('Vector', '[', list($._type_argument), ']'),
    ),
    observable_role: $ => seq(
      field('role', alias($._observable_path, $.path)),
      optional(seq('as', field('selection', $._type_argument))),
    ),
    _observable_path: $ => path($, choice($.identifier, alias('Vector', $.identifier))),
    gaussian_reading: $ => seq(
      '=', field('center', $._expression), '+-', field('sigma', $._expression),
      optional(field('unit', alias($._interval_unit, $.unit))),
    ),
    observable_block: $ => block(repeat(choice(
      $.value_clause, $.transform_clause, $.shared_clause, $.bounded_clause, $.noise_clause,
      $.select_clause, $.conditioning_clause, $.derived_clause, $.supersedes_clause, $.assuming_clause,
    ))),
    value_clause: $ => seq('value', field('value', $._expression)),
    transform_clause: $ => seq('transform', field('parameter', $.identifier), fatArrow, field('body', $._expression)),
    shared_clause: $ => seq('shared', field('nuisance', $.path), 'along', field('response', $._expression)),
    bounded_clause: $ => seq(
      'bounded', field('name', $.identifier), ':', field('bound', $._expression),
      'along', field('response', $._expression),
    ),
    noise_clause: $ => seq('noise', choice(seq('none', $.assuming_clause), field('model', $._expression))),
    select_clause: $ => seq(
      'select',
      choice(seq('model', 'coordinate'), seq('mask', 'covariate'), 'censor', seq('truncate', choice('observed', 'latent'))),
      field('predicate', $._expression),
    ),
    conditioning_clause: $ => seq('conditioned', 'on', field('model', $.identifier), $.requires_clause, optional($.validity_clause)),
    derived_clause: $ => seq('derived', 'from', list($.path)),
    supersedes_clause: $ => seq('supersedes', field('target', $.path), 'when', 'not', list($.path)),
    assuming_clause: $ => seq('assuming', list($.path)),
    assume_clause: $ => seq('assume', list($.path)),
    requires_clause: $ => seq('requires', list($.path)),
    grants_clause: $ => seq('grants', list($.path)),
    validity_clause: $ => seq('valid', 'when', field('predicate', $._expression)),

    theory_declaration: $ => seq(
      'theory', field('name', $.identifier), optional(seq('extends', field('parent', $.path))),
      block(repeat(choice($._theory_member, $.where_clause, $.override_clause, $.relax_clause))),
    ),
    where_clause: $ => seq('where', field('predicate', $._expression)),
    mixin_declaration: $ => seq('mixin', field('name', $.identifier), block(repeat($._theory_member))),
    _theory_member: $ => choice(
      $.theory_parameter, $.assume_clause, $.include_clause, $.definition, $.predict_declaration,
    ),
    include_clause: $ => seq('include', field('mixin', $.path)),
    override_clause: $ => seq('override', choice($.theory_parameter, $.definition, $.predict_declaration)),
    relax_clause: $ => seq('relax', list(field('assumption', $.path))),
    theory_parameter: $ => seq(
      'param', field('name', $.identifier),
      optional(field('axis', $.parameter_axis)),
      optional(seq(':', $.type)),
      optional(choice(seq(inWord, $.interval), seq('from', field('backend', $._expression)))),
    ),
    parameter_axis: $ => parens(seq(field('parameter', $.identifier), inWord, field('domain', $._expression))),
    predict_declaration: $ => seq('predict', choice(
      seq(alias($._predict_arm, $.mapping_arm), optional($.assuming_clause)),
      seq(optional(field('name', $.path)), optional($.assuming_clause), alias($._predict_block, $.mapping_block)),
    )),
    _predict_block: $ => block(repeat1(alias($._predict_arm, $.mapping_arm))),
    _predict_arm: $ => seq(
      field('role', $.path), optional(parens(list(field('parameter', $.identifier)))),
      '=', field('body', $._expression), repeat($.shared_clause),
    ),
    mapping_block: $ => block(repeat1($.mapping_arm)),
    mapping_arm: $ => seq(
      field('role', $.path), optional(parens(list(field('parameter', $.identifier)))),
      '=', field('body', $._expression),
    ),
    rule_declaration: $ => seq(
      'rule', field('name', $.identifier), ':', parens(list(field('input', $.path))), arrow,
      list(field('target', $.path)), optional($.requires_clause), optional($.grants_clause),
      repeat($.validity_clause), choice(seq('=', field('body', $._expression)), $.mapping_block),
    ),

    definition: $ => seq(
      'def', field('name', $.identifier), optional($.parameters), optional(seq(':', $.type)),
      optional($.definition_guard), '=', field('body', $._expression), optional($.fixed_input),
    ),
    fixed_input: $ => seq('fixed', 'from', field('source', $.path), 'assuming', field('premise', $.path)),
    definition_guard: $ => seq('when', field('predicate', $._expression)),
    condition_declaration: $ => seq(
      'condition', field('name', $.identifier), optional($.parameters), '=', field('body', $._proposition),
    ),
    parameters: $ => parens(optional(list($.parameter))),
    parameter: $ => seq(field('name', $.identifier), optional(seq(':', $.type))),

    fit_declaration: $ => seq(
      'fit', field('name', $.identifier), ':', list(field('observed', $.path)), '~',
      field('model', choice($.path, $.linear_model)), optional(seq('as', field('binder', $.identifier))),
      repeat(choice(
        $.emit_clause, $.view_clause, $.pin_clause, $.free_clause, $.fit_validity_clause,
        $.defect_clause, $.projection_clause, $._judge,
      )),
      $.method_clause,
    ),
    linear_model: $ => seq('linear', parens(field('design', $.path)), optional(seq('+', field('offset', $._expression)))),
    emit_clause: $ => seq('emit', parens(list($.emission))),
    emission: $ => seq(field('name', $.identifier), ':', field('role', $.path), '=', field('value', $._expression)),
    view_clause: $ => seq('view', field('name', $.identifier), parens(list(field('component', $.identifier)))),
    pin_clause: $ => seq(
      'pin', choice(field('parameter', $.identifier), parens(list(field('parameter', $.identifier)))),
      'from', field('factor', $.path),
    ),
    free_clause: $ => seq('free', field('parameter', $.identifier), optional(seq(inWord, $.interval))),
    fit_validity_clause: $ => seq('valid', field('parameter', $.identifier), inWord, $.interval),
    defect_clause: $ => seq('defect', lessEqual, field('bound', $._expression)),
    projection_clause: $ => seq(
      'projected', 'by', field('basis', $.path), optional(seq('discard', 'contrasts')),
      optional($.rounding_clause),
    ),
    rounding_clause: $ => seq('rounding', lessEqual, field('bound', $._expression)),

    claim_declaration: $ => seq(
      'claim', field('name', $.identifier),
      choice(
        seq(':', field('goal', choice($._proposition, $.relation_goal))),
        seq('discharges', field('discharges', $.path)),
      ),
      repeat(choice($._judge, seq('discharges', list(field('discharges', $.path))))), optional($.method_clause),
    ),
    relation_goal: $ => seq(
      field('subject', choice($.path, $.call_expression)),
      field('verb', choice('supports', 'conflicts')), field('condition', $._expression),
    ),
    compare_declaration: $ => seq(
      'compare', field('name', $.identifier), ':', list(field('observed', $.path)), '~',
      field('model', $._expression), repeat($._judge), optional($.method_clause),
    ),
    _judge: $ => choice($.at_clause, $.witness_clause, $.accept_clause, $.assuming_clause, $.expect_clause),
    at_clause: $ => seq('at', list(choice($.binding, $.interval_binding))),
    witness_clause: $ => seq('witness', list($.binding)),
    binding: $ => seq(field('name', $.identifier), '=', field('value', $._expression)),
    interval_binding: $ => seq(field('name', $.identifier), inWord, $.interval),
    accept_clause: $ => seq('accept', list($._expression)),
    expect_clause: $ => seq(
      'expect', field('verdict', $.identifier), optional(field('detail', $.identifier)),
      optional(seq('from', list($.path))),
    ),
    method_clause: $ => seq('by', choice(
      seq(field('method', alias('lean', $.identifier)), optional(seq(
        optional('refute'), choice($.string, $.lean_theorem),
      ))),
      seq(field('method', $.identifier), optional($.string)),
    )),
    lean_theorem: $ => seq(
      'theorem', field('theorem', alias($._ascii_path, $.path)), 'from', 'lake', field('project', $.string), 'module', field('module', alias($._ascii_path, $.path)),
    ),

    scope_declaration: $ => seq('scope', field('name', $.path), block(repeat(choice(
      $.scope_policy, $.scope_check, $.scope_open, $.scope_note, $.q_dmap_policy,
    )))),
    scope_policy: $ => choice(
      seq('limit', list(seq(choice('free_parameters', 'price'), lessEqual, alias($._integer, $.number)))),
      seq('backend', $.identifier),
      seq('baseline', $.path),
      seq('allow', list($.path)),
      seq('share', 'witness', 'with', list($.path)),
      seq('alpha', $.number),
    ),
    q_dmap_policy: $ => prec.dynamic(1, seq(
      'accept', 'q_dmap', lessEqual, optional('-'), $.number, optional(seq('/', $.number)),
    )),
    scope_check: $ => seq(
      'check', field('target', $.path),
      optional(seq(':', choice(
        seq(list(field('observed', $.path)), repeat1($.accept_clause), repeat($.replacement_budget)),
        seq(field('observed', $.path), $.endpoint_method),
      ))),
      optional($.after_clause),
    ),
    endpoint_method: $ => seq('by', field('method', alias('exclusion_contour', $.identifier))),
    replacement_budget: $ => seq('when', list(field('observed', $.path)), 'accept', field('budget', $._expression)),
    after_clause: $ => seq('after', list($.path)),
    scope_open: $ => seq(
      'open', field('name', $.path),
      optional(seq(':', choice('physical', 'measurement'), parens(list(field('input', $.path))),
        arrow, field('output', $.path), optional($.requires_clause))),
      $.string,
    ),
    scope_note: $ => seq('note', optional(field('name', $.path)), $.string),
    audit_declaration: $ => seq('audit', choice(
      seq(field('theory', $.path), 'against', field('scope', $.path)),
      seq(field('name', $.identifier), ':', field('theory', $.path), 'against', field('scope', $.path),
        optional(block(repeat($.experiment_clause)))),
    )),
    experiment_clause: $ => choice(
      seq('fix', $.binding),
      seq('free', field('parameter', $.identifier)),
      seq('published', 'fit', field('fit', $.identifier)),
      seq('witness', 'from', field('source', $.string), 'sha256', field('digest', $.string)),
    ),
    study_declaration: $ => seq('study', field('name', $.identifier), block(repeat($.study_entry))),
    study_entry: $ => choice(
      seq('datasets', $.datasets),
      seq('source', field('name', $.identifier), 'pin', $.string),
      seq('fit', field('name', $.identifier), 'from', field('source', $.identifier), 'uses', $.datasets),
      seq('identity', field('observation', $.path), '=', '[', optional(list($.string)), ']'),
      seq('reviewed', field('observation', $.path)),
      $.forecast,
    ),
    datasets: $ => seq('[', list($.string), ']'),
    forecast: $ => seq(
      'forecast', field('role', $.path), optional(seq('-', field('minus', $.path))),
      'against', field('scope', $.path), block(repeat($.forecast_clause)),
    ),
    forecast_clause: $ => choice(
      seq(choice('null', 'alternative'), field('theory', $.identifier)),
      seq(choice('unit', 'selection'), $.string),
      seq('sample', $.string, 'uses', $.datasets),
      seq('row', $.string, 'weight', $.ratio),
      seq('constraint', $.string, 'along', $.ratios, '=', $.ratio, optional(seq('multiplier', $.ratio))),
      seq('bias', $.ratio),
      seq('effect', $.string, 'bound', $.ratio, 'along', $.ratios),
      seq('gaussian', choice('independent', 'arbitrary', seq('correlation', '[', list($.ratios), ']')),
        'sigma', $.ratio, 'repeats', $.ratio),
      seq('size', $.ratio, 'power', $.ratio),
    ),
    ratio: $ => seq(optional('-'), $.number, optional(seq('/', $.number))),
    ratios: $ => seq('[', list($.ratio), ']'),

    type: $ => choice(
      alias($._type_unit, $.unit),
      seq(field('name', $.identifier), optional(seq('[', list($._type_argument), ']'))),
    ),
    _type_argument: $ => choice(alias($._type_unit, $.unit), $.path, $.scaled_unit),
    scaled_unit: $ => seq(
      field('scale', $.number),
      field('unit', choice(alias($._type_unit, $.unit), alias('Dimensionless', $.identifier))),
    ),

    _proposition: $ => choice(
      $._expression, $.quantified_proposition, $.limit_proposition, $.invariant_proposition, $.ode_proposition,
    ),
    quantified_proposition: $ => seq(
      choice('forall', '∀', 'exists', '∃'), field('parameter', $.identifier), inWord,
      field('domain', choice($.path, $.interval_domain)), ',', field('body', $._proposition),
    ),
    limit_proposition: $ => seq(
      'as', field('parameter', $.identifier), arrow, field('limit', $._expression), ',',
      field('left', $._expression), arrow, field('right', $._expression),
    ),
    invariant_proposition: $ => seq(
      'invariant', field('target', $.path), 'under', parens(list(field('parameter', $.identifier))), arrow,
      parens(list(field('image', $._expression))),
    ),
    ode_proposition: $ => seq(
      'ode', field('parameter', $.identifier), inWord, field('domain', $.interval_domain),
      '{', list(field('equation', $.ode_equation)), '}',
      optional(field('bounds', $.ode_bounds)), repeat(field('piece', $.ode_piece)),
    ),
    ode_equation: $ => seq(
      field('state', $.identifier), "'", '=', field('rate', $._expression),
      'from', field('initial', $._expression), optional(seq('within', field('within', $._expression))),
      optional(seq('approx', field('surrogate', $._expression), optional(field('bounds', $.ode_bounds)))),
    ),
    ode_piece: $ => seq(
      'on', '[', field('lower', $._expression), ',', field('upper', $._expression), ']',
      '{', list(field('surrogate', $.ode_surrogate)), '}', optional(field('bounds', $.ode_bounds)),
    ),
    ode_surrogate: $ => seq(
      field('state', $.identifier), 'approx', field('value', $._expression), optional(field('bounds', $.ode_bounds)),
    ),
    ode_bounds: $ => prec.right(seq(
      'residual', choice('<=', '≤'), field('residual', $._expression), ',',
      'error', choice('<=', '≤'), field('error', $._expression),
    )),
    interval: $ => seq(
      '[', field('lower', $._expression), ',', field('upper', $._expression), ']',
      optional(field('unit', alias($._interval_unit, $.unit))),
    ),
    interval_domain: $ => seq(
      choice('[', '('), field('lower', $._expression), ',', field('upper', $._expression), choice(']', ')'),
    ),

    _expression: $ => choice(
      $._atom, $._indexed, $.unary_expression, $.binary_expression,
      $.comparison_expression, $.if_expression, $.let_expression,
    ),
    _atom: $ => choice(
      $.hole, $.number, $.quantity, $.string, $.path, $.call_expression, $.fold_expression,
      $.lookup_expression, $.array_expression, $.parenthesized_expression,
    ),
    hole: _ => '?',
    array_expression: $ => seq('[', optional(list(field('element', $._expression))), ']'),
    parenthesized_expression: $ => parens($._expression),
    _indexed: $ => choice($.index_expression, $.subscript_expression),
    index_expression: $ => prec.left(90, seq(
      field('base', choice($._atom, $._indexed)), '[', field('column', $.string), ']',
    )),
    subscript_expression: $ => prec.left(90, seq(
      field('base', choice($._atom, $._indexed)), '[', field('index', $._expression), ']',
    )),
    call_expression: $ => seq(field('function', $.path), parens(optional(list(choice($._expression, $.named_argument))))),
    named_argument: $ => seq(field('name', $.identifier), '=', field('value', $._expression)),
    fold_expression: $ => seq(
      field('function', $.path), '(',
      field('parameter', $.identifier), inWord, field('domain', $._expression), ',', field('body', $._expression), ')',
    ),
    lookup_expression: $ => seq(
      field('function', alias($._lookup_function, $.path)), '(',
      field('parameter', $.identifier), inWord, field('table', $._expression),
      'where', field('predicate', $._expression), ',', field('body', $._expression), ')',
    ),
    _lookup_function: $ => alias('lookup', $.identifier),
    let_expression: $ => prec.right(seq(
      'let', field('name', $.identifier), '=', field('value', $._expression), inWord, field('body', $._expression),
    )),
    if_expression: $ => prec.right(seq(
      'if', field('condition', $._expression), 'then', field('consequence', $._expression),
      'else', field('alternative', $._expression),
    )),
    unary_expression: $ => choice(
      prec(70, seq(field('operator', '-'), field('operand', $._expression))),
      prec(30, seq(field('operator', 'not'), field('operand', $._expression))),
    ),
    binary_expression: $ => choice(
      ...[[10, 'or'], [20, 'and'], [50, '+', '-'], [60, '*', '/']].map(
        ([power, ...operators]) => prec.left(power, seq(
          field('left', $._expression), field('operator', operators.length === 1 ? operators[0] : choice(...operators)), field('right', $._expression),
        )),
      ),
      prec.right(80, seq(field('left', $._expression), field('operator', '^'), field('right', $._expression))),
    ),
    comparison_expression: $ => prec.left(40, seq(
      field('left', $._expression),
      field('operator', choice('==', '!=', '≠', '<', lessEqual, '>', '>=', '≥')),
      field('right', $._expression),
    )),

    path: $ => path($, choice($.identifier, alias('lookup', $.identifier))),
    _ascii_path: $ => seq(
      alias($._ascii_name, $.identifier),
      repeat(seq('.', field('segment', alias($._ascii_name, $.identifier)))),
    ),
    _ascii_name: _ => /[A-Za-z_][A-Za-z_0-9]*/,
    identifier: _ => identifier,
    quantity: $ => seq($.number, field('unit', alias($._quantity_unit, $.unit))),
    number: _ => /[0-9]+(\.[0-9]+)?([eE][+-]?[0-9]+)?/,
    _integer: _ => /[0-9]+/,
    string: $ => seq(
      '"', repeat(choice(token.immediate(/[^"\\\r\n]+/), $.escape_sequence)),
      choice(token.immediate('"'), $.unterminated_string),
    ),
    unterminated_string: _ => token.immediate(/\\?(\r\n?|\n)/),
    escape_sequence: _ => token.immediate(/\\["\\nt]/),
    comment: _ => token(seq('--', /[^\r\n]*/)),
  },
});
