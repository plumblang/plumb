(identifier) @variable
(hole) @constant.builtin
(study_declaration name: (identifier) @type)
(audit_declaration name: (identifier) @function)
(coordinate name: (identifier) @variable.parameter)
(number) @number
(unit) @type
(string) @string
(escape_sequence) @string.escape
(comment) @comment

(type name: (identifier) @type)
(assumption_kind (identifier) @type)
(unit_entry symbol: (identifier) @type)
(scaled_unit unit: (identifier) @type)
(observable_type "Vector" @type)
(theory_declaration name: (identifier) @type)
(mixin_declaration name: (identifier) @type)
(include_clause mixin: (path (identifier) @type .))

(definition name: (identifier) @function)
(condition_declaration name: (identifier) @function)
(rule_declaration name: (identifier) @function)
(call_expression function: (path (identifier) @function .))
(fold_expression function: (path (identifier) @function .))
(lookup_expression function: (path (identifier) @function.builtin))
((call_expression function: (path . (identifier) @function.builtin .))
  (#match? @function.builtin "^(dot|len|matvec|transpose|interp_linear|interp_monotone|range|chebyshev)$"))
(method_clause method: (identifier) @function)
(endpoint_method method: (identifier) @function.builtin)

(parameter name: (identifier) @variable.parameter)
(theory_parameter name: (identifier) @variable.parameter)
(mapping_arm parameter: (identifier) @variable.parameter)
(lookup_expression parameter: (identifier) @variable.parameter)
(transform_clause parameter: (identifier) @variable.parameter)
(fold_expression parameter: (identifier) @variable.parameter)
(quantified_proposition parameter: (identifier) @variable.parameter)
(ode_proposition parameter: (identifier) @variable.parameter)
(ode_equation state: (identifier) @variable.parameter)
(named_argument name: (identifier) @property)
((named_argument name: (identifier) @keyword)
  (#eq? @keyword "precision"))
(table_declaration column: (identifier) @property)
(index_expression column: (string) @property)

(assumption_bundle name: (path (identifier) @constant .))
(convention_declaration name: (identifier) @constant)
(expect_clause verdict: (identifier) @constant)
((identifier) @constant.builtin
  (#match? @constant.builtin "^(inf|∞)$"))

[
  "import" "role" "roles" "unit" "units" "assumption" "assumptions" "catalogue" "release"
  "artifact" "table" "convention" "nuisance" "measurement" "inference"
  "benchmark" "correlated" "theory" "extends" "predict" "rule" "def"
  "condition" "fit" "claim" "compare" "scope" "audit" "against" "open" "check"
  "producer" "input" "sha256" "fixed" "fix" "published" "coordinates"
  "physical" "forecast" "null" "alternative" "selection" "sample" "row" "weight"
  "constraint" "multiplier" "bias" "effect" "bound" "gaussian" "independent" "arbitrary"
  "correlation" "sigma" "repeats" "size" "power"
  "study" "datasets" "source" "uses" "identity" "reviewed"
  "from" "delimiter" "objects" "covariance" "labels" "layout" "hdu" "rows" "axes" "includes"
  "value" "transform" "shared" "bounded" "noise" "none" "select" "model"
  "coordinate" "mask" "covariate" "censor" "truncate" "observed" "latent"
  "conditioned" "on" "derived" "supersedes" "along" "valid" "when" "cov"
  "assuming" "assume" "requires" "grants" "states" "discharges"
  "at" "witness" "accept" "expect" "projected" "emit" "view" "pin" "free" "linear"
  "by" "refute" "theorem" "lake" "module"
  "mixin" "include" "where" "param" "override" "relax"
  "discard" "contrasts" "rounding" "defect"
  "note" "q_dmap" "share" "with"
  "limit" "free_parameters" "price" "backend" "baseline" "allow" "alpha" "after"
  "supports" "conflicts" "invariant" "under" "as" "in" "∈" "ode" "residual" "error" "within" "approx"
  "if" "then" "else" "let" "forall" "∀" "exists" "∃"
] @keyword

[
  "=" "~" "+-" "+" "-" "*" "/" "^" "==" "!=" "≠" "<" "<=" "≤" ">" ">=" "≥"
  "->" "→" "=>" "⇒" "'"
] @operator

["and" "or" "not"] @keyword.operator

["(" ")" "[" "]" "{" "}"] @punctuation.bracket
["," "." ":" "|"] @punctuation.delimiter
