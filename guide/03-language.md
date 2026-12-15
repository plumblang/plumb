# 3. The `.plumb` Language Reference

This is the complete syntax reference for `.plumb` modules.

## Lexical Rules & Comments

- Line comments start with `--` and run to the end of the line.
- Identifiers use ASCII letters, digits, `_` and the Greek letters below. A digit cannot start a name. Separate tokens with spaces, tabs or line breaks.
- Qualified names join identifiers with `.` (e.g., `ontology.cold_dark_matter`, `std.core.c`).
- Numbers support integers (`42`), decimals (`73.04`), and scientific notation (`6.67430e-11`). Use `inf` for infinity.
- Always write explicit `*` between a number and an identifier or function call (`2 * pi`, never `2 pi` — juxtaposition is rejected as `P0107`).
- Attach unit exponents directly to the unit (`2 kpc^2`), or parenthesize the whole quantity (`(2 kpc)^2`). Writing `2 kpc ^ 2` with spaces is rejected (`P0109`).

### Mathematical identifiers

You can write `def ρ(Ω_m, α, θ) = Ω_m + α * θ`. With `plumb lsp`, type `\Omega`, accept the completion for `Ω`, then type `_m`. Shortcuts such as `\alpha`, `\rho` and `\theta` work only in the editor.

Each part between underscores can be a single Greek letter followed by optional digits, as in `σ8`, `Ω_Λ` or `H_α`. Write `Ω_m` for a subscript and `Ω * m` for a product. Plumb rejects `Ωm`. The allowed letters are `α β γ δ ε ζ η θ ι κ λ μ ν ξ π ρ σ τ υ φ χ ψ ω` and `Γ Δ Θ Λ Ξ Π Σ Φ Ψ Ω`.

Names are case-sensitive. Formatting preserves their exact spelling without Unicode normalization. `α` and `alpha` differ, and `π` is separate from the built-in `pi`. Plumb rejects combining marks, invisible characters and lookalikes such as the ohm sign `Ω` (U+2126) and micro sign `µ` (U+00B5). Use Greek `Ω` (U+03A9) and `μ` (U+03BC) as variables, as in `2 * Ω`. Write `1 Ohm` and `1 um` for units. Module and external theorem paths stay ASCII.

## Imports

Place `import` statements at the top of a file, before any declarations.

```plumb
-- Import everything exported by a module
import std.core
import std.cosmology.cmb.planck_2018
import std.cosmology.lss.desi_dr2_bao

-- Selective import (only specific names, with optional `as` alias)
import std.astronomy.ladder.parallax (lmc_deb, lmc_deb_sys as lmc_anchor_scale)
import std.gauge (sm_family_charges, math.sm_three_weyl_families)
```

Workspace modules resolve relative to the workspace root (e.g., `import helpers.models` loads `helpers/models.plumb`). Standard library modules always begin with `std.` and cannot be shadowed by workspace files.

- Imports are **transitive** and **diamond-safe** (if module `C` imports `B` which imports `A`, `C` sees `A`'s exports, and importing both `A` and `B` deduplicates cleanly without `P0121`).
- Selective imports accept simple and dotted names. Each selection also loads the declarations it depends on. References to parameters and binders resolve in their local scope. An alias after `as` is a single identifier.
- Unselected exports remain available as `module.name`, and conflicting wildcard imports report `P0121` until you use a qualified name or a selective import.
- Importing a module makes its declarations available. Reference upstream checks through `derived from` or `scope ... after` to make their results prerequisites.

## Standard library units

The table below lists the symbols shipped with Plumb. Run `plumb list units` or `plumb doc units` to see their scales and sources. Write unlisted prefixes explicitly, such as `1e-12 s` for a picosecond. Only `std.core` can declare units. A `unit` or `units` declaration in your project gives `P0125`. For a reference scale specific to your model, declare a `convention`.

Read the declarations with `plumb doc std.core`. The coherent base units are `m`, `s`, `kg`, `A`, `K`, `mol`, `arcsec` and `mag`. A derived unit gives its name, its dimension in those base units, an exact scale and an authority. For example, the parsec has dimension `m` even though its definition uses astronomical units.

```plumb
unit pc "parsec": m = 648000 / pi * 1 AU "IAU 2015 Resolution B2 exact definition."
```

A `units { ... }` block groups declarations. Scales may refer to other units and exact `std.core` conventions in any order. Each scale must reduce to a positive rational times an integer power of `pi` and have the declared dimension. Circular definitions are refused. An explicitly selected library (`--std`) can add derived symbols in its locked `std.core`. It must retain the shipped symbols and their dimensions. If a workspace uses these additional units, pass the same `--std <dir>` to `plumb fmt`, `plumb lock` and `plumb check` so they all read the same unit declarations.

When two units carry the same power of `pi`, such as `km` and `AU`, their conversion factor is rational. For an `exact_rational` check across a factor of `pi`, include that factor in the expression, as in `1 pc * pi == 648000 AU`.

| Dimension | Allowed unit symbols |
| --- | --- |
| Dimensionless | `1` (use `Dimensionless` in type annotations) |
| Length | `m`, `cm`, `mm`, `km`, `um`, `nm`, `fm`, `AU`, `pc`, `kpc`, `Mpc` |
| Time | `s`, `ms`, `us`, `ns`, `d` (day), `yr` (Julian year), `Gyr` |
| Frequency | `Hz`, `kHz`, `MHz`, `GHz` |
| Mass | `kg`, `g`, `Msun` |
| Energy | `J`, `erg`, `eV`, `meV`, `keV`, `MeV`, `GeV`, `TeV` |
| Force / Power / Pressure | `N`, `W`, `Pa` |
| Area / Cross-section | `barn`, `mbarn`, `ubarn`, `nbarn`, `pbarn`, `fbarn` |
| Spectral flux density | `Jy`, `mJy`, `kJy` |
| Electromagnetism | `A`, `C`, `V`, `Ohm`, `T`, `gauss` |
| Amount | `mol` |
| Magnitude | `mag` |
| Temperature | `K`, `mK`, `uK` |
| Angle | `arcsec`, `mas`, `uas`, `deg`, `rad` |

Join compound unit symbols without spaces, as in `km/s/Mpc`, `kg*m^2/s`, or `m/s^2`. Write reciprocal units as `1/yr` or `yr^-1`, for example `2 1/yr` or `2 yr^-1`.

### Expressions, Built-In Functions & Control Forms

- **Elementary functions:**
  - `abs(x)`, `sqrt(x)`, `min(a, b)`, `max(a, b)`, `mod(a, b)`
  - `chebyshev(n, x)`: the Chebyshev polynomial of the first kind T_n(x) for an exact integer degree `n` from 0 to 64 (`Dimensionless -> Dimensionless`). A literal degree outside that range is a compile error (`P0303`); a degree read from a table or definition that is not such an integer refuses the check (`domain_violation`). Plumb expands it into exact rational coefficients, so a sum over a coefficient table is an exact polynomial that `deriv` differentiates exactly.
  - `exp(x)`, `ln(x)`, `log10(x)`, `sinh(x)`, `cosh(x)`, `tanh(x)` (`Dimensionless -> Dimensionless`)
  - `sin(a)`, `cos(a)`, `tan(a)` (`Angle -> Dimensionless`; pass a dimensionless phase as `sin(p * 1 rad)`)
  - `atan(x)`, `asin(x)`, `acos(x)` (`Dimensionless -> Angle`; divide by `1 rad` for a dimensionless radian count)
- **Table expressions** use `len(t)` to count rows, `t[i]["col"]` to read a column at a zero-based row index, and `lookup(r in t where predicate, expression)` to select exactly one matching row.
- **Local lexical bindings:** `let y = e in b` (nonrecursive; `e` resolves in the outer scope, `b` in the extended scope, shared within the same evaluation environment).
- **Piecewise expressions:** `if p then a else b` (mandatory `else`; `p` must be a comparison/boolean predicate; both arms must have compatible scalar dimensions; derivative/quadrature kernels enforce local smoothness across branch boundaries).
- **Symbolic derivatives:** `deriv(x, e)` differentiates with respect to an independent scalar coordinate `x` (formal parameter, quantified variable, integral variable, or typed theory parameter) before call-site substitution, with dimension `dim(e) / dim(x)`.
- **Folds & integrals:** `sum(r in tbl, ...)` and `prod(r in tbl, ...)` iterate over rows. Use `sum(i in range(lo, hi), ...)` or `prod(i in range(lo, hi), ...)` for integer coordinates. `integral(u in range(lo, hi), ...)` integrates over a continuous interval.
- **Bracketed roots:** `certified_root(x in range(lo, hi), residual)` encloses the unique zero of a scalar residual and returns a quantity in the units of the bracket.

### Drafting an expression with `?`

Write `?` in place of an expression you still need to supply. For example, in
`def travel(t : s, speed : m/s) : m = ? * t`, Plumb reports `P0304` at the
question mark and suggests `speed` because the missing factor needs units of
velocity. Replace `?` with `speed` and run `plumb check draft.plumb` again.

`plumb --json check draft.plumb` and the `result` of a `plumb serve` check
include `diagnostics[].hole`. The language server shows the same information
on hover and in `data.hole`. Look for `expected_type`, `expected_unit`, the
enclosing `signature`, the target physical `role`, visible `locals` and
type-matching `candidates`. A target role describes the whole prediction.
An inner factor may need different units. Unknown fields are `null`, as
when neither factor of `? * ?` has a known dimension.

Check the physical meaning yourself before using a candidate. Every hole
blocks checking and scoring, even in an unused definition or imported module.

## Declarations

### `convention` — Exact Adopted Constants

```plumb
convention c    : m/s = 299792458 m/s "SI 2019 exact definition"
convention H100 : km/s/Mpc = 100 km/s/Mpc "Reference Hubble scale"
```

Conventions are exact point values (no uncertainty propagated). Use `measurement` for a measured quantity and `inference` for an adjusted constant. In `std.core`, `m_e_codata2022` and `G_codata2022` carry their published marginal uncertainties and input lineage.

To convert Planck lengths to metres, derive the length from $\sqrt{\hbar G/c^3}$ and propagate the uncertainty in $G$.

### `assumption` — Typed Epistemic Premises

Give every assumption a name and one of six lowercase kinds. The kind after the colon determines what the premise can justify. A name such as `regime.linear` does not supply a kind or grant the premise.

- `ontology` — postulates physical entities or couplings (forbidden on raw `measurement`!)
- `regime` — validity regime (flat FLRW, weak field, low redshift, etc.)
- `numerical` — numerical error bound (quadrature, surrogate, truncated series, etc.)
- `calibration` — telescope/detector/anchor calibration model
- `statistical` — likelihood or error distribution assumption
- `mathematical` — mathematical regularity or remainder premise

```plumb
assumption ontology.cold_dark_matter   : ontology "Pressureless cold dark matter."
assumption regime.low_z_cosmography    : regime
assumption numeric.distance_quadrature : numerical "Gauss-Legendre error stays below 1e-6."
assumption calibration.hst_wfc3        : calibration
assumption stat.gaussian_errors        : statistical
assumption math.smooth_integrand       : mathematical

-- Optional: state the proposition a verified claim (Lean or built-in) proves:
assumption math.hypercharge_sum : mathematical "Multiplicity-weighted hypercharges sum to zero."
  states sum(f in sm_family_charges, f["d3"] * f["d2"] * f["Y"]) == 0

-- A claim that discharges one stated premise proves its proposition:
claim grav_u1 discharges math.hypercharge_sum
  by lean "particle/proofs/grav_u1.lean"

assumptions statistical {
  stat.gaussian_clock "Gaussian laboratory clock uncertainty"
  stat.independent_clocks "Independent laboratory clock readings"
}
```

Use `assumptions <kind> { ... }` to group assumptions of one kind. Each entry keeps its full name and can carry a short description.

A `mathematical` or `numerical` premise can state the proposition it assumes with `states <proposition>`. A passing claim of the same proposition discharges it: write `discharges <premise>` on the claim, in the premise's module or in a module that imports it (see [Build a derivation tower across files](05-composition-and-ladders.md#build-a-derivation-tower-across-files)). A claim that discharges one premise can leave out its proposition, `claim <name> discharges <premise>`, and then proves exactly what the premise states. Write `claim <name>: <proposition> discharges <premise>, ...` to discharge several premises with one proof or to keep the proposition next to the proof. The `discharges` clause can stand anywhere among the claim's other clauses before `by`. Each premise has one discharging claim. Until the claim passes, the premise stays an open assumption.

Use `numerical` for the error of a numerical method and `regime` for the physical limit a calculation assumes. Only the numerical bound can be discharged directly. `plumb axioms` groups both kinds under open premises until they are resolved (see [What a result rests on](06-verdicts-and-receipts.md#what-a-result-rests-on-plumb-axioms)).

### `artifact` — External Raw Data Files

Give each external file a path relative to the project folder. Use `Axes` to
name the rows, `CSV` or `Table` for values, and `CSV` or `Matrix` for
covariance. Start with the [three-file CSV example](02-quickstart.md#check-your-first-dataset-in-60-seconds).

```plumb
artifact my_axes  : Axes   from "data/my.axes.json"   rows 3
artifact my_table : Table  from "data/my.table.json"  axes my_axes rows 3
artifact my_cov   : Matrix from "data/my.cov.json"    axes my_axes
-- Optional: declare nuisances already baked into a covariance matrix:
artifact full_cov : Matrix from "data/full.cov.json"  axes my_axes includes zp_cal
```

#### Record an external reduction

When an external script produced a file, record its SHA-256 and the SHA-256
of each raw input on the output artifact. Replace these example digests with
the hashes of your exact files.

```plumb
artifact bins: Axes
  from "bins.json"
  rows 1

artifact counts: CSV[Dimensionless]
  from "counts.csv"
  axes bins
  layout table
  producer from "reduce.py" sha256
      "ef4b31108b7aaebad544f89d0ff673fdd9538026850987678e57fdfe8e6fd66b"
  input "samples.txt" sha256 "6f50d1619aec8d87cfda85a39fc9a71a7c270dd263d26a610b5c86c04fb70592"
```

Use one `producer` and at least one `input`. Give each a distinct relative
path and a distinct digest of 64 lowercase hexadecimal digits. Add `from`
to either kind of pin when you supply that file in the project. Plumb checks
those bytes and includes them in `plumb lock`. Here `reduce.py` is required.
The `samples.txt` pin records an archived input. Plumb neither opens nor
downloads files named without `from`.

Plumb never executes the producer. Matching hashes establish byte identity
only. They cannot establish that the script generated the output or that its
method is valid. Declare the assumptions and checks on the reduction in
Plumb. See [the receipt](06-verdicts-and-receipts.md#save-and-inspect-a-receipt)
for how to trace the output back to these pins.

#### Strict JSON Schemas for Data Artifacts

JSON artifacts reject duplicate keys and unknown fields. An optional
`"$schema"` string enables editor completion and validation. Use the schema
for [Axes](https://raw.githubusercontent.com/plumblang/plumb/main/schemas/v1/axis_manifest.schema.json),
[Table](https://raw.githubusercontent.com/plumblang/plumb/main/schemas/v1/table.schema.json),
or [Matrix](https://raw.githubusercontent.com/plumblang/plumb/main/schemas/v1/matrix.schema.json).

Write numbers in tables and matrices as finite JSON numbers or exact strings
such as `"67.4"` and `"1/3"`. Plumb parses both forms exactly. A `Table` or
`Matrix` can supply `axis_manifest_sha256` to verify the exact bytes of its
`Axes` file. Omit it to bind the data to the declared `Axes` automatically.
Plumb still checks row labels and order. In a matrix, list any nuisances
already included in the covariance under `includes`. Leave the field out
when there are none.

**1. `Axes` (`plumb.axis_manifest/v1`):**
```json
{
  "schema_version": "plumb.axis_manifest/v1",
  "id": "demo_3",
  "items": [
    {"id": "r1", "role": "demo.flux", "unit": "mag", "coordinate": "z=0.1"},
    {"id": "r2", "role": "demo.flux", "unit": "mag", "coordinate": "z=0.2"},
    {"id": "r3", "role": "demo.flux", "unit": "mag", "coordinate": "z=0.3"}
  ]
}
```
Two fields connect a row to the model side:
- `"role"` names a **visible `role`** (see below). Role names are case-sensitive. Plumb checks the full declared name first, such as `"demo.flux"`. If a bare name such as `"flux"` has no full match, it may match the last segment of exactly one visible role. Use the qualified name when several roles share that segment. Lookup-only manifests used solely by tables or CSV files may omit `"role"`; omitting it on an observable or fit axis, or naming an unknown or ambiguous role, gives `P0302`. A role whose dimension differs from the observable's unit gives `P0301`.
- `"coordinate"` supplies the row's coordinates. Use `"z=0.1"` for one coordinate or `"x=1 m, y=2 s"` for two. Each value can carry its own unit, independently of the row's observable unit. An untyped table cell whose column matches a coordinate key inherits that coordinate's unit. A matching arm can use both values, as in `demo.speed(x, y) = x / y`.

When a role declares coordinates, **every** row of that role must supply exactly those keys, once each, in any order. Units must match each coordinate's dimension. This also applies to masked rows and predictions that ignore the coordinate.

Use `coordinates` on an `Axes` artifact to document the source labels. For example, a catalogue may print `R/R0.3=0.5` for a dimensionless ring radius.

```plumb
role ring.scaled_radius
role ring.speed(ratio: ring.scaled_radius): km/s

artifact rings: Axes from "rings.json"
  coordinates (ratio: ring.scaled_radius from "R/R0.3")
```

This maps the printed key to `ratio` and leaves the row ID, table column names and data bytes intact. List all coordinates on the axis, omitting `from` where the names already coincide. Each source key must occur once. If the measured role has a coordinate signature, the axis must agree with it by both name and physical role. Tables and matrices aligned with the same vector must agree on the coordinate declarations, even when they use identical manifest bytes.

A label mapping asserts that the source already measures that quantity. Use a rule for a change of physical coordinate.

**2. `Table` (`plumb.table/v1`):**
```json
{
  "schema_version": "plumb.table/v1",
  "id": "demo_values",
  "columns": ["z", "m_B"],
  "rows": [
    {"label": "r1", "values": {"z": 0.1, "m_B": "18.50"}},
    {"label": "r2", "values": {"z": 0.2, "m_B": 20.10}},
    {"label": "r3", "values": {"z": 0.3, "m_B": 21.05}}
  ]
}
```

**3. `Matrix` (`plumb.matrix/v1`):**
```json
{
  "schema_version": "plumb.matrix/v1",
  "id": "demo_cov",
  "labels": ["r1", "r2", "r3"],
  "entries": [
    [0.01, 0.002, 0.002],
    [0.002, 0.01, 0.002],
    [0.002, 0.002, 0.01]
  ]
}
```

### Vector and matrix expressions

A literal such as `[2 m, 3 m]` is a vector. A literal such as `[[2, 1], [0, 3]]` is a matrix with one vector per row. Vectors are nonempty. All elements carry the same physical dimension, and all matrix rows have equal length. Use `v[i]` for a vector element and `M[i][j]` for a matrix entry. Indices start at zero and must be dimensionless integers. A non-point index enclosure gives `blocked domain_violation` if it contains no valid integer index and `unresolved` if it contains at least one. An invalid exact index gives `blocked domain_violation`. Vector and matrix expressions are evaluated strictly, so every element must be in domain, and provenance and assumptions propagate from the whole vector or matrix.

If an `if` condition is undecided and only one branch has an invalid index, the result is `unresolved`.

A pinned `Matrix` artifact can be indexed in stored row and column order. Its labels and square dimensions must match the declared axis manifest. Use `Matrix[unit]` to specify the common element unit in an expression. A bare `Matrix` has dimensionless entries when used this way.

A two-dimensional `FITS` image or a `CSV layout matrix` artifact can also be used in matrix expressions. Declare the row axis first and the column axis second for a rectangular matrix. In a FITS image, `NAXIS1` is the number of columns. Plumb uses the exact values of the decoded binary64 entries. Give the artifact one element unit or omit it for dimensionless entries.

Use `len(v)` for the vector length, `len(M)` for the number of matrix rows, `dot(u, v)` for the dot product of equal-length vectors, and `matvec(M, v)` when the vector length matches the number of columns. Use `transpose(M)` to exchange rows and columns. Products multiply the element units. Add and subtract arrays of the same shape and dimension element by element. Multiply an array by a scalar on either side, or divide an array by a scalar.

<!-- plumb:check -->
```plumb
def position = [2 m, 3 m]
def transfer = [[2, 1], [0, 3]]

claim first_component : matvec(transfer, position)[0] == 7 m
  expect conditional_result
  by exact_rational
```

### Interpolating tables

Use `interp_linear(table, "x_column", "y_column", x)` for the piecewise-linear interpolant. Use explicit column units in a pinned `Table` declaration, in header order. Inline tables have dimensionless columns. The input must carry the coordinate column's dimension. The answer carries the value column's dimension. Both functions require at least two rows with strictly increasing coordinates in table order. The grid includes both endpoints. A coordinate enclosure entirely outside the grid gives `blocked domain_violation`. If it crosses a grid boundary, Plumb needs a tighter enclosure to decide whether interpolation is defined. The result can remain `unresolved`.

For an input interval, linear interpolation encloses the values at both ends and at every knot inside the interval. An optional fifth argument to `interp_linear` gives a nonnegative error bound in the value column's units. Plumb widens the enclosure by that amount on both sides. Use `interval_enclosure` when the answer has width, or `exact_rational` when you can certify a single rational value.

Use `interp_monotone(table, "x_column", "y_column", x)` when monotonicity is the premise you can justify. The values in the table must be nondecreasing or nonincreasing. At a knot the answer is the tabulated value. Between knots it encloses all monotone continuations through the two neighboring values. For example, a typed limit in `Table[GeV, cm^2]` can enclose a cross-section limit between tabulated masses when the published limit is justified to be monotone there. If the enclosure straddles a comparison threshold, the check is unresolved.

Plumb treats repeated uses of such an enclosure as independent, so they do not cancel. This also applies to enclosures from a nonzero linear interpolation error bound. When both sides of a comparison use the same coordinate column, that column counts as shared data.

<!-- plumb:check -->
```plumb
table calibration(input, response)
  | low => 0, 1
  | mid => 2, 3
  | high => 4, 6

claim linear_midpoint : interp_linear(calibration, "input", "response", 1) == 2
  expect conditional_result
  by exact_rational

claim monotone_enclosure : 1 <= interp_monotone(calibration, "input", "response", 1) <= 3
  expect conditional_result
  by interval_enclosure
```

### Finite Artifact Sums and Products

Use `sum` or `prod` to fold over an inline table or typed table artifact in a
claim, definition, or prediction. Declare one unit per column in the artifact
type, in the JSON `columns` order. For the `z` and `m_B` columns above, write
`Table[Dimensionless, mag]`.

```plumb
artifact my_axes: Axes from "data/my.axes.json" rows 3
artifact my_table: Table[Dimensionless, mag]
  from "data/my.table.json"
  axes my_axes
  rows 3

claim magnitude_checksum: sum(r in my_table, r["m_B"]) == 59.65 mag
  by exact_rational

claim normalized_product: prod(r in my_table, r["m_B"] / r["m_B"]) == 1
  by exact_rational
```

The column units are declarations supplied by the author from the data release. The numeric JSON contains no column units to check them against. Each cell is scaled by its declared column unit.

When the source prints a column in scaled units, such as a peak flux in units of $10^{-8}$ erg cm$^{-2}$ s$^{-1}$ or $10^9 A_s$, keep the printed numbers in the data file and write the scale in front of the column's unit: `Table[Dimensionless, keV, 1e-8 erg/cm^2/s]`, `CSV[1e-9 Dimensionless]` or `Matrix[1e-16 erg^2/cm^4/s^2]`. Write a positive decimal scale, a space and the unit or `Dimensionless`, without `*`; reciprocal units stay unambiguous, as in `1e-3 1/s`. Every read of the column gives the exact physical quantity, so a printed `49.9` in a `1e-8 erg/cm^2/s` column reads as `4.99e-7 erg/cm^2/s`. The scale is part of the declared type: changing it changes the program digest, and diagnostics and `plumb doc` show it. Scaled units are allowed only among the element types of a `Table`, `CSV`, `FITS` or `Matrix` artifact. Everywhere else, use the plain unit (`P0112`). A vector observable on the same manifest can read a column in its `value` expression, for example `value my_table["m_B"]`. The column is converted from its declared unit to the observable unit. A vector's `select mask covariate` may read typed columns on the same manifest. Coordinate thresholds and comparison bindings must carry the column's physical dimension. Reading an observed response to select rows gives `blocked unconsumed_bias`, including when another declaration names the same column or the compared profile supplies the response. The row binder exposes the column names with those fixed units, so adding a redshift to a magnitude is a dimension error. Products require a dimensionless body, such as the ratio above. Sums and products traverse the exact manifest row order, and nested folds are supported within the evaluation budget. Table row labels, the axis digest and every declared column are checked before evaluation, including columns the expression does not use. The axis manifest must use one uniform row unit spelling.

Use `exact_rational` for exact checks and `interval_enclosure` for certified bounds on sums such as `sum(r in spectrum, ln(r["ratio"]) + sqrt(r["ratio"]) / pi)`. A bare `Table` needs column types before it can be folded. The table must contain at least one row and column. Each fold table may contain at most 65,536 cells, each numeric cell may contain at most 1,024 bytes, and the parsed numerators and denominators together may contain at most 16,777,216 bits. A claim has a shared evaluation budget of 750,000 expression steps, including nested folds, and expands at most 4,096 definition calls. A claim that exceeds either limit is `unresolved work_limit`.

A passing checksum certifies arithmetic on the supplied central values. With `interval_enclosure`, the reported endpoints bound numerical error. Statistical uncertainty propagation requires an explicit error model and the applicable covariance, including its off-diagonal entries. Fold inputs retain their shared data lineage when claims are used downstream. Use `plumb check --locked` to verify that source and data still match their recorded pins.

### Inline `table` — Small Tables Directly in `.plumb`

For small symbolic or exact rational tables (e.g., particle quantum numbers), you can declare an inline `table`:

```plumb
table sm_generation(mult, Y)
  | Q_L => 6, 1 / 6
  | u_c => 3, -2 / 3
  | d_c => 3, 1 / 3
  | L_L => 2, -1 / 2
  | e_c => 1, 1
```

### Look up a row or use its position

Use `lookup(r in readings where r["run"] == run and r["channel"] == channel, r["voltage"])` to select a single row by its measured coordinates or keys. The expression after the comma can use the selected row, the surrounding variables, and another lookup. For example, a sum over events can look up each event's calibration by run. Each column keeps its declared units.

Plumb checks the predicate on every row. Zero possible matches give `blocked domain_violation`. Two or more definite matches give the same result, even if another row is undecided. If an undecided predicate prevents Plumb from determining whether exactly one row matches, the result is `unresolved`.

Use `len(readings)` for the exact row count and `readings[i]["voltage"]` for an ordered read. The first row is at index zero. A negative, fractional, or out-of-range index gives `blocked domain_violation`. The index must be dimensionless, and an interval that does not determine one exact index gives `unresolved`.

These expressions work with inline tables and typed table artifacts. For CSV data, declare `CSV[...]` with `layout table` and one unit per header column, in header order. Inline tables use declaration order, and artifacts use their manifest order.

<!-- plumb:check -->
```plumb
table samples(time_s, voltage_v)
  | start => 0, 2
  | middle => 1, 4
  | end => 3, 8

def voltage_at_end: V =
  lookup(r in samples where r["time_s"] == 3, r["voltage_v"] * 1 V)

def area: V*s =
  sum(i in range(0, len(samples) - 1),
    (samples[i + 1]["time_s"] - samples[i]["time_s"]) * 1 s
    * (samples[i]["voltage_v"] + samples[i + 1]["voltage_v"]) * 1 V / 2)

claim endpoint: voltage_at_end == 8 V
  expect conditional_result
  by exact_rational

claim trapezoids: area == 15 V*s
  expect conditional_result
  by exact_rational
```

Integer folds visit `lo` through `hi - 1` in ascending order. Both bounds must be exact, finite, dimensionless integers. Reversed bounds give `blocked domain_violation`. Equal bounds give an empty sum of zero or an empty product of one. The range is limited to 65,536 terms, and product bodies must be dimensionless. The example computes the trapezoid sum on the stated samples. A bound on the physical integral requires separate information about the signal between samples.

### `role` — What a Quantity Is

A `role` identifies a measurable quantity by name. For example, $D_M/r_d$ and $D_H/r_d$ are distinct roles with the same dimension. Observables record roles. Predictions and rules produce them. A role has an optional unit and description and defaults to `Dimensionless`.

```plumb
role cosmo.hubble_constant: km/s/Mpc "Present-day expansion rate H0."
role cosmo.redshift
role cosmo.rate(z: cosmo.redshift): km/s/Mpc

roles bao {
  d_m_over_r_d(z: cosmo.redshift) "Transverse comoving distance over drag horizon"
  d_h_over_r_d(z: cosmo.redshift) "Hubble distance over drag horizon"
}
```

`roles <prefix> { ... }` adds the prefix to each entry, giving `bao.d_m_over_r_d` and `bao.d_h_over_r_d` above. Use `plumb list roles` to find standard roles and their coordinate signatures.

In `cosmo.rate(z: cosmo.redshift)`, `z` names the input and `cosmo.redshift` identifies its physical meaning and dimension. A coordinate must name a declared role. Importing that role under an alias preserves its identity. A scale factor and a redshift are both dimensionless, yet a scale factor cannot supply this input.

### `nuisance` and Top-Level `bounded`

```plumb
-- Synthetic shared Gaussian nuisance for a magnitude zero-point.
nuisance zp_phot : mag ~ gaussian(sigma = 0.015 mag)
  assuming calibration.synthetic_photometric_offset, stat.gaussian_errors

-- Synthetic deterministic bound for a common magnitude shift.
bounded ceph_metal_sys : abs(delta) <= 0.020 mag
  assuming calibration.synthetic_metallicity_shift
```

### `measurement`, `inference`, and `benchmark`

All three declare observables with shape `<role>`, `<role> as <unit>`, or `Vector[<axes_artifact>, <unit>]`:

- `<role>` takes its unit from the declared role. `<role> as <unit>` states the unit, which may be any unit of the role's dimension (a `Mpc` role recorded in `kpc`); another dimension is `P0301`.
- `Vector[<axes_artifact>, <unit>]` has one row per item of the axis manifest, and every row names its own declared role.

- Use **`measurement`** for empirical data. It cannot carry `ontology` assumptions (`P0322`).
- Use **`inference`** for a model-conditioned or derived summary. Declare any required `ontology` assumptions with `conditioned on ... requires ...`.
- Use **`benchmark`** for a reference value or synthetic prediction. Name its inputs with `derived from ...` (`P0321`).

A `benchmark` declares an observable. Inside a theory, `predict` maps the theory to a role. Both can supply the model side of a comparison. In the example below, `benchmark.table` is an opaque source tag. Only the word at the start of the declaration introduces the benchmark.

<!-- plumb:check -->
```plumb
role lab.ratio
assumption stat.lab: statistical "Gaussian reading error."
measurement reading: lab.ratio = 2 +- 0.1 assuming stat.lab
benchmark reference: lab.ratio {
  value 2
  derived from benchmark.table
}
theory fixed { predict lab.ratio = 2 }
compare against_reference: reading ~ reference
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt
compare against_theory: reading ~ fixed
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt
```

Write a scalar Gaussian reading as `value +- sigma Unit` so one unit applies to both numbers. Append `assuming` to name the statistical premise. Omit the unit for a dimensionless quantity. Add a braced block after the reading when you need extra clauses such as `conditioned on`, `derived from`, or `bounded`.

```plumb
measurement length: lab.length = 2.4 +- 0.1 m assuming stat.gaussian_errors
```

Available stages inside an observable block (order matters — it is the forward model from physical truth to recorded data):

```plumb
inference example_obs : Vector[my_axes, mag] {
  value          my_table["m_B"]
  transform      x => x - 0.012 mag
  shared         zp_phot along ones
  shared         ceph_metal_sys along 1
  bounded        local_dust : abs(delta) <= 0.02 mag along my_table["dust"]
  noise          gaussian(cov = my_cov) assuming stat.gaussian_errors
  select         mask covariate my_table["z"] > 0.05
  derived from   upstream_anchor
  conditioned on fiducial_fit requires ontology.cold_dark_matter, regime.near_fiducial
    valid when abs(predicted / fiducial - 1) <= 0.1
  assuming       calibration.synthetic_photometric_offset
}
```

Key stage notes:
- `noise` supports `gaussian(sigma = <expr>)`, `gaussian(cov = <matrix>)`, `gaussian(precision = <matrix>)`, `published_null(sigma = <expr>, p_value = <p>)`, `published_limit(confidence = <p>)`, and `published_interval(lower = <quantity>, upper = <quantity>, level = <p>) assuming <construction>`. Post-selected coincidence efficiency is declared with `select truncate latent coincidence(efficiency = <eta>)`.
- `select` supports:
  - `select mask covariate <pred>` — ignorable selection on independent covariates (e.g., `my_table["z"] > 0.05`).
  - `select model coordinate curve["rest_energy"] == wimp.rest_energy` selects the tabulated row at the compared theory's predicted rest energy.
  - `select truncate observed <pred>` — non-ignorable outcome selection (e.g., `select truncate observed x < 24.5 mag`, where `x` is the implicit variable denoting the current observed value at that stage, or a table column like `my_table["m_B"] < 24.5 mag`).
- **Stage order:** `transform`, `bounded`, and `select` are applied in declared order (for example, placing `transform x => x - 0.012 mag` before vs after `select truncate observed x < 24.5 mag` changes which rows survive, and a `transform` after a `bounded` stage scales that systematic!). `noise` and `shared` Gaussian nuisances commute in the pooled covariance.
- `supersedes <observation> when not <assumptions>` marks a deeper-tier `measurement` or `inference` that replaces a compressed summary when an audited candidate does not satisfy one of the listed assumptions. Each listed assumption must appear in the summary's `conditioned on ... requires` clause, and neither side may be a `benchmark` (`P0323`). On a scope block, `when <routed observations> accept chi2 <= <number>` sets the cut for the complete replacement group. For tier routing under audit, see [Verdicts & Receipts](06-verdicts-and-receipts.md).
- `derived from benchmark.common` names an opaque data source. Reusing the same tag across observations blocks an independence assumption. Reusing it across a model and its observation blocks circular calibration.
- Use `CSV layout table` with a header and one axis. The optional `labels "id"` and `objects "object_id"` pins check row identities against the manifest. Use comma (default) or space as the delimiter. Fields may be double-quoted. Inside quotes, delimiters are literal and `""` represents one quote. Each record occupies one line. `layout matrix` reads numeric rows, and `layout count_prefixed` reads the dimension followed by its square in entries. Declare matrix axes in order. A square CSV covariance can name its common axis once. Nonzero decimal covariance entries must fit the normal binary64 range.
- A `FITS` artifact reads a finite binary32 or binary64 primary image, a fixed-width `BINTABLE`, or a losslessly tiled image. Use `hdu 2` for the first extension or `hdu "EXTNAME"` to select by extension name. The default is the primary image if populated, or the sole extension if the primary is empty. A binary table has one axis, scalar numeric columns (`B`, `I`, `J`, `K`, `E`, or `D`) and fixed-width ASCII columns. Use `labels` and `objects` to verify identities. To fold over a FITS or CSV table, declare one unit per numeric data column in header order, omitting columns pinned as labels or objects, as in `FITS[mag, Dimensionless]`. Use `axes A` for an image vector and `axes A, A` for a square covariance. Tiled images support `NOCOMPRESS`, `GZIP_1`, `GZIP_2`, and integer `RICE_1`. FITS image axes follow row-major data order.
- Declare a catalogue of stable object IDs with `catalogue sky: "Survey object identifiers"`. Declare a data release with `release dr1: "First public data release" objects sky`. Bind an Axes artifact to it with `release dr1`. Each manifest item may give an `object` string from that catalogue. Rows with the same ID in the same release must agree on role, unit, coordinate and object. A release can declare `covariance C` over a manifest covering all its registered rows. A scalar can name the entire release in `derived from dr1`.
- Comparisons report shared release rows as `Duplicate`, repeated lineage as `SharedLineage`, common catalogue objects as `SharedObjects`, and nonzero cross-covariance between disjoint release rows as `ReleaseCoupled`. The receipt records the class, count and up to eight identifiers.
- A **lineage-only** `inference` (no `value` stage) can represent a shared posterior origin (like `planck_2018_base_lcdm_posterior` in `std.cosmology.cmb.planck_2018`) so downstream marginals (`planck_2018_h0`, `planck_2018_rd`) share a common `derived from` parent and cannot be combined as independent Gaussians.

In a published upper-limit curve, the quantity being limited can be a scalar model parameter. Declare the scan coordinate on the axis itself. For instance, the LZ and XENONnT axes in `std.astroparticle.dark_matter_recoil` use `coordinates (rest_energy: wimp.rest_energy from "m_chi_c2")`.

Suppose `curve` is a `Table[GeV, cm^2]` on axis `scan`. The candidate’s rest energy selects the row. This example requires the reference halo assumption used to infer the limit.

```plumb
inference upper_bound: Vector[scan, cm^2] {
  value curve["upper_limit"]
  select model coordinate curve["rest_energy"] == wimp.rest_energy
  noise published_limit(confidence = 0.9)
  conditioned on recoil_fit requires regime.reference_halo
}
```

When the axis or role declares coordinates, the selected table column must name one of those coordinates and the model must supply its declared role. The column and manifest must agree in physical units on every row, including rows outside the selected point.

A candidate that predicts `wimp.rest_energy = 9000 MeV` selects the 9 GeV row, even with a separate binding `at wimp_rest_energy = 40 GeV`. An imported alias denotes the same role. The role must have one certified value across the supplied point or box, and the selection must identify exactly one row. With `exclusion_contour`, an off-grid prediction yields `unassessed no_applicable_checker`. Selecting an observed response column through an alias of the same table yields `blocked unconsumed_bias`.

For a deliberate lookup at a user-supplied energy, write `select mask covariate curve["rest_energy"] == query_energy` and bind `at query_energy = 40 GeV`.

### `def` — Pure Functions & Expressions

```plumb
def E_flat(z : Dimensionless, Omega_m : Dimensionless) : Dimensionless =
  sqrt(1 + Omega_m * ((1 + z)^3 - 1))

def I_flat(z : Dimensionless, Omega_m : Dimensionless) : Dimensionless =
  integral(u in range(0, z), 1 / E_flat(u, Omega_m))
```

A user declaration with a built-in name, such as `def range`, shadows the built-in in its lexical scope.

Add `when` before `=` to state where a definition applies. The guard can read the
function's parameters and, inside a theory, the theory's members. It uses the
same comparisons and logic as `if`, including chained comparisons and units.

<!-- plumb:check -->
```plumb
def fractional_radius(r: km): Dimensionless when 3630 km < r < 5600 km =
  r / 6371 km

claim middle_mantle: forall r in [4000 km, 5000 km], fractional_radius(r) < 1
  expect conditional_result
  by interval_enclosure
```

Plumb checks the guard before using the definition, including calls from other
definitions, predicates, and predictions. A guard proved false produces
`blocked domain_violation`. If Plumb cannot certify that the guard holds over
the input range, it reports `unresolved bound_too_loose`. For example, a
comparison can remain unresolved when its parameter box straddles a guard
boundary even though a proposed witness satisfies the guard. Narrow the input
range or use an `if` branch that establishes the required bound. In a
`consistency_graph` comparison, Plumb tightens integrals and certified roots in
an undecided guard and then splits the parameter box. A guard proved false on
part of the box reports `unresolved bound_too_loose` for that subbox, and a box
that still needs splitting after `max_validated_boxes` subboxes reports
`unresolved work_limit`. A supplied witness never replaces this check over the
whole box.

A `def ... when` guard checks each call. A rule's [`valid when` clause](#rule--reviewed-role-to-role-maps) checks the input roles supplied to that rule.

A parameter typed `Function[argument units..., result unit]` takes a definition
by name: a top-level `def`, a member definition or backend range binding of the
calling theory, or a theory's `Function` parameter. Plumb checks the call as if
the definition's body were written at the call site with that name in place of
the parameter, so guards, certificates and refusals are those of the written-out
form. Inside a theory the name reads the compared theory's member, including a
member a child theory replaces.

<!-- plumb:check -->
```plumb
def window_sum(D: Function[Dimensionless, Dimensionless], lo, hi): Dimensionless =
  sum(l in range(lo, hi), D(l))
def triangular(l) when l >= 0 = l * (l + 1) / 2

claim first_four: window_sum(triangular, 0, 4) == 10
  expect conditional_result
  by exact_rational
claim negative_multipole: window_sum(triangular, -1, 1) == 0
  expect blocked domain_violation
  by exact_rational
```

Supported expression forms:
- Arithmetic: `+`, `-`, `*`, `/`, `^`, unary `-`
- Comparisons & logic: `==`, `!=`, `<`, `<=`, `>`, `>=`, `and`, `or`, `not`
- Built-in constants & math: `pi`, `inf`, `ones` and the functions in [Expressions, Built-In Functions & Control Forms](#expressions-built-in-functions--control-forms)
- Indexing: `my_table["col_name"]`
- Binders & aggregations: `integral(u in range(a, b), body)`, `sum(row in my_table, body)`, `prod(...)`, `let x = e1 in e2`, `if cond then e1 else e2`

Circular functions take an angle. For example, `sin(90 deg)` is exactly `1`, and one degree equals 3600 arcseconds. `tan(a)` requires an angle range free of poles. The principal inverse functions `asin`, `acos`, and `atan` return angles. The hyperbolic functions `sinh`, `cosh`, and `tanh` take and return dimensionless values.

Use `deriv(x, e)` for a partial derivative with respect to an independent scalar coordinate. Its unit is the unit of `e` divided by the unit of `x`. For example, `deriv(a, sin(a)) * 1 rad` equals `cos(a)`. Through an `integral`, `deriv` differentiates under the integral sign and adds the terms from limits that depend on `x`. A derivative at a pole, a domain hole, an unresolved branch boundary, or a point where the arguments of `max` or `min` are equal cannot be certified.

Integration limits may depend on parameters in predictions and `certified_quadrature` claims. Plumb encloses the integral for each parameter assignment, including assignments that reverse the limits. Use consecutive `forall` binders with finite intervals to check a bound over a parameter box.

<!-- plumb:check -->
```plumb
claim decay_integral : forall a in [1, 2],
  integral(x in range(0, a), exp(-x)) < 0.9
  expect conditional_result
  by certified_quadrature
```

Use `certified_root` when a model defines a coordinate implicitly. The bracket endpoints must be strictly ordered with compatible units. Plumb checks that the residual has a derivative of one strict sign throughout the bracket and that the endpoint values enclose zero. An endpoint may itself be the root. For parameter boxes these conditions must hold for every assignment in the box being evaluated. The result encloses all corresponding roots. Its width can reflect parameter variation as well as numerical precision.

<!-- plumb:check -->
```plumb
def implicit_coordinate(p : Dimensionless) =
  certified_root(x in range(1, 2), x^6 + p * x^3 - 18)

claim coordinate_bound : forall p in [1, 2], 1.4 < implicit_coordinate(p) < 1.7
  expect conditional_result
  by interval_enclosure
```

Root enclosures can be used in interval claims and theory predictions checked by `consistency_graph`. Use a bracket on which the residual is differentiable with a derivative bounded away from zero. The residual may contain integrals with constant limits, which Plumb differentiates under the integral sign, refining the integration panels and subdividing the bracket together. If that slope still has both signs when the root's work limit runs out, the check is `unresolved work_limit`; narrow the bracket. A residual that is undefined at a point Plumb samples in the bracket gives `blocked domain_violation`, and a residual that exhausts the evaluation budget gives `unresolved work_limit`. An integral whose limits move with the root variable is refused as `blocked unsupported`; substitute `t = a + (b - a) * u` to integrate over fixed limits. Plumb currently requires an explicit formula if you need derivatives of the root as a function of other parameters.

### `theory` — Parameters, Assumptions, Definitions, and `extends`

```plumb
theory flat_lcdm {
  param H0 in [50, 90] km/s/Mpc
  param Omega_m
  param r_d : Mpc
  assume ontology.cold_dark_matter, regime.flat_lcdm_background
  def H_at(z : Dimensionless) : km/s/Mpc = H0 * E_flat(z, Omega_m)
}
```

- Start every theory or mixin parameter with `param`. Write `param x` for a dimensionless parameter or `param x: Unit` for a typed parameter. To give it a default box, write `param x in [lo, hi]`, `param x in [lo, hi] Unit`, or `param x: Unit in [lo, hi]`. A `consistency_graph` comparison uses the default box when it has no explicit `at` binding for that parameter.
- `assume <assumption>, ...` lists the premises the theory itself vouches for.
- `def` members are functions and constants of the theory.

Use `where` to restrict the domain jointly across parameters. This CPL prior requires their sum to stay below zero.

```plumb
theory cpl_prior {
  param w0 in [-3, 1]
  param wa in [-3, 2]
  where w0 + wa < 0
}
```

All `where` clauses must hold. Predicates can read theory parameters and definitions, use chained comparisons, and combine comparisons with `and`, `or`, and `not`. Compared quantities must have compatible units. In `consistency_graph`, the clauses restrict the parameter boxes. Plumb certifies each reported witness against all clauses and reports `blocked domain_violation` for a parameter value fixed with `at` (or `--fix`) outside the domain or a domain it can prove empty. Lean goals, proofs, and refutations use the clauses as hypotheses.

### Extending a theory

Use `extends` to change a theory while keeping its other predictions and constraints.

```plumb
theory early_shift extends flat_lcdm {
  param eps : Dimensionless in [0, 0.1]
  assume ontology.cand.early_shift
  override def H_at(z : Dimensionless) : km/s/Mpc = (1 + eps) * H0 * E_flat(z, Omega_m)
}
```

The child inherits the parent's parameters, definitions, assumptions, predictions and `where` clauses. Additional clauses restrict the domain further. A cycle in the `extends` chain gives `P0330`.

- Use `param`, `def` or `predict` for a new declaration. Replacing an existing one requires `override`. A missing target or an implicit replacement gives `P0324`. Replace each member or role at most once.
- `override param` can change a parameter box or let a fixed scalar vary. `override def` can change a definition or fix a parameter. Preserve the argument count and dimensions of the inherited member (`P0301`).
- After `override def` fixes a parameter, remove its `at` binding from claims and comparisons. A comparison can still use `at` for a separate prediction coordinate with the same name.
- `override predict instrument.distance = reading` replaces the prediction for that role, including its premises. For a group, write `override predict group_name { ... }`. Every role in the group must already have a prediction. Put new roles in a separate `predict` declaration.
- An inherited prediction reads the child's members. If a replacement changes a dependency, even through a helper or a sibling role, the prediction loses its inherited `assuming` premises. Restricting a parameter to a subinterval with the same type and backend preserves those premises. Plumb compares the bounds after unit conversion.
- Write `relax premise, bundle` inside the child to withdraw assumptions granted by the parent or its active predictions. The withdrawal also applies to inherited predictions and further descendants. The child cannot grant the same premise at the same time. A later descendant can explicitly restore it with `assume` or a prediction's `assuming` clause.

An inherited `where` clause can also depend on a replaced member. Suppose `base` declares a parameter `cap` and a definition `cutoff`. The two qualified names have different meanings.

- `base.cap` reads the parameter on the selected theory, even if an intermediate theory fixed it with `override def`.
- `base.cutoff` uses the formula declared in `base`. Parameters in its formula or its validity condition still read their values on the selected theory.

When a prediction calls a definition on a sibling theory, that definition uses the sibling's own parameter values. A missing value stays unresolved. See [the calibrated range example](05-composition-and-ladders.md#when-a-calibration-depends-on-the-tested-range).

In a frozen audit, changing a trusted ancestor's dependencies or relaxing a premise can remove the authority to use its grants. Any premise asserted by the candidate needs scope permission. Conditioning may then require a different observation supplied by the referee.

<!-- plumb:check -->
```plumb
assumption regime.fixed_offset : regime
role instrument.distance : m

theory fixed_offset {
  param offset in [0, 0] m
  assume regime.fixed_offset
  def reading = 10 m
  predict instrument.distance = reading
}

theory fitted_offset extends fixed_offset {
  override param offset in [-1, 1] m
  override def reading = 10 m + offset
  relax regime.fixed_offset
}

theory calibrated_offset extends fitted_offset {
  override predict instrument.distance = reading + 0.1 m
}

measurement distance : instrument.distance = 10.5 +- 0.1 m {}
compare check_offset : distance ~ fitted_offset
  accept chi2 <= 1
  expect compared
  by consistency_graph

compare check_calibration : distance ~ calibrated_offset
  at offset = 0.4 m
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt
```

Use the child's name in `compare`, `audit`, or another `extends` declaration. An audit's complexity accounts for free parameters, charged numeric literals, and withdrawn assumptions.

### Assumption bundles and mixins

`assumptions early = regime.background, calibration.ruler` names a list of premises. The list may contain other bundles. Use a bundle anywhere an assumption list is accepted, including `assume`, prediction `assuming`, rule `requires` and `grants`, observable conditioning and supersession, `scope allow`, and `relax`. Import a bundle by name with `import my_module (early)` or qualify it as `my_module.early` after importing the module. Plumb expands bundles at the point of use and counts each premise once. In an audit, candidate grants from a bundle need the same scope permission as premises written directly in the candidate.

A `mixin` packages parameters, definitions, theory-wide assumptions, and predictions. Write `include <mixin>` inside a theory or another mixin. Mixins can be imported like other declarations. Their predictions and definitions can refer to members of the theory that includes them, with dimensions checked in that theory. A comparison can name the resulting theory or one of its named prediction groups, such as `T.grp`.

- The same mixin contributes its members once, even when included along several paths. Two distinct mixins in one theory cannot declare the same member or predict the same role.
- Use mixins for independent components. An inclusion cannot silently replace an inherited member or prediction. Write any `override` or `relax` in the host theory. A direct replacement of a mixin member or role also requires `override`.
- A host member cannot shadow a module definition read by the mixin. Give the member a distinct name.
- A mixin prediction loses its premises if a replacement changes a member or sibling role it reads. Narrowing the same parameter box preserves its premises.
- A candidate's included assumptions and prediction premises require scope permission. The audit prices parameters and numeric literals introduced by the inclusion.
- Bundles and mixins must have acyclic dependencies (`P0330`).

### `predict` — From a Theory to Roles

Write `predict <role> = <expression>` inside a theory to supply a value for that role. A named group can predict several roles together.

```plumb
theory background extends flat_lcdm {
  predict cosmo.hubble_constant = H0
    assuming regime.low_z_cosmography

  predict lcdm_bao assuming regime.template_near_fiducial {
    bao.d_m_over_r_d(z) = c * I_flat(z, Omega_m) / (H0 * r_d)
    bao.d_h_over_r_d(z) = c / (H0 * E_flat(z, Omega_m) * r_d)
    bao.d_v_over_r_d(z) = (z * d_m_over_r_d(z)^2 * d_h_over_r_d(z))^(1/3)
  }
}
```

- Every target is a declared role, every arm is labelled with one target (by its full path or its last segment), and every target has exactly one arm (`P0302`, `P0121`).
- An arm's body has the dimension of its role (`P0301`).
- Coordinates bind **by name**, even when there is only one. A row labelled `a=0.5` cannot supply a binder `z`, even with `at z = 0.5`. Omit all binders for a prediction independent of the coordinates.
- An `at z` binding supplies a local coordinate when the prediction takes `z` as an argument. If the same check also needs an independent theory parameter named `z`, give them distinct names. Plumb refuses an ambiguous binding with `axis_mismatch`.
- For a role with a coordinate signature, write the binders in declaration order. A scalar observation with no row coordinates needs an explicit `at` value for each binder. One `at` binding may serve multiple arms only for the same coordinate role. A role call must supply every declared coordinate, even when the chosen prediction is constant. Pass a binder of the required role, a value produced by that role or a named fixed value such as `d_v_over_r_d(z = 0.106)`.
- For a role without a signature, one matching row coordinate may share an arm with other binders supplied by `at`. With several row coordinates the names must match the arm's binders exactly, in any order. Duplicate names, unexpected keys and incompatible units block the comparison. A row without coordinates can use matching `at` bindings. When forwarding a binder positionally to a role without a signature, its label must match the receiving binder. Give both roles coordinate signatures to establish a shared physical meaning across different labels.
- An arm may read a sibling role by its last segment or full path, as a value or applied to binders (`d_m_over_r_d(z)`). A binder or theory parameter of the same name takes precedence; write the full path to read the role.
- A prediction's `assuming` clause satisfies `conditioned on ... requires` and enters the ledger only when that prediction is evaluated.
- Append `shared <bounded> along <weight>` to an arm when the prediction itself is only known to within a worst-case bound, for example the certified error of a surrogate: `predict cosmo.omega_de = omega_hat(lam) shared surrogate_error along 1`. The weight is an exact dimensionless number. The systematic's bound has the role's dimension, and its `assuming` premises enter the ledger with the prediction. `bounded_gaussian`, `gaussian_ldlt`, `consistency_graph` and `exclusion_contour` carry the shift with the opposite sign to an observation's, so the same systematic on both sides cancels. A rule or another arm of the theory that reads the shifted role gives `blocked unconsumed_bias`: declare the propagated systematic on the prediction of the role you compare instead.

### `rule` — Reviewed Role-to-Role Maps

A rule derives roles from other roles independently of the theory. `requires` lists premises that must already hold. `grants` lists premises the rule contributes when applied.

```plumb
rule alpha_drift_from_log_slope: (atomic.alpha_log_slope, cosmo.hubble_constant) -> atomic.alpha_drift
  grants regime.alpha_log_slope_today
  = -alpha_log_slope * hubble_constant

rule brans_dicke_ppn: (gravity.scalar_tensor_omega) -> gravity.ppn_gamma_minus_one
  requires regime.unscreened_solar_system
  grants regime.ppn_metric
  = -1 / (2 + scalar_tensor_omega)

rule product_from_background : (cosmo.hubble_constant, cosmo.drag_horizon) -> cosmo.h0_rd, cosmo.rd_over_h0
  {
    cosmo.h0_rd = hubble_constant * drag_horizon
    cosmo.rd_over_h0 = drag_horizon / hubble_constant
  }
```

A rule can limit its numeric domain with one or more `valid when` clauses after `requires` and `grants`. Each clause compares a declared input role to a numeric literal of the same dimension. For a dimensionless input, `valid when mod(input, 1) == 0` requires an exact integer. A continuous interval containing nonintegers fails this guard. For example, a rule with a lifetime input can specify a closed interval:

```plumb
rule local_response: (neutron.total_mean_life) -> bbn.helium_mass_fraction
  requires ontology.sbbn_beta_decay, regime.yeh_2023_local_helium
  valid when total_mean_life >= 868.4 s
  valid when total_mean_life <= 888.4 s
  = yeh_2023_helium(total_mean_life)
```

Plumb checks the inputs supplied by the selected prediction or rule chain on each selected row. Every bound must hold over the entire declared comparison box, even if a proposed witness satisfies it. A failed or uncertifiable bound produces `blocked domain_violation`. Guarded inputs require scalar expressions with known dimensions throughout. Use the compared theory's parameters and unqualified members. Coordinate-taking arms, implicit table rows, and theory-qualified member references cannot certify an input bound. A `def` called from an input expression must also satisfy any guard declared with `when`.

Inside an arm each input role is in scope by its last segment or full path. Arms follow the same coordinate rules as prediction arms.

To compare a redshift prediction with values indexed by scale factor, write the conversion explicitly. This example assumes a positive scale factor normalized to one today and uses a toy linear distance law.

<!-- plumb:check -->
```plumb
role epoch.scale_factor
role epoch.redshift(a: epoch.scale_factor)
role demo.distance(z: epoch.redshift): m
role demo.length(a: epoch.scale_factor): m

def redshift_at(a): Dimensionless when a > 0 = 1 / a - 1

rule convert: (demo.distance) -> epoch.redshift, demo.length {
  epoch.redshift(a) = redshift_at(a)
  demo.length(a) = distance(redshift(a))
}

theory model { predict demo.distance(z) = z * 1 m }
measurement observed: demo.length = 1 +- 0.1 m
compare point: observed ~ model at a = 1/2
  accept chi2 <= 1
  expect compared
  by gaussian_ldlt
```

Here `redshift(a)` has role `epoch.redshift`. Passing `a` directly, even as `distance(z = a)`, fails the role check (`P0302`). A coordinate with the wrong dimension gives `P0301`.

For a role without a theory prediction, Plumb looks for a chain of up to six rules whose starting inputs the theory can predict. Each evaluated rule's grants enter the ledger and count toward conditioning. The receipt records the chain in `bridge_id`.

- A prediction of the theory always outranks a rule.
- No chain: `blocked missing_bridge`. Two chains (two predictions of the same theory onto the role, or two rules that both reach it): `blocked ambiguous_bridge` — Plumb never picks one for you.
- Rules must not form a cycle (`P0330`).

### `condition`

```plumb
-- Condition defines a reusable correspondence requirement over any theory `T : Theory`
condition weak_field_limit(T : Theory, delta : Dimensionless) =
  forall x in (0, delta], 0 <= T.support_ratio(x) - 1 <= (1 - delta)^(-1/2) - 1
```

### `claim` and `compare`

**`claim`** verifies pure mathematical, symbolic, quadrature, scaling, or Lean-certified statements:

```plumb
claim scaling_degeneracy :
  forall s in (0, inf), invariant background.lcdm_bao under (H0, r_d) -> (s * H0, r_d / s)
  expect conditional_result
  by exact_scaling

claim my_identity : 1 + 1 == 2
  expect conditional_result
  by exact_rational

-- Sidecar Lean 4 proof (target generated by `plumb lean goal`, scaffolded by `plumb lean init`):
claim grav_u1 : sum(f in sm_family_charges, f["d3"] * f["d2"] * f["Y"]) == 0
  assuming math.sm_three_weyl_families
  by lean "particle/proofs/grav_u1.lean"

-- Existing local Lake project theorem:
claim balance : 1 / 2 + 1 / 2 == 1
  by lean theorem Model.balance from lake "formal" module Model

-- Explicit Lean 4 counterproof (verifies ¬P and reports `conflict`):
claim impossible : 1 == 0
  expect conflict
  by lean refute "proofs/impossible.lean"
```

A claim can discharge stated premises, including premises declared in an imported module. Write `discharges <premise>, ...` among its clauses before `by`:

```plumb
claim rvm_expansion_positive: forall z in [0, 2], forall om in [0.2, 0.4], forall nu in [-0.01, 0.01], rvm_e2(z, om, nu) > 0
  discharges math.cand.rvm_expansion_positive
  by interval_enclosure
```

Claims can also test theory-condition correspondence (`T supports cond(...)` / `T conflicts cond(...)`), supply explicit `witness x = ...`, and declare `assuming ...`.

An `ode` proposition states that closed-form surrogates track the solution of an initial value problem within a residual and an error bound. Check it `by ode_residual` (see [Certify an ODE surrogate](07-checkers-and-diagnostics.md#certify-an-ode-surrogate)):

```plumb
-- Taylor polynomials of sin t and cos t for x' = v, v' = -x.
claim oscillator:
  ode t in [0, 1] {
    x' = v from 0 approx t - t^3 / 6 + t^5 / 120 - t^7 / 5040,
    v' = -x from 1 approx 1 - t^2 / 2 + t^4 / 24 - t^6 / 720 + t^8 / 40320
  } residual <= 0.00003, error <= 0.0001
  by ode_residual
```

A surrogate can carry its own `residual <= eps, error <= delta`. Surrogates can also come in contiguous pieces after a system declared without them, `ode t in [0, 2] { y' = -y from 1 } on [0, 1] { y approx s0 } residual <= eps, error <= delta on [1, 2] { y approx s1 } residual <= eps, error <= delta`.

**`compare`** tests one or more observables against a model: a `theory` (each observed role is produced by the theory's one prediction onto it, or by a chain of rules), a named prediction group (which must target every observed role), another observable `obs1 ~ obs2`, or a `condition`:

```plumb
-- Point evaluation with exact `at` bindings
compare single_point : obs_a ~ my_theory
  at     H0 = 70 km/s/Mpc, Omega_m = 0.3
  accept chi2 <= 16
  expect compared
  by gaussian_ldlt

-- Joint multi-observable consistency over a compact parameter BOX (`in [lo, hi]`)
compare network_check : obs_a, obs_b, obs_c ~ my_theory
  at     H0 in [60, 80] km/s/Mpc, r_d in [140, 155] Mpc, Omega_m = 0.3
  accept chi2 <= 25
  expect compared
  by consistency_graph
```

Supported `accept` budgets include `chi2 <= B`, `chi2 < B`, and `abs(pull) <= B` (and reversed forms like `B >= chi2`). Always supply a dimensionless budget; dimensional budgets are refused. Under `consistency_graph`, a budget's threshold must be fixed: reading `chi2`, `pull`, `p_value`, or `excess` is refused.

Notes on `compare` bindings and multi-observable comparisons:
- `at` only needs to bind parameters the evaluated arms actually read. Under `consistency_graph`, a parameter left unbound takes the default box its theory declares (`name in [lo, hi]`).
- For a unitful interval in `at`, write either a trailing shared unit (`name in [lo, hi] Unit`) or a unit on each endpoint (`name in [lo Unit, hi Unit]`), matching theory parameter boxes. Do not attach units both inside and after the brackets.
- A comparison against a theory resolves each observed role separately, so the observables may record distinct roles and units, and several observables of one role share one prediction (under `gaussian_ldlt`, `bounded_gaussian`, and `consistency_graph`).
- Naming a prediction as the model selects that prediction even when its theory has another prediction onto the same role.
- Run `plumb fmt <file>...` to normalize layout and decimal spelling. Scientific notation such as `2.1e-5` keeps its exponent. A declaration wider than 100 columns breaks at operators, call arguments, list commas, `let` bindings, `if`/`else` branches and `ode` equations; quoted statements move to their own line but are never split. Comments stay where you wrote them.

### Scopes and audit policies

```plumb
scope hubble_audit {
  check first_check
  check second_check after first_check
  open cluster_lensing "Cluster lensing still needs a check."
  note sample "The sample covers the northern field."
}
```

If `first_check` fails to pass, Plumb blocks `second_check` pending that upstream result. An `open` entry adds an unassessed obligation. Use `note [name] "text"` for a caveat that appears in the receipt and leaves coverage and the verdict unchanged.

When an equation is missing, name the kind of link, its input roles and its output role.

- Use `physical` for an unknown physical relation, such as the effect of an altered force on stellar luminosity.
- Use `measurement` for an unknown response of an instrument, selection procedure or estimator. Even with a known brightness change, the effect on a fitted distance may be unknown.

```plumb
role stars.brightening: mag
role ladder.distance_shift: mag
assumption regime.fixed_sample: regime "The same stars enter both fits."

scope calibration {
  open reduction: measurement (stars.brightening) -> ladder.distance_shift requires regime.fixed_sample "How does the fitted distance respond to a change in individual stellar magnitudes?"
}
```

`requires` is optional. The roles and premises must exist. `plumb discover` follows this possible dependency in either direction and labels the question. An `open` entry supplies no value and grants no premise. Even predicting the output directly leaves this question open. To close it, the referee must replace the entry with a reviewed calculation and check.

A referee can freeze observations, acceptance budgets, and audit policies before selecting a theory. A block can depend on a structural claim or another block in the same scope. In a multi-observation block, `obs.chi2` names the score for that observation and `chi2` names the joint score.

```plumb
scope distance_tests {
  baseline reference_theory
  limit price <= 3, free_parameters <= 3
  alpha 0.05
  allow calibration.reviewed
  check anchor: local_distance accept chi2 <= alpha
  check pair: local_distance, distant_distance
    accept local_distance.chi2 <= 9, distant_distance.chi2 <= 4, chi2 <= 10
    after anchor
}
```

For a single published limit or interval, write `check endpoint: observation by exclusion_contour`. Its published endpoints supply the acceptance criterion. Plumb compares the predicted enclosure (or point value when parameters are fixed via `plumb audit --fix`) against the published endpoints; a box that straddles an endpoint remains unresolved. Plumb evaluates each endpoint block individually, lists evaluated block IDs in `global_joint.measures["joint.endpoints"]`, and builds the joint Gaussian score from Gaussian blocks only.

Frozen scope policies:
- `baseline <theory>` — sets the reference theory used to measure a candidate's added `free_parameters` (when the candidate extends the baseline) and `dropped_assumptions`.
- `limit price <= N, free_parameters <= M` — caps candidate complexity (`price = free_parameters + numeric_literals + dropped_assumptions`) and added free parameters. `plumb fmt` normalizes each limit onto its own `limit ...` clause.
- `alpha <p>` sets a decimal upper-tail probability strictly between zero and one. A block with `accept chi2 <= alpha` uses the χ² critical value for its selected Gaussian rows. Each row contributes one degree of freedom at a candidate point. This calibrates the block's acceptance region. The audit still searches the declared parameter box for a common point. Write a numeric cut to set a fixed budget.
- `accept q_dmap <= <number>` adds a cut on the difference between the overall minimum χ² and the sum of the minima of the scope's blocks. Declare at least two observation check blocks in that scope. The cut requires certified bounds for a complete, independent partition and is unresolved if the bounds straddle the threshold or the partition cannot be certified.
- `share witness with <scope>` also audits the linked scope against the same theory. Use a qualified path for an imported scope. A comma-separated list links several scopes. Links can be followed transitively and must be acyclic. Every linked scope keeps its own checks and conditioning policies. The audit also checks their budgets at one common parameter assignment.
- `allow <assumptions>` authorizes the listed library premises when a candidate theory or one of its `predict` mappings asserts them under audit. Conditioned audit blocks automatically admit a `mathematical` or `numerical` library premise discharged by a passing library claim.

In a linked audit, the primary scope's `baseline` and `allow` declarations determine the reported complexity and `price`, and each scope applies its own `limit`s using its own baseline, authorized assumptions, and observation checks.
Plumb checks for accommodation and unused parameters against each linked scope's own baseline, so a parameter inherited from the primary baseline can still count as added against a companion baseline.

A candidate can declare its theory and referee immediately after the imports. Use the imported scope's full name.

```plumb
import std.atomic

audit proposal against std.atomic.alpha_variation
```

Define `theory proposal` in the same module. Both `plumb check` and `plumb validate` evaluate the candidate's claims and the frozen scope.

### Run a named experiment

Give each experiment its own name when testing several questions in one file.
Here the first audit searches a parameter range and the second tests a
specific value of the same parameter.

```plumb
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}

audit mechanism: light_time against std.gravity.cassini {
  free offset
}

audit null: light_time against std.gravity.cassini {
  fix offset = 0
}
```

Save this as `test.plumb`. Run `plumb experiments test.plumb` to see the
questions, then `plumb audit test.plumb --case null`. Use the same
`--case` with `plumb goals` or `plumb axioms`. A file with one experiment
also works with `plumb check`. This checks the file's own claims, comparisons
and fits alongside the experiment. In a locked library, `plumb validate` runs
every named experiment and verifies those independent expectations.
`plumb audit --case` reports the selected scope alone. A passing scope
cannot establish a separate claim in the candidate file.

- `fix` restricts the trial within the theory's declared bounds. A conflict at
  that point alone cannot exclude the entire mechanism.
- `free` lists the coordinates that can vary. If you list any, list them all.
  Leave out a fixed coordinate or a parameter whose bounds coincide. Omitting
  the list leaves every varying coordinate available to the search.
- `witness from "seed.json" sha256 "<digest>"` proposes a search point.
  Use the file's 64 lowercase SHA-256 digits and a relative path under
  the module's directory. The file maps parameter names to quoted values
  with units where needed. A repeated fixed coordinate must agree exactly
  after unit conversion. For example, a witness may repeat `1 km` as
  `1000 m`.
  A witness alone never restricts the search domain.
- `published fit <name>` identifies the source fit for a study's overlap
  analysis. It grants no assumptions or evidence.

The receipt identifies the experiment, theory, fixed and unfixed coordinates,
and any witness digest and published fit. Changing the case selects a
separate attempt even if the resulting scores happen to agree.

### Fit and emit quantities

A linear fit declares its observation vector and a design matrix whose first axis names parameters and whose second axis names observations. Inside the fit, index a parameter by its axis item ID.

```plumb
fit ladder: magnitudes ~ linear(design) as q
  emit (anchor: sn.absolute_magnitude = q["M_B"])
  accept chi2 <= 12
  by validated_gls
```

Each emitted label has a declared role. An emission can include exact affine combinations of the parameter coordinates. To emit a role with a coordinate signature, project a named design parameter of the same role directly, as in `q["bin_a"]`. The fitted row retains its physical coordinates in the joint result, scalar exports and views. A named `view label(axis_a, axis_b)` groups emitted labels in the stated order.

A scalar observation that takes its value directly from an export of the same role retains the export's coordinates. Averaging values at different locations cannot establish a single location. Downstream fits must preserve the coordinates whether they take the export as an observation or pin it to a design parameter.
