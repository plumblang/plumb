import Std

namespace Etherington

private class OrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  neg : R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  neg_add : ∀ a, add (neg a) a = zero
  sub_eq : ∀ a b, sub a b = add a (neg b)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le : ∀ a b c, le a b → le (add c a) (add c b)
  mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one

variable {R : Type} [F : OrderedField R]

local notation (priority := high) "𝟘" => OrderedField.zero
local notation (priority := high) "𝟙" => OrderedField.one
local infixl:65 (priority := high) " + " => OrderedField.add
local infixl:70 (priority := high) " * " => OrderedField.mul
local prefix:75 (priority := high) "-" => OrderedField.neg
local infix:50 (priority := high) " ≤ " => OrderedField.le
local infix:50 (priority := high) " < " => OrderedField.lt
local postfix:max "⁻¹" => OrderedField.inv

local instance : Std.Associative (OrderedField.mul (R := R)) := ⟨F.mul_assoc⟩
local instance : Std.Commutative (OrderedField.mul (R := R)) := ⟨F.mul_comm⟩

private def divide (a b : R) : R := a * b⁻¹

local infixl:70 (priority := high) " / " => divide

variable {z da : R}

private theorem add_zero (a : R) : a + 𝟘 = a :=
  (F.add_comm _ _).trans (F.zero_add _)

private theorem add_cancel_left {a b c : R} (h : a + b = a + c) : b = c := by
  have eq := congrArg (fun x => -a + x) h
  simpa only [← F.add_assoc, F.neg_add, F.zero_add] using eq

private theorem neg_eq {a b : R} (h : b + a = 𝟘) : b = -a := by
  apply add_cancel_left (a := a)
  change F.add a b = F.add a (F.neg a)
  rw [F.add_comm a b, F.add_comm a (-a), h, F.neg_add]

private theorem mul_zero (a : R) : a * 𝟘 = 𝟘 := by
  have h := F.mul_add a 𝟘 𝟘
  rw [F.zero_add] at h
  exact add_cancel_left (((add_zero (a * 𝟘)).trans h).symm)

private theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  apply neg_eq
  change F.add (F.mul a (F.neg b)) (F.mul a b) = F.zero
  rw [← F.mul_add, F.neg_add, mul_zero]

private theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  change F.mul a (F.mul b c) = F.mul b (F.mul a c)
  rw [← F.mul_assoc, F.mul_comm a b, F.mul_assoc]

private theorem mul_one (a : R) : a * 𝟙 = a :=
  (F.mul_comm _ _).trans (F.one_mul _)

private theorem inv_eq {a b : R} (ha : a ≠ 𝟘) (h : a * b = 𝟙) : a⁻¹ = b := by
  calc
    a⁻¹ = a⁻¹ * 𝟙 := (mul_one _).symm
    _ = a⁻¹ * (a * b) := congrArg (fun x => a⁻¹ * x) h.symm
    _ = b := by
      change F.mul a⁻¹ (F.mul a b) = b
      rw [← F.mul_assoc, F.mul_comm a⁻¹ a, F.mul_inv a ha, F.one_mul]

private theorem inv_ne_zero {a : R} (ha : a ≠ 𝟘) : a⁻¹ ≠ 𝟘 := by
  intro h
  have inv := F.mul_inv a ha
  rw [h, mul_zero] at inv
  exact F.zero_ne_one inv

private theorem inv_inv {a : R} (ha : a ≠ 𝟘) : (a⁻¹)⁻¹ = a :=
  inv_eq (inv_ne_zero ha) ((F.mul_comm _ _).trans (F.mul_inv a ha))

private theorem mul_ne_zero {a b : R} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a * b ≠ 𝟘 := by
  intro h
  apply F.zero_ne_one
  calc
    𝟘 = (a * b) * (a⁻¹ * b⁻¹) := by
      change F.zero = F.mul (a * b) _
      rw [h, F.mul_comm, mul_zero]
    _ = (a * a⁻¹) * (b * b⁻¹) := by
      ac_rfl
    _ = 𝟙 := by
      change F.mul (F.mul a a⁻¹) (F.mul b b⁻¹) = _
      rw [F.mul_inv a ha, F.mul_inv b hb, F.one_mul]

private theorem inv_mul {a b : R} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) :
    (a * b)⁻¹ = a⁻¹ * b⁻¹ := by
  apply inv_eq (mul_ne_zero ha hb)
  calc
    (a * b) * (a⁻¹ * b⁻¹) = (a * a⁻¹) * (b * b⁻¹) := by
      ac_rfl
    _ = 𝟙 := by
      change F.mul (F.mul a a⁻¹) (F.mul b b⁻¹) = _
      rw [F.mul_inv a ha, F.mul_inv b hb, F.one_mul]

private theorem div_mul_div (a b c d : R) (hb : b ≠ 𝟘) (hd : d ≠ 𝟘) :
    a / b * (c / d) = (a * c) / (b * d) := by
  change (a * b⁻¹) * (c * d⁻¹) = (a * c) * (b * d)⁻¹
  rw [inv_mul hb hd]
  ac_rfl

private theorem div_div (a b c : R) (hb : b ≠ 𝟘) (hc : c ≠ 𝟘) :
    a / b / c = a / (b * c) := by
  change F.mul (F.mul a b⁻¹) c⁻¹ = F.mul a (b * c)⁻¹
  rw [inv_mul hb hc, F.mul_assoc]

private theorem div_div_div (a b c d : R) (hb : b ≠ 𝟘) (hc : c ≠ 𝟘) (hd : d ≠ 𝟘) :
    (a / b) / (c / d) = a * d / (b * c) := by
  change (a * b⁻¹) * (c * d⁻¹)⁻¹ = (a * d) * (b * c)⁻¹
  rw [inv_mul hc (inv_ne_zero hd), inv_inv hd, inv_mul hb hc]
  ac_rfl

private theorem nonzero {a : R} (ha : 𝟘 < a) : a ≠ 𝟘 := by
  intro h
  exact ((F.lt_iff _ _).mp ha).2 (h ▸ F.le_refl _)

private theorem lt_of_le_lt {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  obtain ⟨le, nle⟩ := (F.lt_iff _ _).mp hbc
  exact (F.lt_iff _ _).mpr ⟨F.le_trans _ _ _ hab le, fun h => nle (F.le_trans _ _ _ h hab)⟩

private theorem add_lt_left {a b : R} (c : R) (h : a < b) : c + a < c + b := by
  obtain ⟨le, nle⟩ := (F.lt_iff _ _).mp h
  apply (F.lt_iff _ _).mpr
  refine ⟨F.add_le _ _ _ le, fun rev => nle ?_⟩
  have undo := F.add_le _ _ (-c) rev
  simpa only [← F.add_assoc, F.neg_add, F.zero_add] using undo

private theorem mul_lt_left {a b c : R} (hc : 𝟘 < c) (h : a < b) : c * a < c * b := by
  have pos : 𝟘 < -a + b := by simpa only [F.neg_add] using add_lt_left (-a) h
  have moved := add_lt_left (c * a) (F.mul_pos _ _ hc pos)
  change F.lt ((c * a) + 𝟘) (F.add (c * a) (F.mul c (F.add (-a) b))) at moved
  rw [F.mul_add, mul_neg, add_zero, ← F.add_assoc, F.add_comm (c * a) (-(c * a)),
    F.neg_add, F.zero_add] at moved
  exact moved

private theorem inv_pos {a : R} (ha : 𝟘 < a) : 𝟘 < a⁻¹ := by
  apply (F.lt_iff _ _).mpr
  have hn : ¬ a⁻¹ ≤ 𝟘 := by
    intro h
    have neq := inv_ne_zero (nonzero ha)
    have neg := (F.lt_iff _ _).mpr ⟨h, fun rev => neq (F.le_antisymm _ _ h rev)⟩
    have bad := mul_lt_left ha neg
    change F.lt (F.mul a a⁻¹) (a * 𝟘) at bad
    rw [F.mul_inv a (nonzero ha), mul_zero] at bad
    exact ((F.lt_iff _ _).mp F.zero_lt_one).2 ((F.lt_iff _ _).mp bad).1
  exact ⟨(F.le_total _ _).resolve_right hn, hn⟩

private def sq (x : R) : R := x * x

private theorem sq_pos {a : R} (ha : 𝟘 < a) : 𝟘 < sq a :=
  F.mul_pos _ _ ha ha

private theorem sq_mul (a b : R) : sq (a * b) = sq a * sq b := by
  unfold sq
  ac_rfl

private theorem redshift_pos {z : R} (hz : 𝟘 ≤ z) : 𝟘 < 𝟙 + z := by
  have add := F.add_le _ _ 𝟙 hz
  rw [add_zero] at add
  obtain ⟨lo, hi⟩ := (F.lt_iff _ _).mp F.zero_lt_one
  exact (F.lt_iff _ _).mpr ⟨F.le_trans _ _ _ lo add, fun h => hi (F.le_trans _ _ _ add h)⟩

private def distance (z da : R) : R := sq (𝟙 + z) * da

private theorem distance_pos {z da : R} (hz : 𝟘 ≤ z) (hda : 𝟘 < da) : 𝟘 < distance z da :=
  F.mul_pos _ _ (sq_pos (redshift_pos hz)) hda

/-- Proper-time dilation and photon redshift each reduce the received power by a
factor of 1 + z. Metric reciprocity fixes the area per unit emitted solid angle. -/
private structure PhotonBundle (z da : R) where
  observerAreaDistance : R
  emittedRate : R
  receivedRate : R
  emittedEnergy : R
  receivedEnergy : R
  reciprocal : observerAreaDistance = (𝟙 + z) * da
  emittedRate_pos : 𝟘 < emittedRate
  emittedEnergy_pos : 𝟘 < emittedEnergy
  rate_dilation : receivedRate = emittedRate / (𝟙 + z)
  energy_redshift : receivedEnergy = emittedEnergy / (𝟙 + z)

private def PhotonBundle.luminosity (b : PhotonBundle z da) : R :=
  b.emittedRate * b.emittedEnergy

-- Normalized bolometric flux is 4π times the flux.
private def PhotonBundle.flux (b : PhotonBundle z da) : R :=
  b.receivedRate * b.receivedEnergy / sq b.observerAreaDistance

private theorem flux_eq (b : PhotonBundle z da) (hz : 𝟘 ≤ z) (hda : 𝟘 < da) :
    b.flux = b.luminosity / (sq (sq (𝟙 + z)) * sq da) := by
  have hz' := nonzero (redshift_pos hz)
  have hs := nonzero (sq_pos (redshift_pos hz))
  have ha := nonzero (sq_pos (F.mul_pos _ _ (redshift_pos hz) hda))
  unfold PhotonBundle.flux PhotonBundle.luminosity
  rw [b.rate_dilation, b.energy_redshift, b.reciprocal, div_mul_div _ _ _ _ hz' hz']
  change (b.emittedRate * b.emittedEnergy) / sq (𝟙 + z) / sq ((𝟙 + z) * da) = _
  rw [div_div _ _ _ hs ha, sq_mul]
  change (b.emittedRate * b.emittedEnergy) / F.mul (sq (𝟙 + z)) (F.mul (sq (𝟙 + z)) (sq da)) = _
  rw [← F.mul_assoc]
  rfl

private theorem luminosity_ne_zero (b : PhotonBundle z da) : b.luminosity ≠ 𝟘 :=
  nonzero (F.mul_pos _ _ b.emittedRate_pos b.emittedEnergy_pos)

private theorem div_one (a : R) : a / 𝟙 = a := by
  have e : (𝟙 : R)⁻¹ = 𝟙 := inv_eq (Ne.symm F.zero_ne_one) (F.one_mul _)
  change a * (𝟙 : R)⁻¹ = a
  rw [e, mul_one]

private theorem cancel_luminosity {l a b : R} (hl : l ≠ 𝟘) (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) :
    (l / a) / (l / b) = b / a := by
  rw [div_div_div l a l b ha hl hb]
  change (l * b) * (a * l)⁻¹ = b * a⁻¹
  rw [inv_mul ha hl]
  calc
    (l * b) * (a⁻¹ * l⁻¹) = (l * l⁻¹) * (b * a⁻¹) := by
      ac_rfl
    _ = b * a⁻¹ := by
      change F.mul (F.mul l l⁻¹) _ = _
      rw [F.mul_inv _ hl, F.one_mul]

-- Tolman's bolometric factor compares fluxes at the same angular area distance.
private theorem flux_suppression (b : PhotonBundle z da) (hz : 𝟘 ≤ z) (hda : 𝟘 < da) :
    b.flux / (b.luminosity / sq da) = 𝟙 / sq (sq (𝟙 + z)) := by
  have f := nonzero (sq_pos (sq_pos (redshift_pos hz)))
  have a := nonzero (sq_pos hda)
  rw [flux_eq b hz hda, cancel_luminosity (luminosity_ne_zero b) (mul_ne_zero f a) a]
  change F.mul (sq da) (sq (sq (𝟙 + z)) * sq da)⁻¹ = F.mul 𝟙 (sq (sq (𝟙 + z)))⁻¹
  rw [inv_mul f a, mul_left_comm, F.mul_inv _ a, mul_one, F.one_mul]

private theorem distance_sq (z da : R) : sq (distance z da) = sq (sq (𝟙 + z)) * sq da :=
  sq_mul _ _

private theorem luminosity_over_flux (b : PhotonBundle z da) (hz : 𝟘 ≤ z) (hda : 𝟘 < da) :
    b.luminosity / b.flux = sq (distance z da) := by
  rw [flux_eq b hz hda, ← distance_sq]
  have hm := luminosity_ne_zero b
  have hd := nonzero (sq_pos (distance_pos hz hda))
  calc
    b.luminosity / (b.luminosity / sq (distance z da)) =
        (b.luminosity / 𝟙) / (b.luminosity / sq (distance z da)) := by rw [div_one]
    _ = sq (distance z da) / 𝟙 := cancel_luminosity hm (Ne.symm F.zero_ne_one) hd
    _ = _ := div_one _

private theorem sq_strict {a b : R} (ha : 𝟘 < a) (hb : 𝟘 < b) (h : a < b) :
    sq a < sq b := by
  have h₁ := mul_lt_left ha h
  have h₂ := mul_lt_left hb h
  change F.lt (F.mul b a) (F.mul b b) at h₂
  rw [F.mul_comm b a] at h₂
  exact lt_of_le_lt ((F.lt_iff _ _).mp h₁).1 h₂

private theorem eq_of_pos_sq_eq {a b : R} (ha : 𝟘 < a) (hb : 𝟘 < b)
    (h : sq a = sq b) : a = b := by
  have forward : a ≤ b := by
    rcases F.le_total a b with ab | ba
    · exact ab
    · apply Classical.byContradiction
      intro ab
      have bad := sq_strict hb ha ((F.lt_iff _ _).mpr ⟨ba, ab⟩)
      exact ((F.lt_iff _ _).mp bad).2 (h ▸ F.le_refl _)
  have backward : b ≤ a := by
    apply Classical.byContradiction
    intro ba
    have bad := sq_strict ha hb ((F.lt_iff _ _).mpr ⟨forward, ba⟩)
    exact ((F.lt_iff _ _).mp bad).2 (h ▸ F.le_refl _)
  exact F.le_antisymm _ _ forward backward

-- Luminosity distance is the positive root of the luminosity-to-flux ratio.
private theorem distance_duality (b : PhotonBundle z da) (hz : 𝟘 ≤ z) (hda : 𝟘 < da)
    {dl : R} (hdl : 𝟘 < dl) (flux : sq dl = b.luminosity / b.flux) : dl = distance z da :=
  eq_of_pos_sq_eq hdl (distance_pos hz hda) (flux.trans (luminosity_over_flux b hz hda))

private theorem eta_eq_one (b : PhotonBundle z da) (hz : 𝟘 ≤ z) (hda : 𝟘 < da)
    {dl : R} (hdl : 𝟘 < dl) (flux : sq dl = b.luminosity / b.flux) :
    dl / distance z da = 𝟙 := by
  rw [distance_duality b hz hda hdl flux]
  exact F.mul_inv _ (nonzero (distance_pos hz hda))

-- A surviving flux fraction s² scales the inferred distance by the inverse of s.
private theorem photon_loss (b : PhotonBundle z da) (hz : 𝟘 ≤ z) (hda : 𝟘 < da)
    {s : R} (hs : 𝟘 < s) (hs₁ : s < 𝟙) :
    𝟘 < distance z da / s ∧
      b.luminosity / sq (distance z da / s) = sq s * b.flux ∧
      𝟙 < (distance z da / s) / distance z da := by
  have hd := distance_pos hz hda
  have hs' := nonzero hs
  refine ⟨F.mul_pos _ _ hd (inv_pos hs), ?_, ?_⟩
  · have square : sq (distance z da / s) = sq (distance z da) / sq s :=
      div_mul_div _ _ _ _ hs' hs'
    rw [square, flux_eq b hz hda, ← distance_sq]
    calc
      b.luminosity / (sq (distance z da) / sq s) =
          (b.luminosity / 𝟙) / (sq (distance z da) / sq s) := by rw [div_one]
      _ = b.luminosity * sq s / (𝟙 * sq (distance z da)) :=
        div_div_div _ _ _ _ (Ne.symm F.zero_ne_one) (nonzero (sq_pos hd)) (nonzero (sq_pos hs))
      _ = sq s * (b.luminosity / sq (distance z da)) := by
        change F.mul (F.mul b.luminosity (sq s)) (F.mul 𝟙 (sq (distance z da)))⁻¹ = _
        rw [F.one_mul, F.mul_comm b.luminosity, F.mul_assoc]
        rfl
  · have eq : (distance z da / s) / distance z da = s⁻¹ := by
      change F.mul (F.mul (distance z da) s⁻¹) (distance z da)⁻¹ = s⁻¹
      rw [F.mul_comm (distance z da), F.mul_assoc, F.mul_inv _ (nonzero hd), mul_one]
    rw [eq]
    have less := mul_lt_left (inv_pos hs) hs₁
    change F.lt (F.mul s⁻¹ s) (s⁻¹ * 𝟙) at less
    rw [F.mul_comm s⁻¹ s, F.mul_inv _ hs', mul_one] at less
    exact less

private def unitEmission (z da : R) : PhotonBundle z da where
  observerAreaDistance := (𝟙 + z) * da
  emittedRate := 𝟙
  receivedRate := 𝟙 / (𝟙 + z)
  emittedEnergy := 𝟙
  receivedEnergy := 𝟙 / (𝟙 + z)
  reciprocal := rfl
  emittedRate_pos := F.zero_lt_one
  emittedEnergy_pos := F.zero_lt_one
  rate_dilation := rfl
  energy_redshift := rfl

-- The caller supplies each law explicitly. Pack them once for the derivations.
private abbrev OverOrderedField (p : (R : Type) → [OrderedField R] → Prop) : Prop :=
  ∀ (R : Type)
  (zero one : R)
  (add sub mul : R → R → R)
  (neg inv : R → R)
  (le lt : R → R → Prop)
  (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b, add a b = add b a)
  (zero_add : ∀ a, add zero a = a)
  (neg_add : ∀ a, add (neg a) a = zero)
  (sub_eq : ∀ a b, sub a b = add a (neg b))
  (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
  (mul_comm : ∀ a b, mul a b = mul b a)
  (one_mul : ∀ a, mul one a = a)
  (mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))
  (zero_ne_one : zero ≠ one)
  (mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one)
  (le_refl : ∀ a, le a a)
  (le_trans : ∀ a b c, le a b → le b c → le a c)
  (le_antisymm : ∀ a b, le a b → le b a → a = b)
  (le_total : ∀ a b, le a b ∨ le b a)
  (lt_iff : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a)
  (add_le : ∀ a b c, le a b → le (add c a) (add c b))
  (mul_pos : ∀ a b, lt zero a → lt zero b → lt zero (mul a b))
  (zero_lt_one : lt zero one),
    @p R ⟨zero, one, add, sub, mul, neg, inv, le, lt, add_assoc, add_comm, zero_add,
      neg_add, sub_eq, mul_assoc, mul_comm, one_mul, mul_add, zero_ne_one, mul_inv,
      le_refl, le_trans, le_antisymm, le_total, lt_iff, add_le, mul_pos, zero_lt_one⟩

private abbrev twice (x : R) : R := (𝟙 + 𝟙) * x

private abbrev twicePlusOne (x : R) : R := 𝟙 + twice x

private abbrev ten : R := twice (twicePlusOne (𝟙 + 𝟙))

private abbrev tenThousand : R :=
  twice (twice (twice (twice (twicePlusOne (twice (twice (twice (twicePlusOne (twicePlusOne (twicePlusOne (twice (𝟙 + 𝟙))))))))))))

private abbrev InDomain (p : R → R → Prop) : Prop :=
  ∀ z, 𝟘 ≤ z → z ≤ ten → ∀ da, 𝟘 < da → da ≤ tenThousand → p z da

private theorem overOrderedField {p : (R : Type) → [OrderedField R] → Prop}
    (prove : (R : Type) → [field : OrderedField R] → @p R field) : OverOrderedField p :=
  fun R zero one add sub mul neg inv le lt ha hc hz hn hsub hm hmc ho hd hne hi
    hr ht hant htot hiff hle hpos h01 =>
      @prove R ⟨zero, one, add, sub, mul, neg, inv, le, lt, ha, hc, hz, hn,
        hsub, hm, hmc, ho, hd, hne, hi, hr, ht, hant, htot, hiff, hle, hpos, h01⟩

theorem reciprocity_eta_eq_one : OverOrderedField (fun (R : Type) [_field : OrderedField R] =>
    InDomain (R := R) fun z da => distance z da ≠ 𝟘 ∧ distance z da / distance z da = 𝟙) :=
  overOrderedField fun _ _ z hz _ da hda _ =>
    ⟨nonzero (distance_pos hz hda),
      eta_eq_one (unitEmission z da) hz hda (distance_pos hz hda)
        (luminosity_over_flux (unitEmission z da) hz hda).symm⟩

theorem photon_loss_eta_gt_one : OverOrderedField (fun (R : Type) [_field : OrderedField R] =>
    InDomain (R := R) fun z da => ∀ s, 𝟘 < s → s < 𝟙 →
      distance z da ≠ 𝟘 ∧ s ≠ 𝟘 ∧ 𝟙 < (distance z da / s) / distance z da) :=
  overOrderedField fun _ _ z hz _ da hda _ _s hs hs₁ =>
    ⟨nonzero (distance_pos hz hda), nonzero hs,
      (photon_loss (unitEmission z da) hz hda hs hs₁).2.2⟩

end Etherington
