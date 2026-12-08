-- The growth layer starts its growing mode on the matter-era rate f = 1 - 3 nu: a fixed point of
-- the growth equation at m = 1 - nu whose slope -(1 + 3 (1 - nu) / 2) is negative for nu <= 1.
-- Lean core's `grind` normalizes the ring identities once the generated field axioms are packaged
-- as a `Lean.Grind.CommRing`; the order facts are derived from the axioms directly.

namespace Growth

section Ring

variable {R : Type} {zero one : R} {add sub mul : R → R → R} {neg : R → R}

private def natCast' (zero one : R) (add : R → R → R) : Nat → R
  | 0 => zero
  | n + 1 => add (natCast' zero one add n) one

private def npow' (one : R) (mul : R → R → R) (a : R) : Nat → R
  | 0 => one
  | n + 1 => mul (npow' one mul a n) a

private def intCast' (zero one : R) (add : R → R → R) (neg : R → R) : Int → R
  | Int.ofNat n => natCast' zero one add n
  | Int.negSucc n => neg (natCast' zero one add (n + 1))

variable (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b, add a b = add b a)
  (zero_add : ∀ a, add zero a = a)
  (neg_add : ∀ a, add (neg a) a = zero)
  (mul_comm : ∀ a b, mul a b = mul b a)
  (mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c))

include add_comm zero_add in
private theorem add_zero (a : R) : add a zero = a :=
  (add_comm a zero).trans (zero_add a)

include add_assoc zero_add neg_add in
private theorem add_cancel {a b c : R} (h : add a b = add a c) : b = c := by
  have h' := congrArg (add (neg a)) h
  rwa [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at h'

include add_assoc add_comm zero_add neg_add in
private theorem neg_unique {x y : R} (h : add x y = zero) : x = neg y := by
  apply add_cancel add_assoc zero_add neg_add (a := y)
  rw [add_comm y x, h, add_comm, neg_add]

include add_assoc add_comm zero_add neg_add mul_add in
private theorem mul_zero (a : R) : mul a zero = zero := by
  have h := mul_add a zero zero
  rw [zero_add] at h
  exact (add_cancel add_assoc zero_add neg_add ((add_zero add_comm zero_add _).trans h)).symm

include add_assoc add_comm zero_add neg_add in
private theorem neg_zero : neg zero = (zero : R) :=
  (neg_unique add_assoc add_comm zero_add neg_add (zero_add zero)).symm

include add_assoc add_comm zero_add neg_add in
private theorem neg_neg (a : R) : neg (neg a) = a :=
  (neg_unique add_assoc add_comm zero_add neg_add ((add_comm _ _).trans (neg_add a))).symm

include add_assoc add_comm zero_add neg_add mul_comm mul_add in
private theorem neg_mul (a b : R) : mul (neg a) b = neg (mul a b) := by
  apply neg_unique add_assoc add_comm zero_add neg_add
  rw [mul_comm (neg a), mul_comm a, ← mul_add, neg_add,
    mul_zero add_assoc add_comm zero_add neg_add mul_add]

include add_assoc add_comm zero_add neg_add in
private theorem intCast_neg (i : Int) :
    intCast' zero one add neg (-i) = neg (intCast' zero one add neg i) := by
  match i with
  | Int.ofNat 0 => exact (neg_zero add_assoc add_comm zero_add neg_add).symm
  | Int.ofNat (n + 1) => rfl
  | Int.negSucc n => exact (neg_neg add_assoc add_comm zero_add neg_add _).symm

private abbrev commRing (sub_eq : ∀ a b, sub a b = add a (neg b))
    (mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (one_mul : ∀ a, mul one a = a) : Lean.Grind.CommRing R where
  add := add
  mul := mul
  neg := neg
  sub := sub
  natCast := ⟨natCast' zero one add⟩
  ofNat n := ⟨natCast' zero one add n⟩
  nsmul := ⟨fun n a => mul (natCast' zero one add n) a⟩
  npow := ⟨fun a n => npow' one mul a n⟩
  intCast := ⟨intCast' zero one add neg⟩
  zsmul := ⟨fun i a => mul (intCast' zero one add neg i) a⟩
  add_zero := add_zero add_comm zero_add
  add_comm := add_comm
  add_assoc := add_assoc
  mul_assoc := mul_assoc
  mul_one a := by
    change mul a (add zero one) = a
    rw [zero_add, mul_comm, one_mul]
  one_mul a := by
    change mul (add zero one) a = a
    rw [zero_add, one_mul]
  left_distrib := mul_add
  right_distrib a b c := by
    change mul (add a b) c = add (mul a c) (mul b c)
    rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]
  zero_mul a := (mul_comm zero a).trans (mul_zero add_assoc add_comm zero_add neg_add mul_add a)
  mul_zero := mul_zero add_assoc add_comm zero_add neg_add mul_add
  pow_zero _ := by
    change one = add zero one
    rw [zero_add]
  pow_succ _ _ := rfl
  ofNat_succ n := by
    change add (natCast' zero one add n) one = add (natCast' zero one add n) (add zero one)
    rw [zero_add]
  neg_add_cancel := neg_add
  sub_eq_add_neg := sub_eq
  neg_zsmul i a := by
    change mul (intCast' zero one add neg (-i)) a = neg (mul (intCast' zero one add neg i) a)
    rw [intCast_neg add_assoc add_comm zero_add neg_add,
      neg_mul add_assoc add_comm zero_add neg_add mul_comm mul_add]
  intCast_neg := intCast_neg add_assoc add_comm zero_add neg_add
  mul_comm := mul_comm

end Ring

section Order

variable {R : Type} {zero one : R} {add : R → R → R} {neg : R → R} {le lt : R → R → Prop}
  (add_assoc : ∀ a b c, add (add a b) c = add a (add b c))
  (add_comm : ∀ a b, add a b = add b a)
  (zero_add : ∀ a, add zero a = a)
  (neg_add : ∀ a, add (neg a) a = zero)
  (le_trans : ∀ a b c, le a b → le b c → le a c)
  (lt_iff : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a)
  (add_le : ∀ a b c, le a b → le (add c a) (add c b))

include add_assoc zero_add neg_add lt_iff add_le in
private theorem add_lt_left {a b : R} (c : R) (h : lt a b) : lt (add c a) (add c b) := by
  obtain ⟨hle, hnle⟩ := (lt_iff _ _).mp h
  refine (lt_iff _ _).mpr ⟨add_le _ _ _ hle, fun rev => hnle ?_⟩
  have undo := add_le _ _ (neg c) rev
  rwa [← add_assoc, ← add_assoc, neg_add, zero_add, zero_add] at undo

include le_trans lt_iff in
private theorem lt_of_lt_of_le {a b c : R} (hab : lt a b) (hbc : le b c) : lt a c := by
  obtain ⟨hle, hnle⟩ := (lt_iff _ _).mp hab
  exact (lt_iff _ _).mpr ⟨le_trans _ _ _ hle hbc, fun h => hnle (le_trans _ _ _ hbc h)⟩

include add_assoc add_comm zero_add neg_add lt_iff add_le in
private theorem neg_of_pos {p : R} (h : lt zero p) : lt (neg p) zero := by
  have moved := add_lt_left add_assoc zero_add neg_add lt_iff add_le (neg p) h
  rwa [add_zero add_comm zero_add, neg_add] at moved

end Order


/-- `plumb lean goal cosmology/derivation_tower/perturbations.plumb --claim rvm_matter_era_growth`. -/
abbrev Target : Prop := ∀ (PlumbR : Type)
  (PlumbZero PlumbOne : PlumbR)
  (PlumbAdd PlumbSub PlumbMul : PlumbR → PlumbR → PlumbR)
  (PlumbNeg PlumbInv : PlumbR → PlumbR)
  (PlumbLe PlumbLt : PlumbR → PlumbR → Prop)
  (_PlumbAddAssoc : ∀ a b c, PlumbAdd (PlumbAdd a b) c = PlumbAdd a (PlumbAdd b c))
  (_PlumbAddComm : ∀ a b, PlumbAdd a b = PlumbAdd b a)
  (_PlumbZeroAdd : ∀ a, PlumbAdd PlumbZero a = a)
  (_PlumbAddLeftNeg : ∀ a, PlumbAdd (PlumbNeg a) a = PlumbZero)
  (_PlumbSubEq : ∀ a b, PlumbSub a b = PlumbAdd a (PlumbNeg b))
  (_PlumbMulAssoc : ∀ a b c, PlumbMul (PlumbMul a b) c = PlumbMul a (PlumbMul b c))
  (_PlumbMulComm : ∀ a b, PlumbMul a b = PlumbMul b a)
  (_PlumbOneMul : ∀ a, PlumbMul PlumbOne a = a)
  (_PlumbLeftDistrib : ∀ a b c, PlumbMul a (PlumbAdd b c) = PlumbAdd (PlumbMul a b) (PlumbMul a c))
  (_PlumbZeroNeOne : PlumbZero ≠ PlumbOne)
  (_PlumbMulInvCancel : ∀ a, a ≠ PlumbZero → PlumbMul a (PlumbInv a) = PlumbOne)
  (_PlumbLeRefl : ∀ a, PlumbLe a a)
  (_PlumbLeTrans : ∀ a b c, PlumbLe a b → PlumbLe b c → PlumbLe a c)
  (_PlumbLeAntisymm : ∀ a b, PlumbLe a b → PlumbLe b a → a = b)
  (_PlumbLeTotal : ∀ a b, PlumbLe a b ∨ PlumbLe b a)
  (_PlumbLtIff : ∀ a b, PlumbLt a b ↔ PlumbLe a b ∧ ¬ PlumbLe b a)
  (_PlumbAddLe : ∀ a b c, PlumbLe a b → PlumbLe (PlumbAdd c a) (PlumbAdd c b))
  (_PlumbMulPos : ∀ a b, PlumbLt PlumbZero a → PlumbLt PlumbZero b → PlumbLt PlumbZero (PlumbMul a b))
  (_PlumbZeroLtOne : PlumbLt PlumbZero PlumbOne),
  (∀ («nu» : PlumbR), (PlumbLe «nu» PlumbOne) → (((PlumbSub (PlumbSub (PlumbSub (PlumbMul (PlumbMul (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) (PlumbInv (PlumbAdd PlumbOne PlumbOne))) (PlumbAdd PlumbOne (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»))) (PlumbSub PlumbOne «nu»)) (PlumbMul (PlumbMul (PlumbAdd PlumbOne PlumbOne) (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne))) «nu»)) (PlumbMul (PlumbSub (PlumbAdd (PlumbAdd PlumbOne PlumbOne) (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»)) (PlumbMul (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) (PlumbInv (PlumbAdd PlumbOne PlumbOne))) (PlumbSub PlumbOne «nu»))) (PlumbSub PlumbOne (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»)))) (PlumbMul (PlumbSub PlumbOne (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»)) (PlumbSub PlumbOne (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»)))) = PlumbZero) ∧ (PlumbLt (PlumbSub (PlumbSub (PlumbSub (PlumbMul (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) (PlumbInv (PlumbAdd PlumbOne PlumbOne))) (PlumbSub PlumbOne «nu»)) (PlumbAdd PlumbOne PlumbOne)) (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»)) (PlumbMul (PlumbAdd PlumbOne PlumbOne) (PlumbSub PlumbOne (PlumbMul (PlumbAdd PlumbOne (PlumbAdd PlumbOne PlumbOne)) «nu»)))) PlumbZero)))

theorem matter_era_attractor : Target := by
  intro R zero one add sub mul neg inv le lt hAA hAC hZA hNA hSE hMA hMC hOM hLD _ hMI hLR hLT hLA
    hLTot hLI hAL hMP hZL nu hnu
  letI : Lean.Grind.CommRing R := commRing hAA hAC hZA hNA hMC hLD hSE hMA hOM
  have ho : one = (1 : R) := (hZA one).symm
  have irrefl : ∀ a : R, ¬ lt a a := fun a h => ((hLI a a).mp h).2 (hLR a)
  have lt_trans : ∀ {a b c : R}, lt a b → lt b c → lt a c :=
    fun hab hbc => lt_of_lt_of_le hLT hLI hab ((hLI _ _).mp hbc).1
  have shift : ∀ {a : R}, lt zero a → lt one (add one a) := fun h => by
    have moved := add_lt_left hAA hZA hNA hLI hAL one h
    rwa [add_zero hAC hZA] at moved
  have two_pos : lt zero (add one one) := lt_trans hZL (shift hZL)
  have three_pos : lt zero (add one (add one one)) := lt_trans hZL (shift two_pos)
  have half : mul (add one one) (inv (add one one)) = one :=
    hMI _ (fun h => irrefl zero (h ▸ two_pos))
  have half' : (one + one) * inv (one + one) = one := half
  have half_ne : inv (add one one) ≠ zero := fun h => by
    rw [h, mul_zero hAA hAC hZA hNA hLD] at half
    exact irrefl zero (half ▸ hZL)
  have half_pos : lt zero (inv (add one one)) := by
    rcases hLTot zero (inv (add one one)) with h | h
    · exact (hLI _ _).mpr ⟨h, fun h' => half_ne (hLA _ _ h' h)⟩
    · have below : lt (inv (add one one)) zero :=
        (hLI _ _).mpr ⟨h, fun h' => half_ne (hLA _ _ h h')⟩
      have flipped := add_lt_left hAA hZA hNA hLI hAL (neg (inv (add one one))) below
      rw [hNA, add_zero hAC hZA] at flipped
      have product := hMP _ _ two_pos flipped
      have negated : mul (add one one) (neg (inv (add one one))) = neg one := by
        change (one + one) * -inv (one + one) = -one
        grind
      rw [negated] at product
      exact absurd (lt_trans product (neg_of_pos hAA hAC hZA hNA hLI hAL hZL)) (irrefl zero)
  have weight_pos := hMP _ _ three_pos half_pos
  have gap : le zero (sub one nu) := by
    have moved := hAL _ _ (neg nu) hnu
    rwa [hNA, hAC (neg nu), ← hSE] at moved
  have scaled : le zero (mul (mul (add one (add one one)) (inv (add one one))) (sub one nu)) := by
    by_cases hs : le (sub one nu) zero
    · rw [hLA _ _ hs gap, mul_zero hAA hAC hZA hNA hLD]
      exact hLR _
    · exact ((hLI _ _).mp (hMP _ _ weight_pos ((hLI _ _).mpr ⟨gap, hs⟩))).1
  have slope_pos :
      lt zero (add one (mul (mul (add one (add one one)) (inv (add one one))) (sub one nu))) := by
    have moved := hAL _ _ one scaled
    rw [add_zero hAC hZA] at moved
    exact lt_of_lt_of_le hLT hLI hZL moved
  refine ⟨?_, ?_⟩
  · change (one + (one + one)) * inv (one + one) * (one + (one + (one + one)) * nu) * (one - nu)
        - (one + one) * (one + (one + one)) * nu
        - ((one + one) + (one + (one + one)) * nu - (one + (one + one)) * inv (one + one) * (one - nu))
          * (one - (one + (one + one)) * nu)
        - (one - (one + (one + one)) * nu) * (one - (one + (one + one)) * nu) = 0
    grind
  · change lt ((one + (one + one)) * inv (one + one) * (one - nu) - (one + one)
        - (one + (one + one)) * nu - (one + one) * (one - (one + (one + one)) * nu)) zero
    have key : (one + (one + one)) * inv (one + one) * (one - nu) - (one + one)
        - (one + (one + one)) * nu - (one + one) * (one - (one + (one + one)) * nu)
        = -(one + (one + (one + one)) * inv (one + one) * (one - nu)) := by grind
    rw [key]
    exact neg_of_pos hAA hAC hZA hNA hLI hAL slope_pos

end Growth
