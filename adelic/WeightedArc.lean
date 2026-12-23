module

public import LogConnection
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

/-! The weighted expansion at the all-ones point. The independent
indeterminates in the coefficients separate monomials of equal weight.
Consequently the least and greatest powers of the auxiliary variable
measure the weighted order and degree in the centered coordinates. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open MvPolynomial

variable {L : ℕ}

/-- Substitute Yⱼ = 1 + Xⱼ t^(3^j). -/
def arc : Polys L →+* Polynomial (Polys L) :=
  eval₂Hom (Polynomial.C.comp C) fun j ↦
    1 + Polynomial.C (X j) * Polynomial.X ^ (3^j.val : ℕ)

theorem arc_X (j : Fin L) : arc (X j) =
    1 + Polynomial.C (X j) * Polynomial.X ^ (3^j.val : ℕ) :=
  eval₂Hom_X' _ _ _

theorem arc_injective : Function.Injective (arc (L := L)) := by
  let f : Polys L →+* Polys L := eval₂Hom C (fun j ↦ X j - 1)
  let g := f.comp (Polynomial.evalRingHom 1)
  have he : g.comp arc = RingHom.id (Polys L) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [g, f, arc]
    · intro j
      rw [RingHom.comp_apply, arc_X]
      simp [g, f]
  exact Function.LeftInverse.injective
    (show Function.LeftInverse g arc from fun p ↦ DFunLike.congr_fun he p)

theorem arc_ne {p : Polys L} (hp : p ≠ 0) : arc p ≠ 0 :=
  (map_ne_zero_iff _ arc_injective).mpr hp

def polyDegree (p : Polys L) : ℝ := (arc p).natDegree

def polyOrder (p : Polys L) : ℝ := (arc p).natTrailingDegree

theorem polyDegree_nonneg (p : Polys L) : 0 ≤ polyDegree p := Nat.cast_nonneg _

theorem polyOrder_le_degree (p : Polys L) : polyOrder p ≤ polyDegree p :=
  Nat.cast_le.mpr (Polynomial.natTrailingDegree_le_natDegree _)

theorem polyDegree_mul {p q : Polys L} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyDegree (p*q) = polyDegree p + polyDegree q := by
  rw [polyDegree, map_mul, Polynomial.natDegree_mul (arc_ne hp) (arc_ne hq), Nat.cast_add]
  rfl

theorem polyOrder_mul {p q : Polys L} (hp : p ≠ 0) (hq : q ≠ 0) :
    polyOrder (p*q) = polyOrder p + polyOrder q := by
  rw [polyOrder, map_mul, Polynomial.natTrailingDegree_mul (arc_ne hp) (arc_ne hq), Nat.cast_add]
  rfl

theorem polyOrder_add {p q : Polys L} (hn : p + q ≠ 0) :
    min (polyOrder p) (polyOrder q) ≤ polyOrder (p+q) := by
  unfold polyOrder
  rw [← Nat.cast_min, Nat.cast_le]
  refine Polynomial.le_natTrailingDegree (arc_ne hn) fun m hm ↦ ?_
  rw [map_add, Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_min_iff.mp hm).1,
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (lt_min_iff.mp hm).2, zero_add]

def order (x : Functions L) := polyOrder (numerator x) - polyOrder (denominator x)
def degree (x : Functions L) := polyDegree (numerator x) - polyDegree (denominator x)

theorem numerator_ne {x : Functions L} (h : x ≠ 0) : numerator x ≠ 0 :=
  fun he ↦ h (IsFractionRing.eq_zero_of_num_eq_zero he)

private theorem frac_value {v : Polys L → ℝ}
    (hm : ∀ {p q}, p ≠ 0 → q ≠ 0 → v (p*q) = v p + v q)
    {x : Functions L} {p q : Polys L} (hx : x ≠ 0) (hq : q ≠ 0) (he : inc p = x * inc q) :
    v (numerator x) - v (denominator x) = v p - v q := by
  have hp : p ≠ 0 := by
    intro hh
    rw [hh, map_zero] at he
    exact mul_ne_zero hx (inc_ne hq) he.symm
  have hc : numerator x * q = p * denominator x := by
    apply inc_injective
    rw [map_mul, map_mul, fraction_eq, he]
    ring
  have h := congrArg v hc
  rw [hm (numerator_ne hx) hq, hm hp (denominator_ne x)] at h
  linarith

theorem order_eq {x : Functions L} {p q : Polys L}
    (hx : x ≠ 0) (hq : q ≠ 0) (he : inc p = x * inc q) :
    order x = polyOrder p - polyOrder q := frac_value polyOrder_mul hx hq he

theorem degree_eq {x : Functions L} {p q : Polys L}
    (hx : x ≠ 0) (hq : q ≠ 0) (he : inc p = x * inc q) :
    degree x = polyDegree p - polyDegree q := frac_value polyDegree_mul hx hq he

theorem order_inc {p : Polys L} (hp : p ≠ 0) :
    order (inc p) = polyOrder p := by
  rw [order_eq (p := p) (inc_ne hp) one_ne_zero (by simp)]
  simp [polyOrder]

theorem degree_inc {p : Polys L} (hp : p ≠ 0) :
    degree (inc p) = polyDegree p := by
  rw [degree_eq (p := p) (inc_ne hp) one_ne_zero (by simp)]
  simp [polyDegree]


private theorem frac_laws (v : Polys L → ℝ)
    (hm : ∀ {p q}, p ≠ 0 → q ≠ 0 → v (p*q) = v p + v q)
    (ha : ∀ {p q}, p+q ≠ 0 → min (v p) (v q) ≤ v (p+q)) :
    OrderLaws (fun x ↦ v (numerator x) - v (denominator x)) where
  mul x y hx hy := by
    have he : inc (numerator x * numerator y) =
        (x*y) * inc (denominator x * denominator y) := by
      rw [map_mul, fraction_eq, fraction_eq, map_mul]
      ring
    rw [frac_value hm (mul_ne_zero hx hy)
      (mul_ne_zero (denominator_ne x) (denominator_ne y)) he,
      hm (numerator_ne hx) (numerator_ne hy), hm (denominator_ne x) (denominator_ne y)]
    ring
  add x y hx hy hz := by
    have he : inc (numerator x * denominator y + denominator x * numerator y) =
        (x+y) * inc (denominator x * denominator y) := by
      rw [map_add, map_mul, map_mul, map_mul, fraction_eq, fraction_eq]
      ring
    have hd := mul_ne_zero (denominator_ne x) (denominator_ne y)
    have hp : numerator x * denominator y + denominator x * numerator y ≠ 0 := by
      intro h
      rw [h, map_zero] at he
      exact mul_ne_zero hz (inc_ne hd) he.symm
    rw [frac_value hm hz hd he, hm (denominator_ne x) (denominator_ne y)]
    have hh := ha hp
    rw [hm (numerator_ne hx) (denominator_ne y), hm (denominator_ne x) (numerator_ne hy)] at hh
    rcases min_le_iff.mp hh with h|h
    · exact min_le_iff.mpr (Or.inl (by linarith))
    · exact min_le_iff.mpr (Or.inr (by linarith))

theorem order_laws : OrderLaws (order (L := L)) :=
  frac_laws polyOrder polyOrder_mul polyOrder_add

theorem degree_laws : OrderLaws (fun x : Functions L ↦ -degree x) := by
  have hh := frac_laws (fun p : Polys L ↦ -polyDegree p)
    (fun hp hq ↦ by rw [polyDegree_mul hp hq, neg_add])
    (fun {p q} _ ↦ by
      rw [min_le_iff, neg_le_neg_iff, neg_le_neg_iff, ← le_max_iff, polyDegree, polyDegree, polyDegree, map_add,
        ← Nat.cast_max, Nat.cast_le]
      exact Polynomial.natDegree_add_le _ _)
  simpa [degree, sub_eq_add_neg, add_comm] using hh

theorem order_variableY (j : Fin L) : order (variableY j) = 0 := by
  rw [variableY, order_inc (X_ne_zero _), polyOrder, arc_X]
  have hh : (3 : ℕ)^j.val ≠ 0 := by positivity
  rw [Nat.cast_eq_zero, ← not_ne_iff, Polynomial.natTrailingDegree_ne_zero]
  simp [Ne.symm hh]

end FloorProduct.Geometry
