module

public import StableArray
public import Mathlib.RingTheory.Derivation.MapCoeffs

/-! Local derivative bounds for the actual polynomial arc and the
quotient rule on its function field. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open MvPolynomial

variable {L : ℕ}

def coeffDeriv (j : Fin L) (p : Polynomial (Polys L)) : Polynomial (Polys L) :=
  PolynomialModule.equivPolynomialSelf ((pderiv j).mapCoeffs p)

theorem coeff_coeffDeriv (j : Fin L) (p : Polynomial (Polys L)) (m : ℕ) :
    (coeffDeriv j p).coeff m = pderiv j (p.coeff m) := rfl

theorem coeffDeriv_add (j : Fin L) (p q : Polynomial (Polys L)) :
    coeffDeriv j (p + q) = coeffDeriv j p + coeffDeriv j q := by
  simp only [coeffDeriv, map_add]

theorem coeffDeriv_mul (j : Fin L) (p q : Polynomial (Polys L)) :
    coeffDeriv j (p * q) = p * coeffDeriv j q + q * coeffDeriv j p := by
  simp only [coeffDeriv, Derivation.leibniz, map_add, map_smul, smul_eq_mul]

theorem coeffDeriv_C (j : Fin L) (p : Polys L) :
    coeffDeriv j (Polynomial.C p) = Polynomial.C (pderiv j p) := by
  ext m
  rw [coeff_coeffDeriv, Polynomial.coeff_C, Polynomial.coeff_C]
  split <;> simp

theorem coeffDeriv_X_pow (j : Fin L) (n : ℕ) :
    coeffDeriv j (Polynomial.X ^ n) = 0 := by
  ext m
  rw [coeff_coeffDeriv, Polynomial.coeff_X_pow]
  split <;> simp

/-- The chain rule for the substitution used to define weighted order. -/
theorem arc_derivative (j : Fin L) (p : Polys L) :
    coeffDeriv j (arc p) = arc (pderiv j p) * Polynomial.X ^ (3^j.val : ℕ) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [pderiv_C, map_zero, zero_mul, arc, eval₂Hom_C, RingHom.comp_apply,
      coeffDeriv_C, pderiv_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, coeffDeriv_add, hp, hq, add_mul]
  | mul_X p k hp =>
    have h : coeffDeriv j (arc (X k)) =
        arc (pderiv j (X k)) * Polynomial.X ^ (3^j.val : ℕ) := by
      rw [arc_X, coeffDeriv_add, coeffDeriv_mul, coeffDeriv_C, coeffDeriv_X_pow,
        show coeffDeriv j 1 = 0 from coeffDeriv_X_pow j 0]
      by_cases he : k = j
      · subst k
        simp
      · simp [pderiv_X_of_ne he]
    rw [map_mul, coeffDeriv_mul, hp, h, pderiv_mul, map_add, map_mul, map_mul]
    ring

theorem polynomial_derivative_bounds (j : Fin L) {p : Polys L} (hn : euler j p ≠ 0) :
    polyDegree (euler j p) ≤ polyDegree p ∧
    polyOrder p - (3 : ℝ)^j.val ≤ polyOrder (euler j p) := by
  have hne := right_ne_zero_of_mul hn
  have hd : (coeffDeriv j (arc p)).natDegree ≤ (arc p).natDegree := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_coeffDeriv, Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]
  have ho : (arc p).natTrailingDegree ≤ (coeffDeriv j (arc p)).natTrailingDegree := by
    have hh : coeffDeriv j (arc p) ≠ 0 := by
      rw [arc_derivative]
      exact mul_ne_zero (arc_ne hne) (pow_ne_zero _ Polynomial.X_ne_zero)
    refine Polynomial.le_natTrailingDegree hh fun n hn ↦ ?_
    rw [coeff_coeffDeriv, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hn, map_zero]
  rw [arc_derivative, Polynomial.natDegree_mul (arc_ne hne)
    (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natDegree_X_pow] at hd
  rw [arc_derivative, Polynomial.natTrailingDegree_mul (arc_ne hne)
    (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.natTrailingDegree_X_pow] at ho
  have h₁ := degree_variableY j
  have h₂ := order_variableY j
  rw [variableY, degree_inc (X_ne_zero _)] at h₁
  rw [variableY, order_inc (X_ne_zero _)] at h₂
  rw [euler, polyDegree_mul (X_ne_zero _) hne, h₁, polyOrder_mul (X_ne_zero _) hne,
    h₂, zero_add, add_comm, sub_le_iff_le_add]
  unfold polyDegree polyOrder
  constructor
  · exact_mod_cast hd
  · exact_mod_cast ho


theorem sum_bound {v : Functions L → ℝ} (hv : OrderLaws v)
    {x y : Functions L} {m : ℝ} (hx : x ≠ 0 → m ≤ v x) (hy : y ≠ 0 → m ≤ v y)
    (hn : x + y ≠ 0) : m ≤ v (x+y) := by
  by_cases h : x = 0
  · subst x
    rw [zero_add] at hn ⊢
    exact hy hn
  by_cases h' : y = 0
  · subst y
    rw [add_zero] at hn ⊢
    exact hx h
  exact (le_min (hx h) (hy h')).trans (hv.add x y h h' hn)

private theorem quotient_bound {v : Functions L → ℝ} (hv : OrderLaws v)
    (j : Fin L) {q : ℝ}
    (hp : ∀ p, p ≠ 0 → euler j p ≠ 0 → v (inc p) - q ≤ v (inc (euler j p)))
    (x : Functions L) (hn : logDeriv j x ≠ 0) : v x - q ≤ v (logDeriv j x) := by
  have hx : x ≠ 0 := by
    intro h
    exact hn (h.symm ▸ logDeriv_zero j)
  have hd := inc_ne (denominator_ne x)
  have he := derivative_relation j x (fraction_eq x)
  rw [sub_eq_add_neg] at he
  have h' := mul_ne_zero hn hd
  rw [← add_le_add_iff_right (v (inc (denominator x))), ← hv.mul _ _ hn hd, he]
  apply sum_bound hv
  · intro h
    have he' : euler j (numerator x) ≠ 0 := fun hz ↦ h (by
      change inc (euler j (numerator x)) = 0
      rw [hz, map_zero])
    have hh := hp _ (numerator_ne hx) he'
    rw [fraction_eq, hv.mul _ _ hx hd] at hh
    change _ ≤ v (inc (euler j (numerator x)))
    linarith
  · intro h
    have hz : x * pDiff j (denominator x) ≠ 0 := neg_ne_zero.mp h
    have hp' := right_ne_zero_of_mul hz
    have he' : euler j (denominator x) ≠ 0 := fun hz ↦ hp' (by
      change inc (euler j (denominator x)) = 0
      rw [hz, map_zero])
    rw [hv.neg _ hz, hv.mul _ _ hx hp']
    change _ ≤ _ + v (inc (euler j (denominator x)))
    linarith [hp _ (denominator_ne x) he']
  · rw [← he]
    exact h'

theorem order_logDeriv (j : Fin L) (x : Functions L) (hn : logDeriv j x ≠ 0) :
    order x - (3 : ℝ)^j.val ≤ order (logDeriv j x) := by
  refine quotient_bound order_laws j (fun p hp hn ↦ ?_) x hn
  rw [order_inc hp, order_inc hn]
  exact (polynomial_derivative_bounds j hn).2

theorem degree_logDeriv (j : Fin L) (x : Functions L) (hn : logDeriv j x ≠ 0) :
    degree (logDeriv j x) ≤ degree x := by
  have h := quotient_bound degree_laws j (q := 0)
    (fun p hp hn ↦ by
      rw [degree_inc hp, degree_inc hn, sub_zero, neg_le_neg_iff]
      exact (polynomial_derivative_bounds j hn).1) x hn
  simpa using h

end FloorProduct.Geometry
