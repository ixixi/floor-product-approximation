module

public import ConstantMatrix

/-! Monomials in the primitive array of an invariant subspace have
order zero at one. Their weighted degree dominates the contribution
from any chosen variable. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Finset MvPolynomial

variable {L : ℕ}

theorem value_zpow {v : Functions L → ℝ} (hv : OrderLaws v)
    {x : Functions L} (hx : x ≠ 0) (m : ℤ) : v (x ^ m) = m * v x := by
  have hp (n : ℕ) : v (x ^ n) = n * v x := by
    induction n with
    | zero => simp [hv.one]
    | succ n ih =>
      rw [pow_succ, hv.mul _ _ (pow_ne_zero n hx) hx, ih, Nat.cast_succ]
      ring
  cases m with
  | ofNat n => simpa using hp n
  | negSucc n =>
    have h := hv.mul _ _ (pow_ne_zero (n+1) hx) (inv_ne_zero (pow_ne_zero (n+1) hx))
    rw [mul_inv_cancel₀ (pow_ne_zero (n+1) hx), hv.one, hp] at h
    rw [zpow_negSucc, Int.cast_negSucc]
    push_cast at h ⊢
    linarith

theorem order_laurent (b : Fin L → ℤ) : order (laurent b) = 0 := by
  rw [laurent, order_laws.prod _ _ (laurent_ne b)]
  exact sum_eq_zero fun i _ ↦ by rw [value_zpow order_laws (variableY_ne i), order_variableY, mul_zero]

theorem degree_variableY (j : Fin L) : degree (variableY j) = (3 : ℝ)^j.val := by
  have h : (1 : Polynomial (Polys L)).natDegree <
      (Polynomial.C (X j) * Polynomial.X ^ (3^j.val : ℕ) : Polynomial (Polys L)).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow _ _ (X_ne_zero _)]
    positivity
  rw [variableY, degree_inc (X_ne_zero _), polyDegree, arc_X,
    Polynomial.natDegree_add_eq_right_of_natDegree_lt h,
    Polynomial.natDegree_C_mul_X_pow _ _ (X_ne_zero _), Nat.cast_pow, Nat.cast_ofNat]

theorem scalar_ne {t : ℚ} (ht : t ≠ 0) (L : ℕ) : scalar L t ≠ 0 :=
  (map_ne_zero_iff _ (scalar_injective L)).mpr ht

theorem scalar_order {t : ℚ} (ht : t ≠ 0) (L : ℕ) : order (scalar L t) = 0 := by
  rw [scalar, RingHom.comp_apply, order_inc ((map_ne_zero_iff _ (C_injective _ _)).mpr ht)]
  simp [polyOrder, arc]

theorem scalar_degree {t : ℚ} (ht : t ≠ 0) (L : ℕ) : degree (scalar L t) = 0 := by
  rw [scalar, RingHom.comp_apply, degree_inc ((map_ne_zero_iff _ (C_injective _ _)).mpr ht)]
  simp [polyDegree, arc]

theorem monomial_value {v : Functions L → ℝ} (hv : OrderLaws v) (m : Fin L →₀ ℕ)
    {t : ℚ} (ht : t ≠ 0) (hc : v (scalar L t) = 0) :
    v (inc (monomial m t)) = ∑ j, (m j : ℝ) * v (variableY j) := by
  have he : (monomial m t : Polys L) = C t * ∏ j, X j ^ m j := by
    have hs : (∏ j ∈ m.support, (X j : Polys L)^m j) = ∏ j, X j ^ m j :=
      prod_subset (subset_univ _) fun j _ hj ↦ by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
    rw [← hs, prod_X_pow_eq_monomial, C_mul_monomial, mul_one]
  have hh : (∏ j, variableY j ^ m j) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (variableY_ne j)
  rw [he, map_mul, map_prod]
  simp only [map_pow]
  change v (scalar L t * ∏ j, variableY j ^ m j) = _
  rw [hv.mul _ _ (scalar_ne ht L) hh, hc, zero_add, hv.prod _ _ hh]
  exact sum_congr rfl fun j _ ↦ by simpa using value_zpow hv (variableY_ne j) (m j)

theorem monomial_order (m : Fin L →₀ ℕ) {t : ℚ} (ht : t ≠ 0) :
    order (inc (monomial m t)) = 0 := by
  rw [monomial_value order_laws m ht (scalar_order ht L)]
  simp [order_variableY]

theorem monomial_degree (m : Fin L →₀ ℕ) {t : ℚ} (ht : t ≠ 0) :
    degree (inc (monomial m t)) = ∑ j, m j * (3 : ℝ)^j.val := by
  have h := monomial_value degree_laws m ht (by rw [scalar_degree ht, neg_zero])
  simpa [degree_variableY] using h

end FloorProduct.Geometry
