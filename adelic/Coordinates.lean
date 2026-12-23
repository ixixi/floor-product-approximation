module

public import PrimeOrder
public import Mathlib.Algebra.MvPolynomial.Division

/-! Stripping a product of coordinate powers from a polynomial gives
the precise weighted gap required by the exterior-product estimate. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open MvPolynomial Finset

variable {L : ℕ} {p : Polys L}

theorem monomial_divides {s : Fin L →₀ ℕ} :
    monomial s (1 : ℚ) ∣ p ↔ ∀ m ∈ p.support, s ≤ m := by
  constructor
  · rintro ⟨q, rfl⟩ m hm
    rw [mem_support_iff, coeff_monomial_mul'] at hm
    exact of_not_not fun h ↦ hm (ite_eq_right h)
  · intro h
    rw [p.as_sum]
    exact dvd_sum fun i hi ↦ monomial_dvd_monomial.mpr ⟨Or.inr (h i hi), one_dvd _⟩

theorem coordinate_divides (i : Fin L) (n : ℕ) :
    X i ^ n ∣ p ↔ ∀ m ∈ p.support, n ≤ m i := by
  rw [X_pow_eq_monomial, monomial_divides]
  simp only [Finsupp.single_le_iff]

theorem coordinate_bound {C : Functions L} (hC : C ≠ 0) (hc : inc p = C) :
    (∑ i : Fin L, primeOrder (X i) C * (3 : ℝ)^i.val) ≤ degree C - order C := by
  let s : Fin L →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ multiplicity (X i) p
  have hd : monomial s (1 : ℚ) ∣ p := by
    refine monomial_divides.mpr fun m hm i ↦ ?_
    exact (coordinate_divides i _).mp (pow_multiplicity_dvd (X i) p) m hm
  have hp : p ≠ 0 := fun he ↦ hC (by rw [← hc, he, map_zero])
  have he : (∑ i : Fin L, primeOrder (X i) C * (3 : ℝ)^i.val) =
      degree (inc (monomial s 1)) := by
    rw [monomial_degree s one_ne_zero, ← hc]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [primeOrder_inc X_prime hp]
    rfl
  rw [he]
  obtain ⟨q, hq⟩ := hd
  rw [hq, map_mul] at hc
  have hn := hc.symm ▸ hC
  have hq' : q ≠ 0 := (map_ne_zero_iff _ inc_injective).mp (right_ne_zero_of_mul hn)
  have hg := degree_laws.mul _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  have ho := order_laws.mul _ _ (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  rw [hc, order_inc hq', monomial_order s one_ne_zero] at ho
  rw [hc, degree_inc hq'] at hg
  linarith [polyOrder_le_degree q]

def earlierOrder (L : ℕ) (i : ℕ) : Functions L → ℝ :=
  if hi : i < L then primeOrder (X (⟨i,hi⟩ : Fin L)) else 0

theorem earlier_bound {C : Functions L} (hC : C ≠ 0) (hc : inc p = C) (j : Fin L) :
    (∑ i ∈ range j.val, (3 : ℝ)^i * earlierOrder L i C) ≤ degree C - order C := by
  have hp : p ≠ 0 := fun he ↦ hC (by rw [← hc, he, map_zero])
  refine le_trans ?_ (coordinate_bound hC hc)
  rw [← Fin.sum_univ_eq_sum_range]
  let a : Fin j.val → Fin L := Fin.castLE j.isLt.le
  have hi : Function.Injective a := fun _ _ h ↦ Fin.ext (congrArg (@Fin.val L) h)
  let f (i : Fin L) := primeOrder (X i) C * (3 : ℝ)^i.val
  have h : (∑ i : Fin j.val, (3 : ℝ)^i.val * earlierOrder L i.val C) =
      ∑ i ∈ univ.image a, f i := by
    rw [sum_image hi.injOn]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [earlierOrder, dite_eq_left (i.isLt.trans j.isLt), mul_comm]
    rfl
  rw [h]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ ?_
  unfold f
  rw [← hc]
  exact mul_nonneg (primeOrder_nonneg X_prime hp) (by positivity)

end FloorProduct.Geometry
