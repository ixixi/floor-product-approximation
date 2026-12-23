module

public import Plucker

/-! Polynomial eigenvectors of the logarithmic derivatives, and the
constant field of their joint action on rational functions. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open MvPolynomial

variable {L : ℕ} {p q : Polys L} {j : Fin L}

def euler (j : Fin L) (p : Polys L) := X j * pderiv j p

theorem coeff_euler (j : Fin L) (p : Polys L) (a : Fin L →₀ ℕ) :
    (euler j p).coeff a = a j * p.coeff a := by
  induction p using MvPolynomial.induction_on' with
  | monomial m x =>
    rw [euler, X_mul_pderiv_monomial, smul_monomial, coeff_monomial, coeff_monomial]
    split
    · subst m
      simp
    · simp
  | add p q hp hq =>
    rw [show euler j (p+q) = euler j p + euler j q by simp [euler, mul_add]]
    simp [hp, hq, mul_add]

theorem euler_degree (j : Fin L) (p : Polys L) :
    (euler j p).totalDegree ≤ p.totalDegree := by
  refine totalDegree_le_of_support_subset ?_
  intro a ha
  rw [mem_support_iff, coeff_euler] at ha
  exact mem_support_iff.mpr (right_ne_zero_of_mul ha)

/-- A polynomial divisible into its Euler derivative is an eigenvector
with rational eigenvalue, read off from any monomial of its support. -/
theorem euler_eigenvalue {a : Fin L →₀ ℕ} (ha : a ∈ p.support)
    (hd : p ∣ euler j p) : euler j p = C (a j : ℚ) * p := by
  obtain ⟨r, hr⟩ := hd
  have hp := support_nonempty.mp ⟨a, ha⟩
  have hc : r.totalDegree = 0 := by
    by_cases h : r = 0
    · rw [h, totalDegree_zero]
    have he := euler_degree j p
    rw [hr, totalDegree_mul_of_isDomain hp h] at he
    omega
  rw [totalDegree_eq_zero_iff_eq_C.mp hc, mul_comm] at hr
  have h := congrArg (fun f : Polys L ↦ f.coeff a) hr
  rw [coeff_euler, coeff_C_mul] at h
  rw [mul_right_cancel₀ (mem_support_iff.mp ha) h, hr]

theorem eigen_monomial {a : Fin L →₀ ℕ} (ha : a ∈ p.support)
    (hd : ∀ j, p ∣ euler j p) : p = monomial a (p.coeff a) := by
  refine eq_monomial_of_support_subset_singleton ?_
  intro b hb
  ext j
  have h := congrArg (fun f : Polys L ↦ f.coeff b) (euler_eigenvalue ha (hd j))
  rw [coeff_euler, coeff_C_mul] at h
  exact_mod_cast mul_right_cancel₀ (mem_support_iff.mp hb) h

private theorem proportional {x : Functions L} (hx : logDeriv j x = 0) :
    euler j (numerator x) * denominator x = numerator x * euler j (denominator x) := by
  have h := derivative_relation j x (fraction_eq x)
  rw [hx, zero_mul, eq_comm, sub_eq_zero] at h
  apply inc_injective
  rw [map_mul, map_mul, fraction_eq]
  change pDiff j _ * _ = _ * pDiff j _
  rw [h]
  ring

def scalar (L : ℕ) : ℚ →+* Functions L := inc.comp C

theorem scalar_injective (L : ℕ) : Function.Injective (scalar L) :=
  inc_injective.comp (C_injective _ _)

theorem scalar_constant (j : Fin L) (a : ℚ) : logDeriv j (scalar L a) = 0 := by
  rw [scalar, RingHom.comp_apply, logDeriv_inc, pderiv_C, mul_zero, map_zero]

theorem constant_field {x : Functions L} (hx : ∀ j, logDeriv j x = 0) :
    ∃ a : ℚ, x = scalar L a := by
  by_cases hz : x = 0
  · exact ⟨0, by simp [hz]⟩
  have hc : IsRelPrime (numerator x) (denominator x) :=
    IsFractionRing.num_den_reduced (Polys L) x
  have hn (j) : numerator x ∣ euler j (numerator x) :=
    hc.dvd_of_dvd_mul_right ⟨_, proportional (hx j)⟩
  have hd (j) : denominator x ∣ euler j (denominator x) :=
    hc.symm.dvd_of_dvd_mul_left ⟨_, (proportional (hx j)).symm.trans (mul_comm _ _)⟩
  obtain ⟨a, ha⟩ := support_nonempty.mpr (numerator_ne hz)
  obtain ⟨b, hb⟩ := support_nonempty.mpr (denominator_ne x)
  have he : a = b := by
    ext j
    have h := proportional (hx j)
    rw [euler_eigenvalue ha (hn j), euler_eigenvalue hb (hd j),
      mul_assoc, mul_left_comm (numerator x)] at h
    exact_mod_cast C_injective _ _ (mul_right_cancel₀
      (mul_ne_zero (numerator_ne hz) (denominator_ne x)) h)
  subst b
  let d := (denominator x).coeff a
  let n := (numerator x).coeff a
  have he : C d * numerator x = C n * denominator x := by
    rw [eigen_monomial ha hn, eigen_monomial hb hd, C_mul_monomial, C_mul_monomial]
    change monomial a (d * n) = monomial a (n * d)
    rw [mul_comm]
  refine ⟨n / d, ?_⟩
  rw [map_div₀, eq_div_iff ((map_ne_zero_iff _ (scalar_injective L)).mpr (mem_support_iff.mp hb))]
  apply mul_right_cancel₀ (inc_ne (denominator_ne x))
  rw [mul_comm x, mul_assoc, ← fraction_eq]
  simpa only [scalar, RingHom.comp_apply, map_mul] using congrArg inc he


theorem inc_scalar_int (L : ℕ) (n : ℤ) :
    inc (C (n : ℚ)) = (n : Functions L) := by simp

/-- Clearing the common denominator by primitivity makes the joint
logarithmic derivative a polynomial. Hence every nonzero coordinate is
an eigenvector and the sum of the exponent and its offset is constant. -/
theorem shifted_exponents {ι : Type} (f : ι → Polys L) (j : Fin L) (b : ι → ℤ)
    (hprim : ∀ d, (∀ i, d ∣ f i) → IsUnit d) (s : Functions L)
    (hs : ∀ i, pDiff j (f i) + (b i : Functions L) * inc (f i) = s * inc (f i)) :
    ∃ t : ℚ, ∀ i, ∀ a ∈ (f i).support, (a j : ℚ) + b i = t := by
  have he (i) : inc (euler j (f i) + C (b i : ℚ) * f i) = s * inc (f i) := by
    rw [map_add, map_mul, inc_scalar_int]
    exact hs i
  have hd : IsUnit (denominator s) := by
    apply hprim
    intro i
    apply (IsFractionRing.num_den_reduced (Polys L) s).symm.dvd_of_dvd_mul_left
    refine ⟨euler j (f i) + C (b i : ℚ) * f i, inc_injective ?_⟩
    rw [map_mul, map_mul, he, fraction_eq]
    ring
  obtain ⟨g, hg⟩ := IsFractionRing.isInteger_of_isUnit_den (A := Polys L) hd
  change inc g = s at hg
  have hh (i) : euler j (f i) = (g - C (b i : ℚ)) * f i := by
    apply inc_injective
    have h := he i
    rw [map_add, map_mul, inc_scalar_int] at h
    rw [map_mul, map_sub, hg, inc_scalar_int, sub_mul]
    exact eq_sub_of_add_eq h
  refine ⟨g.coeff 0, fun i a ha ↦ ?_⟩
  have h := euler_eigenvalue ha (show f i ∣ euler j (f i) from ⟨_, (hh i).trans (mul_comm _ _)⟩)
  rw [hh] at h
  have hx := mul_right_cancel₀ (support_nonempty.mp ⟨a, ha⟩) h
  rw [sub_eq_iff_eq_add, ← map_add] at hx
  rw [hx, coeff_C]
  simp

end FloorProduct.Geometry
