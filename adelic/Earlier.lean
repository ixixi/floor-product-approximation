module

public import Coordinates
public import Tensor
import all DifferentialOrder

/-! At a unit pivot the earlier stable connections force order at least
two for every nonzero off-pivot entry of a normalized row. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open MvPolynomial Module MinorSystem

variable {L h : ℕ}

theorem order_shift {v : Functions L → ℝ} (hv : OrderLaws v)
    (hz : ∀ z : ℤ, (z : Functions L) ≠ 0 → 0 ≤ v z) {j : Fin L}
    {x : Functions L} {z : ℤ} {m : ℝ}
    (hx : x ≠ 0 → m ≤ v x) (hd : logDeriv j x ≠ 0 → m ≤ v (logDeriv j x))
    (hn : logDeriv j x + (z : Functions L) * x ≠ 0) :
    m ≤ v (logDeriv j x + (z : Functions L) * x) := by
  refine sum_bound hv hd (fun h ↦ ?_) hn
  rw [hv.mul _ _ (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact (hx (right_ne_zero_of_mul h)).trans
    (le_add_of_nonneg_left (hz z (left_ne_zero_of_mul h)))

theorem coordinate_logDeriv (i j : Fin L) (x : Functions L) (hn : logDeriv j x ≠ 0) :
    primeOrder (X i) x ≤ primeOrder (X i) (logDeriv j x) := by
  have hd : Prime (X i : Polys L) := X_prime
  rw [← sub_zero (primeOrder (X i) x)]
  refine quotient_bound (primeOrder_laws hd) j (fun p hp hq ↦ ?_) x hn
  rw [primeOrder_inc hd hp, primeOrder_inc hd hq, sub_zero, Nat.cast_le]
  apply (FiniteMultiplicity.of_prime_left hd hq).le_multiplicity_of_pow_dvd
  refine (coordinate_divides i _).mpr fun m hm ↦
    (coordinate_divides i _).mp (pow_multiplicity_dvd (X i) p) m ?_
  rw [MvPolynomial.mem_support_iff, coeff_euler] at hm
  exact MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hm)

/-- Read the exponent from any monomial in the reduced numerator. -/
theorem eigen_order {j : Fin L} {x : Functions L} {z : ℤ}
    (hx : 0 ≤ primeOrder (X j) x)
    (he : logDeriv j x = (z : Functions L) * x)
    {a} (ha : a ∈ (numerator x).support) : (a j : ℤ) = z := by
  have hd : Prime (X j : Polys L) := X_prime
  have hh : ¬∀ b ∈ (denominator x).support, 1 ≤ b j := by
    rw [← coordinate_divides, pow_one]
    exact denominator_unit hd hx
  push Not at hh
  obtain ⟨b, hb, hb'⟩ := hh
  have h : euler j (numerator x) * denominator x =
      numerator x * (euler j (denominator x) + z * denominator x) := by
    apply inc_injective
    simp only [map_mul, map_add, map_intCast, fraction_eq]
    have hr := derivative_relation j x (fraction_eq x)
    rw [he] at hr
    change pDiff j _ * _ = _ * (pDiff j _ + _)
    linear_combination -inc (denominator x) * hr
  have hc := IsFractionRing.num_den_reduced (Polys L) x
  have hn : numerator x ∣ euler j (numerator x) := hc.dvd_of_dvd_mul_right ⟨_, h⟩
  have hq : denominator x ∣ euler j (denominator x) := by
    have hq' : denominator x ∣ euler j (denominator x) + z * denominator x :=
      hc.symm.dvd_of_dvd_mul_left ⟨_, h.symm.trans (mul_comm _ _)⟩
    exact (dvd_add_left (dvd_mul_left _ _)).mp hq'
  rw [euler_eigenvalue ha hn, euler_eigenvalue hb hq,
    show b j = 0 by omega, Nat.cast_zero, map_zero, zero_mul, zero_add, mul_assoc,
    mul_left_comm (numerator x)] at h
  have hu := mul_right_cancel₀
    (mul_ne_zero (support_nonempty.mp ⟨a, ha⟩) (denominator_ne x)) h
  rw [← map_intCast (C : ℚ →+* Polys L) z] at hu
  exact_mod_cast C_injective _ _ hu

theorem eigen_double {j : Fin L} {x : Functions L} {z : ℤ} (hz : 2 ≤ |z|)
    (hx : 0 ≤ primeOrder (X j) x) (hx' : x ≠ 0)
    (he : logDeriv j x = (z : Functions L) * x) :
    2 ≤ primeOrder (X j) x := by
  have hd : Prime (X j : Polys L) := X_prime
  have hm : 2 ≤ multiplicity (X j) (numerator x) := by
    apply (FiniteMultiplicity.of_prime_left hd (numerator_ne hx')).le_multiplicity_of_pow_dvd
    refine (coordinate_divides j _).mpr fun a ha ↦ ?_
    have h := eigen_order hx he ha
    rw [← h, abs_of_nonneg (Int.natCast_nonneg _)] at hz
    exact_mod_cast hz
  rw [primeOrder, multiplicity_eq_zero_of_not_dvd (denominator_unit hd hx),
    Nat.cast_zero, sub_zero]
  exact_mod_cast hm

variable {V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))}
    {e : Profile h} {j l : Fin (L+1)}
    {a : Fin (finrank (Functions (L+1)) V) → Fin h}

theorem normalized_eigen (ha : minor (rows V) a ≠ 0)
    (hs : Stable (connection e L l) V) (i t) :
    let u := normalizeRows (rows V) a i
    logDeriv l (u t) = ((exponentColumn e l (a i) - exponentColumn e l t : ℤ) :
      Functions (L+1)) * u t := by
  let u := normalizeRows (rows V) a i
  have hu : u ∈ V := V.sum_mem fun q _ ↦ V.smul_mem _ (finBasis _ V q).property
  have h : (connection e L l).act u - (exponentColumn e l (a i) : Functions (L+1)) • u = 0 := by
    refine zero_of_pivot ha (V.sub_mem (hs u hu) (V.smul_mem _ hu)) ?_
    intro q
    simp only [Pi.sub_apply, connection, u, normalize_pivot ha, Pi.smul_apply, smul_eq_mul]
    by_cases hq : i = q
    · subst q
      simp [logDeriv_one]
    · simp [hq, logDeriv_zero]
  have h' := congrFun h t
  simp only [Pi.sub_apply, connection, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h'
  dsimp only
  rw [Int.cast_sub]
  linear_combination h'

theorem corrected_double
    (hk : ∀ l : Fin (L+1), l < j → ∀ i t : Fin h, i ≠ t → 2 ≤ |e L l.val i - e L l.val t|)
    (ha : minor (rows V) a ≠ 0)
    (hl : l < j) (hs : Stable (connection e L l) V)
    (i t) (hx : normalizeRows (rows V) a i t ≠ 0 →
      0 ≤ primeOrder (X l) (normalizeRows (rows V) a i t)) :
    let u := normalizeRows (rows V) a i
    let y := (connection e L j).act u - (exponentColumn e j (a i) : Functions (L+1)) • u
    y t ≠ 0 → 2 ≤ primeOrder (X l) (y t) := by
  let x := normalizeRows (rows V) a i t
  let z := exponentColumn e j t - exponentColumn e j (a i)
  have he : ((connection e L j).act (normalizeRows (rows V) a i) -
        (exponentColumn e j (a i) : Functions (L+1)) • normalizeRows (rows V) a i) t =
      logDeriv j x + (z : Functions (L+1)) * x := by
    simp only [connection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, Int.cast_sub, x]
    ring
  dsimp only
  rw [he]
  intro hn
  have hm : x ≠ 0 := by
    intro h
    simp [h, logDeriv_zero] at hn
  have ht : a i ≠ t := by
    rintro rfl
    simp [x, z, normalize_pivot ha, logDeriv_one] at hn
  have hq : 2 ≤ primeOrder (X l) x :=
    eigen_double (hk l hl (a i) t ht) (hx hm) hm (normalized_eigen ha hs i t)
  exact order_shift (primeOrder_laws X_prime) (primeOrder_int X_prime) (fun _ ↦ hq)
    (fun h ↦ hq.trans (coordinate_logDeriv l j x h)) hn

end FloorProduct.Geometry
