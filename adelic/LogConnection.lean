module

public import Filtrations
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.NumDen
public import Mathlib.Tactic.LinearCombination

/-! The actual logarithmic derivatives on the fraction field from §3
and the diagonal connection of §4. -/
@[expose] public section
noncomputable section
namespace FloorProduct
namespace Geometry
open MvPolynomial IsFractionRing
open scoped nonZeroDivisors

variable {L h : ℕ}

abbrev inc : Polys L →+* Functions L := algebraMap (Polys L) (Functions L)

theorem inc_injective : Function.Injective (inc (L := L)) :=
  IsFractionRing.injective (Polys L) (Functions L)

theorem inc_ne {p : Polys L} (hp : p ≠ 0) : inc p ≠ 0 :=
  (map_ne_zero_iff _ inc_injective).mpr hp

abbrev numerator (x : Functions L) := IsFractionRing.num (Polys L) x

abbrev denominator (x : Functions L) : Polys L := IsFractionRing.den (Polys L) x

theorem denominator_ne (x : Functions L) : denominator x ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den (Polys L) x).property

theorem fraction_eq (x : Functions L) : inc (numerator x) = x * inc (denominator x) :=
  (div_eq_iff (inc_ne (denominator_ne x))).mp (IsFractionRing.mk'_num_den' (Polys L) x)

def pDiff (j : Fin L) (p : Polys L) : Functions L := inc (X j * pderiv j p)

theorem pDiff_add (j : Fin L) (p q : Polys L) :
    pDiff j (p + q) = pDiff j p + pDiff j q := by
  simp only [pDiff, map_add, mul_add]

theorem pDiff_mul (j : Fin L) (p q : Polys L) :
    pDiff j (p * q) = pDiff j p * inc q + inc p * pDiff j q := by
  simp only [pDiff, pderiv_mul, map_add, map_mul]
  ring

def logDeriv (j : Fin L) (x : Functions L) :=
  (pDiff j (numerator x) - x * pDiff j (denominator x)) / inc (denominator x)

/-- The quotient rule for any representative, with no coprimality hypothesis. -/
theorem derivative_relation (j : Fin L) (x : Functions L) {p q : Polys L}
    (h : inc p = x * inc q) :
    logDeriv j x * inc q = pDiff j p - x * pDiff j q := by
  have hc : p * denominator x = numerator x * q := by
    apply inc_injective
    rw [map_mul, map_mul, h, fraction_eq]
    ring
  have hd := congrArg (pDiff j) hc
  rw [pDiff_mul, pDiff_mul, h, fraction_eq] at hd
  rw [logDeriv, div_mul_eq_mul_div, div_eq_iff (inc_ne (denominator_ne x))]
  linear_combination -hd

theorem logDeriv_inc (j : Fin L) (p : Polys L) :
    logDeriv j (inc p) = inc (X j * pderiv j p) := by
  simpa [pDiff] using derivative_relation j (inc p) (p := p) (q := 1) (by simp)

theorem logDeriv_add (j : Fin L) (x y : Functions L) :
    logDeriv j (x + y) = logDeriv j x + logDeriv j y := by
  have he : inc (numerator x * denominator y + denominator x * numerator y) =
      (x+y) * inc (denominator x * denominator y) := by
    rw [map_add, map_mul, map_mul, map_mul, fraction_eq, fraction_eq]
    ring
  apply mul_right_cancel₀ (inc_ne (mul_ne_zero (denominator_ne x) (denominator_ne y)))
  rw [derivative_relation j _ he, pDiff_add, pDiff_mul, pDiff_mul, pDiff_mul,
    fraction_eq, fraction_eq, map_mul]
  have hx := derivative_relation j x (fraction_eq x)
  have hy := derivative_relation j y (fraction_eq y)
  linear_combination -(inc (denominator y)) * hx - (inc (denominator x)) * hy

theorem logDeriv_mul (j : Fin L) (x y : Functions L) :
    logDeriv j (x * y) = x * logDeriv j y + logDeriv j x * y := by
  have he : inc (numerator x * numerator y) =
      (x*y) * inc (denominator x * denominator y) := by
    rw [map_mul, map_mul, fraction_eq, fraction_eq]
    ring
  apply mul_right_cancel₀ (inc_ne (mul_ne_zero (denominator_ne x) (denominator_ne y)))
  rw [derivative_relation j _ he, pDiff_mul, pDiff_mul, fraction_eq, fraction_eq, map_mul]
  have hx := derivative_relation j x (fraction_eq x)
  have hy := derivative_relation j y (fraction_eq y)
  linear_combination -(y * inc (denominator y)) * hx - (x * inc (denominator x)) * hy

/-- Exponent of the indicated variable in a block monomial. -/
def exponentColumn (e : Profile h) (j : Fin (L+1)) (i : Fin h) :=
  e L j.val i

def connection (e : Profile h) (L : ℕ) (j : Fin (L+1)) :
    Connection (Functions (L+1)) (Fin h → Functions (L+1)) where
  deriv := logDeriv j
  act u i := logDeriv j (u i) + (exponentColumn e j i : Functions (L+1)) * u i
  add u v := by
    funext i
    simp only [Pi.add_apply, logDeriv_add]
    ring
  leibniz a u := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, logDeriv_mul]
    ring

theorem logDeriv_zero (j : Fin L) : logDeriv j 0 = 0 := by
  simpa using logDeriv_add j 0 0

theorem logDeriv_one (j : Fin L) : logDeriv j 1 = 0 := by
  simpa using logDeriv_mul j 1 1

theorem logDeriv_sum {ι : Type} (j : Fin L) (S : Finset ι) (x : ι → Functions L) :
    logDeriv j (∑ i ∈ S, x i) = ∑ i ∈ S, logDeriv j (x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [logDeriv_zero]
  | @insert i S hi ih => rw [Finset.sum_insert hi, logDeriv_add, ih, Finset.sum_insert hi]

theorem logDeriv_zpow (j : Fin L) {x a : Functions L} (hx : x ≠ 0)
    (ha : logDeriv j x = a * x) (n : ℤ) :
    logDeriv j (x ^ n) = n * a * x ^ n := by
  have hp (m : ℕ) : logDeriv j (x ^ m) = m * a * x ^ m := by
    induction m with
    | zero => simp [logDeriv_one]
    | succ m hm =>
      rw [pow_succ, logDeriv_mul, hm, ha, Nat.cast_succ]
      ring
  cases n with
  | ofNat m => simpa using hp m
  | negSucc m =>
    have hd := logDeriv_mul j (x ^ (m+1)) ((x ^ (m+1))⁻¹)
    have h := pow_ne_zero (m+1) hx
    rw [mul_inv_cancel₀ h, logDeriv_one, hp] at hd
    apply mul_left_cancel₀ h
    rw [zpow_negSucc, Int.cast_negSucc]
    push_cast at hd ⊢
    linear_combination -hd

def variableY (j : Fin L) : Functions L := inc (X j)

theorem variableY_ne (j : Fin L) : variableY j ≠ 0 := inc_ne (X_ne_zero _)

theorem logDeriv_variableY (j k : Fin L) :
    logDeriv j (variableY k) = (if k = j then 1 else 0) * variableY k := by
  rw [variableY, logDeriv_inc]
  by_cases h : k = j
  · subst k
    simp
  · simp [h, pderiv_X_of_ne h]

def laurent (b : Fin L → ℤ) := ∏ i, variableY i ^ b i

theorem laurent_ne (b : Fin L → ℤ) : laurent b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero _ (variableY_ne i)

theorem logDeriv_laurent (j : Fin L) (b : Fin L → ℤ) :
    logDeriv j (laurent b) = (b j : Functions L) * laurent b := by
  have h (S : Finset (Fin L)) :
      logDeriv j (∏ i ∈ S, variableY i ^ b i) =
        (if j ∈ S then (b j : Functions L) else 0) * ∏ i ∈ S, variableY i ^ b i := by
    induction S using Finset.induction_on with
    | empty => simp [logDeriv_one]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, logDeriv_mul, ih,
        logDeriv_zpow j (variableY_ne i) (logDeriv_variableY j i)]
      by_cases he : i = j
      · subst i
        simp [hi, mul_assoc]
      · simp [he, Ne.symm he]
        ring_nf
  simpa [laurent] using h Finset.univ

def multiplier (e : Profile h) (L : ℕ) (i : Fin h) :=
  laurent (fun j : Fin (L+1) ↦ exponentColumn e j i)

theorem multiplier_ne (e : Profile h) (L : ℕ) (i : Fin h) :
    multiplier e L i ≠ 0 := laurent_ne _

theorem logDeriv_multiplier (e : Profile h) (j : Fin (L+1)) (i : Fin h)
    (u : Fin h → Functions (L+1)) :
    logDeriv j (multiplier e L i * u i) = multiplier e L i * (connection e L j).act u i := by
  rw [logDeriv_mul, multiplier, logDeriv_laurent]
  simp only [connection]
  ring

def shear (e : Profile h) (i₀ : Fin h) (u : Fin h → Functions (L+1)) (i : Fin h) :=
  if i = i₀ then (∑ t, multiplier e L t * u t) / multiplier e L i₀ else u i

theorem connection_shear (e : Profile h) (i₀ : Fin h)
    (u : Fin h → Functions (L+1)) (j : Fin (L+1)) :
    (connection e L j).act (shear e i₀ u) = shear e i₀ ((connection e L j).act u) := by
  funext i
  by_cases hi : i = i₀
  · subst i
    apply mul_left_cancel₀ (multiplier_ne e L i₀)
    rw [← logDeriv_multiplier, shear, shear, ite_eq_left rfl, ite_eq_left rfl,
      mul_div_cancel₀ _ (multiplier_ne e L i₀), mul_div_cancel₀ _ (multiplier_ne e L i₀),
      logDeriv_sum]
    exact Finset.sum_congr rfl fun k _ ↦ logDeriv_multiplier e j k u
  · simp [connection, shear, hi]

end Geometry
end FloorProduct
