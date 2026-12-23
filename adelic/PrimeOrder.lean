module

public import DifferentialOrder
import all WeightedArc
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Valuations at polynomial primes. The nonnegative local rings are
closed under the logarithmic derivatives. Their intersection in the
function field consists exactly of the polynomials. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open MvPolynomial

variable {L : ℕ} {d : Polys L} (hd : Prime d)

def primeOrder (d : Polys L) (x : Functions L) : ℝ :=
  (multiplicity d (numerator x) : ℝ) - multiplicity d (denominator x)

include hd

private theorem valuation_mul {p q : Polys L} (hp : p ≠ 0) (hq : q ≠ 0) :
    (multiplicity d (p*q) : ℝ) = multiplicity d p + (multiplicity d q : ℝ) := by
  rw [multiplicity_mul hd (.of_prime_left hd (mul_ne_zero hp hq)), Nat.cast_add]

theorem primeOrder_laws : OrderLaws (primeOrder d) := by
  refine frac_laws (fun p ↦ (multiplicity d p : ℝ)) (valuation_mul hd) ?_
  intro p q hn
  have h : min (multiplicity d p) (multiplicity d q) ≤ multiplicity d (p+q) :=
    (FiniteMultiplicity.of_prime_left hd hn).le_multiplicity_of_pow_dvd
      (dvd_add (pow_dvd_of_le_multiplicity (min_le_left _ _))
        (pow_dvd_of_le_multiplicity (min_le_right _ _)))
  exact_mod_cast h

theorem primeOrder_inc {p : Polys L} (hp : p ≠ 0) :
    primeOrder d (inc p) = (multiplicity d p : ℝ) := by
  have h := frac_value (v := fun a ↦ (multiplicity d a : ℝ)) (valuation_mul hd)
    (inc_ne hp) one_ne_zero (show inc p = inc p * inc (1 : Polys L) by simp)
  rw [multiplicity_eq_zero_of_not_dvd (show ¬d ∣ 1 from fun h ↦
    hd.not_isUnit (isUnit_of_dvd_one h)), Nat.cast_zero, sub_zero] at h
  exact h

theorem primeOrder_nonneg {p : Polys L} (hp : p ≠ 0) : 0 ≤ primeOrder d (inc p) :=
  (primeOrder_inc hd hp).symm ▸ Nat.cast_nonneg _

theorem denominator_unit {x : Functions L} (hx : 0 ≤ primeOrder d x) :
    ¬ d ∣ denominator x := by
  intro h
  have hn : ¬d ∣ numerator x := fun hh ↦ hd.not_isUnit
    ((IsFractionRing.num_den_reduced (Polys L) x) hh h)
  have hp : 0 < multiplicity d (denominator x) :=
    Nat.pos_of_ne_zero fun he ↦
      (multiplicity_eq_zero (.of_prime_left hd (denominator_ne x))).mp he h
  rw [primeOrder, multiplicity_eq_zero_of_not_dvd hn, Nat.cast_zero, zero_sub,
    neg_nonneg] at hx
  exact (not_le.mpr (Nat.cast_pos.mpr hp : 0 < (multiplicity d (denominator x) : ℝ))) hx

theorem primeOrder_logDeriv (j : Fin L) {x : Functions L} (hx : 0 ≤ primeOrder d x)
    (hn : logDeriv j x ≠ 0) : 0 ≤ primeOrder d (logDeriv j x) := by
  have he := derivative_relation j x (fraction_eq x)
  rw [sub_eq_add_neg] at he
  have hv := primeOrder_laws hd
  have hq := inc_ne (denominator_ne x)
  have h : primeOrder d (logDeriv j x * inc (denominator x)) =
      primeOrder d (logDeriv j x) := by
    rw [hv.mul _ _ hn hq, primeOrder_inc hd (denominator_ne x),
      multiplicity_eq_zero_of_not_dvd (denominator_unit hd hx), Nat.cast_zero, add_zero]
  rw [← h, he]
  refine sum_bound hv ?_ ?_ (he ▸ mul_ne_zero hn hq)
  · intro hh
    exact primeOrder_nonneg hd (p := euler j (numerator x))
      ((map_ne_zero_iff _ inc_injective).mp hh)
  · intro hh
    have hh' := neg_ne_zero.mp hh
    rw [hv.neg _ hh', hv.mul _ _ (left_ne_zero_of_mul hh') (right_ne_zero_of_mul hh')]
    exact add_nonneg hx (primeOrder_nonneg hd (p := euler j (denominator x))
      ((map_ne_zero_iff _ inc_injective).mp (right_ne_zero_of_mul hh')))

theorem primeOrder_int (z : ℤ) (h : (z : Functions L) ≠ 0) :
    0 ≤ primeOrder d (z : Functions L) := by
  have hz : (z : Polys L) ≠ 0 := fun he ↦ h (by rw [← map_intCast inc, he, map_zero])
  simpa using primeOrder_nonneg hd hz

theorem unit_word {h : ℕ} (V : Submodule (Functions L) (Fin h → Functions L)) :
    ∃ a, inc (primitive V a) ≠ 0 ∧ primeOrder d (inc (primitive V a)) = 0 := by
  have h : ¬∀ a, d ∣ primitive V a := fun hdv ↦ hd.not_isUnit (primitive_gcd V d hdv)
  obtain ⟨a, ha⟩ := not_forall.mp h
  have hp : primitive V a ≠ 0 := fun h ↦ ha (h.symm ▸ dvd_zero _)
  exact ⟨a, inc_ne hp, by rw [primeOrder_inc hd hp, multiplicity_eq_zero_of_not_dvd ha,
    Nat.cast_zero]⟩

omit hd in
theorem is_polynomial {x : Functions L} (hx : ∀ d : Polys L, Prime d → 0 ≤ primeOrder d x) :
    ∃ p : Polys L, inc p = x := by
  apply IsFractionRing.isInteger_of_isUnit_den (A := Polys L)
  by_contra hu
  obtain ⟨d, hd, hdv⟩ := WfDvdMonoid.exists_irreducible_factor hu (denominator_ne x)
  exact denominator_unit hd.prime (hx d hd.prime) hdv

end FloorProduct.Geometry
