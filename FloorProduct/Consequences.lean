module

public import FloorProduct.LimitTransfer
public import Mathlib.RingTheory.Algebraic.Defs

/-! Consequences of the multiplicative estimate. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace FloorProduct
variable {h : ℕ} {e : Fin h → ℤ} {t : ℝ}

/-- The height-only lower bound, for any fixed support of integer exponents. -/
theorem LimitEstimate.sparse (ht : LimitEstimate t e) (ε : ℝ) (he : 0 < ε) :
    ∃ H₀ : ℝ, ∀ x : Fin h → ℤ, H₀ ≤ height x →
      height x ^ (1 - (h:ℝ) - ε) ≤ |form e x t| := by
  obtain ⟨N, hN⟩ := ht ε he
  refine ⟨max N 1, ?_⟩
  intro x hx
  obtain ⟨hn, hx1⟩ := max_le_iff.mp hx
  have hx0 := zero_lt_one.trans_le hx1
  have hu := (hN x hn).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (box_le hx1) hx0.le) (abs_nonneg _))
  rw [show 1 - (h:ℝ) - ε = -ε - (h - 1 : ℝ) by ring,
    Real.rpow_sub hx0, Real.rpow_sub hx0, Real.rpow_natCast, Real.rpow_one,
    div_le_iff₀ (by positivity), mul_comm]
  exact hu

theorem LimitEstimate.nonzero (ht : LimitEstimate t e) (x : Fin h → ℤ)
    (i : Fin h) (hi : x i ≠ 0) : form e x t ≠ 0 := by
  intro hz
  obtain ⟨H, hH⟩ := ht 1 zero_lt_one
  obtain ⟨m, hm⟩ := exists_nat_gt (max H 1)
  let y (j : Fin h) : ℤ := m * x j
  have hm' : (m:ℝ) ≤ height y := by
    apply le_trans _ (coeff_le y i)
    have hi' : (1:ℝ) ≤ |(x i : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast (show 1 ≤ (x i).natAbs from Int.natAbs_pos.mpr hi)
    simp only [y, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) hi'
  have hy := max_le_iff.mp (hm.le.trans hm')
  have he : form e y t = 0 := by
    rw [show form e y t = (m:ℝ) * form e x t by
      simp only [form, y, Int.cast_mul, Int.cast_natCast, mul_sum, mul_assoc], hz, mul_zero]
  have hh := hH y hy.1
  rw [weighted, he, abs_zero, mul_zero] at hh
  exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le hy.2) _).not_ge hh

def consecutive (h : ℕ) (i : Fin h) : ℤ := i.val

theorem consecutive_gap (hh : 2 ≤ h) : MinGap (consecutive h) 1 := by
  refine ⟨le_rfl, ?_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp, by simp [consecutive]⟩
  intro i j hij
  apply Int.natAbs_pos.mpr
  exact sub_ne_zero.mpr (fun he ↦ hij (Fin.ext (Int.ofNat_inj.mp he)))

theorem form_coeff (p : ℤ[X]) (hp : p.natDegree < h) (t : ℝ) :
    form (consecutive h) (fun i ↦ p.coeff i.val) t = aeval t p := by
  rw [aeval_def, eval₂_eq_sum_range' _ hp, ← Fin.sum_univ_eq_sum_range]
  simp [form, consecutive]

theorem transcendental_of_estimates
    (hall : ∀ h : ℕ, 2 ≤ h → LimitEstimate t (consecutive h)) : Transcendental ℤ t := by
  rintro ⟨p, hp, hz⟩
  let d := p.natDegree + 2
  have hd : p.natDegree < d := by unfold d; omega
  have hn := (hall d (by unfold d; omega)).nonzero (fun i ↦ p.coeff i.val)
    ⟨p.natDegree, hd⟩ (by simpa using hp)
  exact hn ((form_coeff p hd t).trans hz)

theorem floor_transcendental {A : ℝ} (hA : 1 < A)
    (hfin : ∀ h : ℕ, 2 ≤ h → FiniteEstimate (floors A) (consecutive h) 1) :
    Transcendental ℤ (limit A (floors A)) :=
  transcendental_of_estimates fun h hh ↦
    floor_transfer hA hh (consecutive_gap hh) (hfin h hh)

end FloorProduct
