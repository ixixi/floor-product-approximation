module

public import FloorProduct.Error

/-! The constants in the perturbation estimate are uniform over all coefficient vectors. -/
@[expose] public section
noncomputable section
open Finset Filter Topology
namespace FloorProduct

variable {h : ℕ}

def height (x : Fin h → ℤ) : ℝ := ↑(univ.sup fun i ↦ (x i).natAbs)
def box (x : Fin h → ℤ) : ℝ := ∏ i, max 1 |(x i : ℝ)|
def form (e x : Fin h → ℤ) (t : ℝ) : ℝ := ∑ i, (x i : ℝ) * t ^ e i
def weighted (e x : Fin h → ℤ) (t : ℝ) : ℝ := box x / height x * |form e x t|

/-- A positive lower bound for the gaps, attained by some pair. -/
def MinGap (e : Fin h → ℤ) (k : ℕ) : Prop :=
  1 ≤ k ∧ (∀ i j, i ≠ j → k ≤ (e i - e j).natAbs) ∧
    ∃ i j, i ≠ j ∧ (e i - e j).natAbs = k

/-- MF2, with the stage threshold outside the quantifier over integer vectors. -/
def FiniteEstimate (T : ℕ → ℕ) (e : Fin h → ℤ) (k : ℕ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ᶠ n in atTop, ∀ x : Fin h → ℤ,
    1 ≤ height x → height x ≤ (T n : ℝ) ^ ((k : ℝ) - ε) →
    (T n : ℝ) ^ (-η) ≤ weighted e x (stage T n)

/-- MF10, including the unit coefficient in front of the lower bound. -/
def LimitEstimate (t : ℝ) (e : Fin h → ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x : Fin h → ℤ,
    H₀ ≤ height x → height x ^ (-ε) ≤ weighted e x t

theorem coeff_le (x : Fin h → ℤ) (i : Fin h) : |(x i : ℝ)| ≤ height x := by
  rw [height, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr (le_sup (f := fun j ↦ (x j).natAbs) (mem_univ i))

theorem box_le {x : Fin h → ℤ} (hx : 1 ≤ height x) : box x ≤ height x ^ h := by
  calc
    box x ≤ ∏ _ : Fin h, height x :=
      prod_le_prod₀ (fun _ _ ↦ le_trans zero_le_one (le_max_left _ _))
        fun i _ ↦ max_le hx (coeff_le x i)
    _ = _ := by simp

theorem box_pos (x : Fin h → ℤ) : 0 < box x :=
  prod_pos fun _ _ ↦ zero_lt_one.trans_le (le_max_left _ _)

theorem weighted_error {A R : ℝ} {T : ℕ → ℕ} (hd : Decay A T R)
    (hr : 1 < R) (hA : 1 < A) (hT : ∀ n, 0 < T n) (e : Fin h → ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x →
      weighted e x (stage T n) - weighted e x (limit A T) ≤
        C * height x ^ h / target R n := by
  obtain ⟨hu, hu0⟩ := hd.stage_limit hr hA hT
  obtain ⟨D, hD, hErr⟩ := hd.error hr hA hT
  choose c hc h using fun i ↦ local_bound
    (differentiableAt_zpow.mpr (Or.inl hu0.ne' : limit A T ≠ 0 ∨ 0 ≤ e i)) hu
  have hsum : 0 ≤ ∑ i, c i := sum_nonneg fun i _ ↦ (hc i).le
  refine ⟨(∑ i, c i) * D, by positivity, ?_⟩
  filter_upwards [hErr, eventually_all.mpr h] with n hn he
  intro x hx
  have hx0 := zero_lt_one.trans_le hx
  have hR := zero_lt_one.trans_le (target_one hr n)
  have hf : |form e x (stage T n) - form e x (limit A T)| ≤
      ∑ i, height x * (c i * (D / target R n)) := by
    unfold form
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul (coeff_le x i) ((he i).trans (mul_le_mul_of_nonneg_left hn (hc i).le))
      (abs_nonneg _) hx0.le
  rw [← mul_sum, ← sum_mul] at hf
  unfold weighted
  rw [← mul_sub]
  calc
    _ ≤ box x / height x * (height x * ((∑ i, c i) * (D / target R n))) :=
      mul_le_mul_of_nonneg_left ((abs_sub_abs_le_abs_sub _ _).trans hf)
        (div_nonneg (box_pos x).le hx0.le)
    _ = (∑ i, c i) * D * box x / target R n := by field_simp
    _ ≤ _ := by gcongr; exact box_le hx

end FloorProduct
