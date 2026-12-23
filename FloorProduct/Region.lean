module

public import FloorProduct.Forms

/-! The coefficient-wise region (MF2a). A witness for the strict inequality
can always be improved by deleting the largest cost and taking the extreme exponents. -/
@[expose] public section
noncomputable section
open Filter Finset
namespace FloorProduct

variable {h k : ℕ} {e : Fin h → ℤ} {μ : Fin h → ℝ} {T : ℕ → ℕ}

def Region (e : Fin h → ℤ) (μ : Fin h → ℝ) : Prop :=
  ∀ J : Finset (Fin h), 2 ≤ J.card →
    ∃ i ∈ J, ∃ a ∈ J, ∃ b ∈ J, ∑ l ∈ J.erase i, μ l < (e b : ℝ) - e a

def BoxEstimate (T : ℕ → ℕ) (e : Fin h → ℤ) : Prop :=
  ∀ μ : Fin h → ℝ, (∀ i, 0 ≤ μ i) → Region e μ →
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x →
      (∀ i, |(x i : ℝ)| ≤ (T n : ℝ) ^ μ i) →
      (T n : ℝ) ^ (-η) ≤ weighted e x (stage T n)

theorem Region.mono (hμ : Region e μ) {lam : Fin h → ℝ} (hl : ∀ i, lam i ≤ μ i) :
    Region e lam := by
  intro J hJ
  obtain ⟨i, hi, a, ha, b, hb, hm⟩ := hμ J hJ
  exact ⟨i, hi, a, ha, b, hb, lt_of_le_of_lt (sum_le_sum fun l _ ↦ hl l) hm⟩

theorem MinGap.span (hk : MinGap e k) (J : Finset (Fin h)) (hj : J.Nonempty) :
    ∃ a ∈ J, ∃ b ∈ J, ((J.card:ℝ) - 1) * k ≤ (e b : ℝ) - e a := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    obtain ⟨a, ha, hmin⟩ := J.exists_min_image e hj
    by_cases h1 : J.card ≤ 1
    · have hc : J.card = 1 := le_antisymm h1 (card_pos.mpr hj)
      exact ⟨a, ha, a, ha, by simp [hc]⟩
    have hc := card_erase_of_mem ha
    obtain ⟨c, hce, b, hbe, hs⟩ := ih _ (erase_ssubset ha) (card_pos.mp (by omega))
    obtain ⟨hca, hcJ⟩ := mem_erase.mp hce
    have hg := hk.2.1 c a hca
    have hg' : (k:ℝ) ≤ (e c : ℝ) - e a := by
      have hi : (k:ℤ) ≤ e c - e a := by
        rw [← Int.natAbs_of_nonneg (sub_nonneg.mpr (hmin c hcJ))]
        exact_mod_cast hg
      exact_mod_cast hi
    rw [hc, Nat.cast_sub (by omega), Nat.cast_one] at hs
    exact ⟨a, ha, b, (mem_erase.mp hbe).2, by linarith⟩

theorem MinGap.region (hk : MinGap e k) {u : ℝ} (hu : u < k) :
    Region e (fun _ ↦ u) := by
  intro J hj
  obtain ⟨a, ha, b, hb, hs⟩ := hk.span J (card_pos.mp (by omega))
  refine ⟨a, ha, a, ha, b, hb, lt_of_lt_of_le ?_ hs⟩
  rw [sum_const, nsmul_eq_mul, card_erase_of_mem ha, Nat.cast_sub (by omega), Nat.cast_one]
  have hj' : (2:ℝ) ≤ J.card := by exact_mod_cast hj
  exact mul_lt_mul_of_pos_left hu (by linarith)

/-- The coefficient-wise finite-stage assertion implies the common-cap assertion. -/
theorem BoxEstimate.finite (hb : BoxEstimate T e) (hT : ∀ n, 0 < T n)
    (hk : MinGap e k) : FiniteEstimate T e k := by
  intro ε η he hη
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk.1)
  have hu : max 0 ((k:ℝ) - ε) < k := max_lt hk0 (by linarith)
  filter_upwards [hb _ (fun _ ↦ le_max_left _ _) (hk.region hu) η hη] with n hn
  intro x hx hX
  apply hn x hx
  intro i
  have hp : (1:ℝ) ≤ T n := by exact_mod_cast (show 1 ≤ T n from hT n)
  exact (coeff_le x i).trans (hX.trans (Real.rpow_le_rpow_of_exponent_le hp (le_max_right _ _)))

/-- A single large scale works for all subsets, with bounded rounding and shift
costs. When the distinguished index belongs to J it can be the deleted index. -/
theorem Region.shift (hμ : Region e μ) {lam : Fin h → ℝ} (hl : ∀ i, lam i ≤ μ i)
    (i₀ : Fin h) (hmax : ∀ i, lam i ≤ lam i₀) (C : ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ J : Finset (Fin h), 2 ≤ J.card →
      ∃ i ∈ J, (i₀ ∈ J → i = i₀) ∧ ∃ a ∈ J, ∃ b ∈ J,
        ∑ l ∈ J.erase i, (Q * lam l + C) < Q * ((e b : ℝ) - e a) := by
  apply eventually_all.mpr
  intro J
  by_cases hj : 2 ≤ J.card
  · obtain ⟨j, hj', a, ha, b, hb, hs⟩ := hμ.mono hl J hj
    let i := if i₀ ∈ J then i₀ else j
    have hi : i ∈ J := by unfold i; split <;> assumption
    have hji : lam j ≤ lam i := by unfold i; split; exact hmax _; exact le_rfl
    have hp : 0 < (e b : ℝ) - e a - ∑ l ∈ J.erase i, lam l := by
      rw [sum_erase_eq_sub hi]
      rw [sum_erase_eq_sub hj'] at hs
      linarith
    filter_upwards [eventually_gt_atTop ((∑ _l ∈ J.erase i, C) /
      ((e b : ℝ) - e a - ∑ l ∈ J.erase i, lam l))] with Q hQ
    intro _
    refine ⟨i, hi, fun h ↦ by simp [i, h], a, ha, b, hb, ?_⟩
    rw [sum_add_distrib, ← mul_sum]
    linarith [(div_lt_iff₀ hp).mp hQ]
  · exact Eventually.of_forall fun _ h ↦ (hj h).elim

end FloorProduct
