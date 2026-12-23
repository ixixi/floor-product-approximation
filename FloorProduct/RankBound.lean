module

public import FloorProduct.Basic

/-! The rank argument common to the differential estimates (12) and (MF8).
The hypotheses below describe the output of the minor calculations.
They do not assert that any particular space satisfies those hypotheses. -/
@[expose] public section
namespace FloorProduct

/-- Combine the degree, divisibility and order inequalities. -/
theorem differential_loss {D D₁ D₂ m m₁ m₂ deg ord q l : ℝ}
    (hdeg : deg + D₁ + D₂ ≤ 2 * D) (hdiv : l * (q - 1) ≤ deg - ord)
    (hord : 2 * m - l * q ≤ ord + m₁ + m₂) :
    2 * (m - D) ≤ (m₁ - D₁) + (m₂ - D₂) + l := by
  linarith

variable {ι : Type*} {h : ℕ} {r : ι → ℕ} {Δ : ι → ℝ}

/-- At each positive value one can move to dimensions r-l and r+l. -/
def RankStep (r : ι → ℕ) (Δ : ι → ℝ) : Prop :=
  ∀ v, 0 < Δ v → ∃ u w : ι, ∃ l : ℕ, 1 ≤ l ∧ r u + l = r v ∧ r w = r v + l ∧
    2 * Δ v ≤ Δ u + Δ w + l

private theorem rank_aux {B α : ℝ} (hα : 1/2 < α)
    (hr : ∀ v, r v ≤ h) (hb : ∀ v, Δ v ≤ B) (hs : RankStep r Δ) (v : ι) :
    Δ v ≤ α * r v * (h - (r v : ℝ)) := by
  let F (u : ι) := Δ u - α * r u * (h - (r u : ℝ))
  have hf (u : ι) : F u ≤ Δ u := by
    have hu : (r u : ℝ) ≤ h := by exact_mod_cast hr u
    have ha : 0 ≤ α := by linarith
    exact sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hu))
  by_contra! hv
  have hv' : 0 < F v := sub_pos.mpr hv
  have hh (n : ℕ) : ∃ u, 0 < F u ∧ n * (α - 1/2) ≤ F u := by
    induction n with
    | zero => exact ⟨v, hv', by simpa using hv'.le⟩
    | succ n ih =>
      obtain ⟨x, hx, hn⟩ := ih
      obtain ⟨u, w, l, hl, hu, hw, hs'⟩ := hs x (hx.trans_le (hf x))
      have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
      have hu' : (r u : ℝ) = r x - (l:ℝ) := eq_sub_of_add_eq (by exact_mod_cast hu)
      have hw' : (r w : ℝ) = r x + (l:ℝ) := by exact_mod_cast hw
      have hg : 2*α - 1 ≤ 2*α*(l:ℝ)^2 - l := by
        have ha : 0 ≤ 2*α - 1 := by linarith
        nlinarith [mul_nonneg ha (sub_nonneg.mpr (show (1:ℝ) ≤ (l:ℝ)^2 from
          one_le_pow₀ hl'))]
      have hi : 2 * (F x + (α - 1/2)) ≤ F u + F w := by
        unfold F
        rw [hu', hw']
        linarith
      rw [Nat.cast_succ]
      rcases le_total (F u) (F w) with hvw | hwv
      · exact ⟨w, by linarith, by linarith⟩
      · exact ⟨u, by linarith, by linarith⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B / (α - 1/2))
  obtain ⟨u, _, hu⟩ := hh n
  exact ((div_lt_iff₀ (sub_pos.mpr hα)).mp hn).not_ge (hu.trans ((hf u).trans (hb u)))

theorem rank_bound {B : ℝ} (hr : ∀ v, r v ≤ h) (hb : ∀ v, Δ v ≤ B)
    (hs : RankStep r Δ) (v : ι) :
    Δ v ≤ r v * (h - (r v : ℝ)) / 2 := by
  by_contra! hn
  let d := r v * (h - (r v : ℝ))
  have hd : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hr v))
  have hp : 0 < Δ v - d/2 := sub_pos.mpr hn
  let ε := (Δ v - d/2) / (d+1)
  have he : 0 < ε := by unfold ε; positivity
  have heq : ε * (d+1) = Δ v - d/2 := div_mul_cancel₀ _ (by positivity)
  have haux := rank_aux (α := 1/2 + ε) (by linarith) hr hb hs v
  rw [mul_assoc] at haux
  change Δ v ≤ (1/2 + ε) * d at haux
  linarith

/-- The shift used after the arithmetic lower bound exceeds the rank bound. -/
theorem shift_contradiction {B ω : ℝ} (hr : ∀ v, r v ≤ h) (hb : ∀ v, Δ v ≤ B)
    (hs : RankStep r Δ) (v : ι) (hv : 0 < r v) (hω : (h:ℝ)/2 < ω)
    (ha : (r v : ℝ) * ω ≤ Δ v) : False := by
  have hv' : (0:ℝ) < r v := by exact_mod_cast hv
  nlinarith [rank_bound hr hb hs v, mul_lt_mul_of_pos_left hω hv']

end FloorProduct
