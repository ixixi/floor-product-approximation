module

public import RankReal

/-! The finite and limiting inequalities for bounded varying arrays.
The same comparison works for every Laurent profile. Only the last
column enters the stable calculation. -/
@[expose] public noncomputable section
namespace FloorProduct.Varying
open Filter FloorRigidity Geometry

theorem all_estimates {h : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ} (A : Base)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hh : 2 ≤ h) (hu : Bounded u) (hg : Gaps u) :
    BoxEstimate ((A.a : ℝ) / A.b) T u ∧ FiniteEstimate ((A.a : ℝ) / A.b) T u ∧
    LimitEstimate ((A.a : ℝ) / A.b) T u := by
  have ha : 1 < (A.a : ℝ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)
  refine limit_of_minor_estimates (A.b_pos.trans A.larger) A.b_pos ha hT ht hh hu hg
    (K := fun L ↦ Functions (L+1)) (fun L w ↦ system (profile w) L)
    (fun L w ↦ connection (profile w) L) ?_ ?_ ?_
  · intro L hL w _ i₀ c hs
    obtain ⟨F,hF,B,z,hz⟩ := Varying.select_block A hs
    exact ⟨_, orthogonalSpace_nonzero A hF hT ht z (L+1) (hz.mono fun _ hn ↦ hn.1),
      Rank.block_bound hL hF hT ht hz⟩
  · intro L _ w _ i₀ V hs
    have he : profile w L L = last w := by
      funext i
      simp [profile, last, Fin.last]
    rw [← he]
    exact constant_data (profile w) L V i₀ hs
  · intro L _ w hw i₀ c V j _ hs
    exact exterior_data V i₀ c j (varying_gap hw j) hs

/-- Fixed coordinate widths are valid whenever the current last
exponent column lies in their strict region. -/
theorem box_estimates {h : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ} (A : Base)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hh : 2 ≤ h) (hu : Bounded u) (hg : Gaps u) :
    BoxEstimate ((A.a : ℝ) / A.b) T u :=
  (all_estimates A hT ht hh hu hg).1

/-- Common width below 2/3 in the scale of the next factor, and the
limit estimate, with no restriction on the order in each column. -/
theorem estimates {h : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ} (A : Base)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hh : 2 ≤ h) (hu : Bounded u) (hg : Gaps u) :
    FiniteEstimate ((A.a : ℝ) / A.b) T u ∧ LimitEstimate ((A.a : ℝ) / A.b) T u :=
  (all_estimates A hT ht hh hu hg).2

/-- In the normalization of the last included factor, the widths are
exactly those of the strict region of its own exponent column. -/
theorem last_box {h : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ} (A : Base)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hh : 2 ≤ h) (hu : Bounded u) (hg : Gaps u)
    (μ : Fin h → ℝ) (hμ : ∀ i, 0 ≤ μ i) {η : ℝ} (hη : 0 < η) :
    let a := (A.a : ℝ) / A.b
    ∀ᶠ n in atTop, Region (fun i ↦ u i n) μ → ∀ x : Fin h → ℤ,
      1 ≤ height x → (∀ i, |(x i : ℝ)| ≤ target a n ^ μ i) →
      target a n ^ (-η) ≤ weight x (fun i ↦ partialProd a T (u i) (n+1)) := by
  have ha : 1 < (A.a : ℝ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)
  exact (box_estimates A hT ht hh hu hg).last_scale ha μ hμ hη

/-- The minimum gap may itself vary across stages. -/
theorem last_gap {h : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ} (A : Base)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((A.a : ℝ) / A.b) T)
    (hh : 2 ≤ h) (hu : Bounded u) (hg : Gaps u)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    let a := (A.a : ℝ) / A.b
    ∀ᶠ n in atTop, ∀ k, MinGap (fun i ↦ u i n) k → ∀ x : Fin h → ℤ,
      1 ≤ height x → height x ≤ target a n ^ ((k:ℝ) - ε) →
      target a n ^ (-η) ≤ weight x (fun i ↦ partialProd a T (u i) (n+1)) := by
  have ha : 1 < (A.a : ℝ) / A.b :=
    (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)
  exact (box_estimates A hT ht hh hu hg).current_gap ha hu hε hη

end FloorProduct.Varying
