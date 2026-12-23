module

public import FloorProduct.Applications
public import FloorProduct.SharpRegion
public import RankReal

/-! Theorems 1.1–1.3 at a reduced nonintegral rational base. The
finite estimates include positive integer perturbations with small
error. The exact floor product is treated at the end. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open FloorRigidity Filter Topology

abbrev realBase (A : Base) : ℝ := (A.a : ℝ) / A.b

variable (A : Base) {h s k : ℕ} {T : ℕ → ℕ} {e : Fin h → ℤ} {r : Fin s → ℤ}

theorem one_lt_realBase : 1 < realBase A :=
  (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)

/-- Theorem 1.1 for every support. The joint estimate with a prescribed
minimum gap is proved in `finite_estimates`. -/
theorem rational_boxes (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    (h : ℕ) (hh : 2 ≤ h) (e : Fin h → ℤ) (he : Function.Injective e) : BoxEstimate T e := by
  obtain ⟨k, hk⟩ := exists_min_gap hh he
  exact (finite_estimates A hT ht hh hk).1

/-- At equality a constant enlargement suffices. Strict reversal gives
an exact relation inside the original box. -/
theorem rational_converse (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    {μ : Fin h → ℝ} {J : Finset (Fin h)}
    {l : ℤ} {d : ℕ} {u : ℝ} (hj : 2 ≤ J.card)
    (hu : 0 ≤ u) (hμ : ∀ i ∈ J, μ i ≤ u)
    (he : ∀ i ∈ J, l ≤ e i ∧ e i ≤ l + d)
    (hrev : u + d ≤ ∑ i ∈ J, μ i) :
    ∃ C : ℝ, 1 ≤ C ∧ (u + d < ∑ i ∈ J, μ i → C = 1) ∧
      ∀ᶠ n in atTop, BoxRelation e μ J C (T n) (stage T n) :=
  box_converse (one_lt_realBase A) hT ht hj hu hμ he hrev

/-- Both relative interior criteria following Theorem 1.1. -/
theorem rational_region (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    (hh : 2 ≤ h) (he : Function.Injective e) {μ : Fin h → ℝ} (hμ : ∀ i, 0 ≤ μ i) :
    (Region e μ ↔ ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, Admissible T e ν) ∧
    (Region e μ ↔ ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, NoRelation T e ν) :=
  interior_criterion (one_lt_realBase A) hT ht hμ (rational_boxes A hT ht h hh e he)

/-- Theorem 1.2, including all positive polynomial degrees. -/
theorem rational_limit (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    (hs : 2 ≤ s) (hr : Function.Injective r) :
    let t := limit (realBase A) T
    LimitEstimate t r ∧
    (∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x : Fin s → ℤ, H₀ ≤ height x →
      height x ^ (1 - (s:ℝ) - ε) ≤ |form r x t|) ∧
    IsLUB {w : ℝ | Attainable t r w} ((s:ℝ)-1) ∧
    Transcendental ℤ t ∧
    ∀ d : ℕ, 1 ≤ d → IsLUB {w : ℝ | PolynomialAttainable t d w} (d:ℝ) :=
  limit_of_box_estimates (one_lt_realBase A) hT ht (rational_boxes A hT ht) hs hr

/-- Theorem 1.3, for all starting indices, lengths and rectangles. -/
theorem rational_discrepancy (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    (hs : 1 ≤ s) (hr : Function.Injective r) (h₀ : ∀ i, r i ≠ 0) :
    ∃ k, MinGap (withZero r) k ∧ DiscrepancyEstimates (realBase A) T r k :=
  discrepancy_of_box_estimates (one_lt_realBase A) hT ht (rational_boxes A hT ht) hs hr h₀

theorem rational_separation (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    (hs : 1 ≤ s) (hk : MinGap (withZero r) k)
    {σ γ : ℝ} (hσ : 0 < σ) (hg : 0 < γ) :
    ∀ᶠ n in atTop, ∀ b : Fin s → ℤ, 1 ≤ height b →
      height b ≤ (T n : ℝ) ^ ((k:ℝ) - σ) →
      (T n : ℝ) ^ (-γ) ≤ box b * distance (form r b (stage T n)) :=
  perturbation_separation (one_lt_realBase A) hT ht
    (finite_estimates A hT ht (by omega) hk).2 hσ hg

theorem rational_type_one (hT : ∀ n, 0 < T n) (ht : SmallError (realBase A) T)
    (hs : 1 ≤ s) (hr : Function.Injective r) (h₀ : ∀ i, r i ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : Fin s → ℤ, b ≠ 0 →
      c ≤ distance (form r b (limit (realBase A) T)) * box b ^ (1+η) :=
  (rational_limit A hT ht (by omega) (withZero_injective hr h₀)).1.type_one hη

/-- The common exponent is sharp at every floor stage. -/
theorem floor_finite_sharp (hh : 2 ≤ h) (hk : MinGap e k) :
    let P := floors (realBase A)
    BoxEstimate P e ∧ FiniteEstimate P e k ∧
      ∀ n, ∃ J : Finset (Fin h), J.card = 2 ∧
        BoxRelation e (fun _ ↦ (k:ℝ)) J 1 (P n) (stage P n) := by
  have hA := one_lt_realBase A
  obtain ⟨hb, hf⟩ := finite_estimates A (floors_one hA) (floors_small_error hA) hh hk
  exact ⟨hb, hf, floor_common_boundary hA hk⟩

theorem floor_limit_estimates (hs : 2 ≤ s) (hr : Function.Injective r) :
    let t := limit (realBase A) (floors (realBase A))
    LimitEstimate t r ∧
    (∀ ε : ℝ, 0 < ε → ∃ H₀ : ℝ, ∀ x : Fin s → ℤ, H₀ ≤ height x →
      height x ^ (1 - (s:ℝ) - ε) ≤ |form r x t|) ∧
    IsLUB {w : ℝ | Attainable t r w} ((s:ℝ)-1) ∧
    Transcendental ℤ t ∧
    ∀ d : ℕ, 1 ≤ d → IsLUB {w : ℝ | PolynomialAttainable t d w} (d:ℝ) :=
  rational_limit A (floors_one (one_lt_realBase A)) (floors_small_error (one_lt_realBase A)) hs hr

theorem floor_box_counts (hs : 1 ≤ s) (hr : Function.Injective r) (h₀ : ∀ i, r i ≠ 0) :
    ∃ k, MinGap (withZero r) k ∧
      DiscrepancyEstimates (realBase A) (floors (realBase A)) r k :=
  rational_discrepancy A (floors_one (one_lt_realBase A))
    (floors_small_error (one_lt_realBase A)) hs hr h₀

end FloorProduct
