module

public import Relations

/-! The comparison in Proposition 3.2 in terms of ranks of filtered
pieces of a quotient. Low finite weights and high real weights are
retained, even if some of the original columns vanish. -/
@[expose] public section
noncomputable section
namespace FloorProduct
open Filter Finset Module Submodule Real Height Topology
open FloorRigidity FloorRigidity.Adelic FloorRigidity.Filtration

section Threshold
variable {ι V : Type} [AddCommGroup V] [Module ℚ V] {v : ι → V}
  {B : Finset ι} {w : ι → ℝ}

theorem rank_at_threshold (hB : Minimizing v w B) (u : ℝ) :
    finrank ℚ (lowerSpan v w u) = (B.filter fun i ↦ w i ≤ u).card := by
  rw [← hB.toExtracted.finrank_span (filter_subset _ _)]
  have he := le_antisymm (hB.lowerSpan_le u)
    (span_mono (Set.image_mono (fun _ hi ↦ (mem_filter.mp hi).2)))
  rw [he]

private theorem cut_rank (hB : Minimizing v w B) (u : ℝ) (p : ι → Prop) [DecidablePred p]
    (hp : ∀ i, w i ≤ u ↔ p i) :
    finrank ℚ (span ℚ (v '' {i | p i})) = (B.filter p).card := by
  have hs : {i | p i} = {i | w i ≤ u} := Set.ext fun i ↦ (hp i).symm
  have hf : B.filter p = B.filter fun i ↦ w i ≤ u := filter_congr fun i _ ↦ (hp i).symm
  rw [hs, hf]
  exact rank_at_threshold hB u

private theorem basis_size (hB : Extracted v B) :
    finrank ℚ (span ℚ (Set.range v)) = B.card := by
  rw [← hB.spans, hB.finrank_span (Subset.refl B)]

theorem sum_thresholds (s : Finset ι) (d : ι → ℕ) (k : ℕ) (hd : ∀ i, d i ≤ k) :
    ∑ t ∈ range k, ((s.filter fun i ↦ t < d i).card : ℝ) =
      ∑ i ∈ s, (d i : ℝ) := by
  calc
    _ = ∑ t ∈ range k, ∑ i ∈ s, if t < d i then (1 : ℝ) else 0 := by
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun i _ ↦ ?_
      have he : ((range k).filter fun t ↦ t < d i) = range (d i) := by
        ext t
        simp only [mem_filter, mem_range]
        exact ⟨And.right, fun h ↦ ⟨h.trans_le (hd i), h⟩⟩
      rw [← Finset.sum_filter, he]
      simp

end Threshold

/-- Columns and local bounds at one polynomial cutoff. The natural weights
are the weights used before quotienting, including the top strip. -/
structure QuotientTest (A : Base) (F : Ultrafilter ℕ) (N₀ : ℝ) where
  ι : Type
  [finite : Fintype ι]
  x : ι → ℕ → ℚ
  y : ι → ℕ → ℚ
  d : ι → ℕ
  w : ι → ℕ
  k : ℕ
  hd : ∀ i, d i ≤ k
  hw : ∀ i, w i ≤ k
  scale : ℕ → ℝ
  grows : Tendsto scale F.toFilter atTop
  same : span ℚ (Set.range (columns F y)) = span ℚ (Set.range (columns F x))
  H : ℝ
  pos : 0 < H
  height : ∀ᶠ n in F.toFilter, ∀ i, logHeight₁ (x i n) ≤ H * scale n
  integral : ∀ᶠ n in F.toFilter, ∀ i, SIntegral A.primes (x i n)
  finiteBound : ∀ p ∈ A.primes, ∀ i, SlopeBound F scale (some p) (x i) (d i * A.slope (some p))
  realBound : ∀ i, SlopeBound F scale none (y i) ((N₀ - w i) * log ((A.a : ℝ) / A.b))

namespace QuotientTest

variable {A : Base} {F : Ultrafilter ℕ} {N₀ : ℝ} (Q : QuotientTest A F N₀)

def dim := finrank ℚ (span ℚ (Set.range (columns F Q.x)))

def low (t : ℕ) :=
  finrank ℚ (span ℚ (columns F Q.x '' {i | Q.d i ≤ t}))

def high (t : ℕ) :=
  finrank ℚ (span ℚ (columns F Q.y '' {i | t < Q.w i}))

def excess := ∑ t ∈ range Q.k, ((Q.high t : ℝ) + Q.low t - Q.dim)

theorem comparison : Q.excess ≤ Q.dim * N₀ := by
  let := Q.finite
  obtain ⟨B, hB⟩ := exists_minimizing (columns F Q.x) (fun i ↦ (Q.d i : ℝ))
  obtain ⟨C, hC⟩ := exists_minimizing (columns F Q.y) (fun i ↦ -(Q.w i : ℝ))
  have hb : Q.dim = B.card := basis_size hB.toExtracted
  have hc : Q.dim = C.card := by
    rw [dim, ← Q.same, basis_size hC.toExtracted]
  have hu : ∑ i ∈ C, (Q.w i : ℝ) ≤ C.card * N₀ + ∑ i ∈ B, (Q.d i : ℝ) :=
    retained_weight_bound A Q.grows hB.toExtracted hC.toExtracted Q.same Q.pos
      (Q.height.mono fun _ hn i _ ↦ hn i) (Q.integral.mono fun _ hn i _ ↦ hn i)
      (fun p hp i _ ↦ Q.finiteBound p hp i) (fun i _ ↦ Q.realBound i)
  have hlo (t : ℕ) : Q.low t + (B.filter fun i ↦ t < Q.d i).card = Q.dim := by
    have he : Q.low t = (B.filter fun i ↦ Q.d i ≤ t).card := by
      exact cut_rank hB t (fun i ↦ Q.d i ≤ t) (fun i ↦ Nat.cast_le)
    rw [hb, he]
    simpa using card_filter_add_card_filter_not (s := B) (fun i ↦ Q.d i ≤ t)
  have hhi (t : ℕ) : Q.high t = (C.filter fun i ↦ t < Q.w i).card := by
    refine cut_rank hC (-((t+1 : ℕ) : ℝ)) (fun i ↦ t < Q.w i) (fun i ↦ ?_)
    rw [neg_le_neg_iff, Nat.cast_le, Nat.succ_le_iff]
  have he : Q.excess = (∑ i ∈ C, (Q.w i : ℝ)) - ∑ i ∈ B, (Q.d i : ℝ) := by
    rw [excess, ← sum_thresholds C _ Q.k Q.hw, ← sum_thresholds B _ Q.k Q.hd, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hhi, ← hlo, Nat.cast_add]
    ring
  rw [he, hc]
  linarith

end QuotientTest

end FloorProduct
