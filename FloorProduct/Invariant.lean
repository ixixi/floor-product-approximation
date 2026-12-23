module

public import FloorProduct.Region
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Column bases in the invariant case of Proposition 4.1. -/
@[expose] public section
noncomputable section
open Finset Submodule
namespace FloorProduct

variable {h : ℕ} {e : Fin h → ℤ} {c : Fin h → ℝ} {i₀ : Fin h} {Q : ℝ}

/-- The inequalities on the shifted costs, with a prescribed deletion when
the distinguished index occurs. This formulation does not need a sentinel cost. -/
def BlockCosts (e : Fin h → ℤ) (c : Fin h → ℝ) (i₀ : Fin h) (Q : ℝ) : Prop :=
  ∀ J : Finset (Fin h), 2 ≤ J.card →
    ∃ i ∈ J, (i₀ ∈ J → i = i₀) ∧ ∃ a ∈ J, ∃ b ∈ J,
      ∑ l ∈ J.erase i, c l ≤ Q * ((e b : ℝ) - e a)

variable {V : Type*} [AddCommGroup V] [Module ℚ V]
  {v : Fin h → V} {S I J : Finset (Fin h)}

/-- Indices of a basis for the span of the columns indexed by S. -/
def ColumnBasis (v : Fin h → V) (S I : Finset (Fin h)) : Prop :=
  I ⊆ S ∧ LinearIndepOn ℚ v (I : Set (Fin h)) ∧
    span ℚ (v '' (I : Set (Fin h))) = span ℚ (v '' (S : Set (Fin h)))

private theorem circuit (hS : S.Nonempty) (hz : ∑ i ∈ S, v i = 0) :
    ∃ J ⊆ S, J.Nonempty ∧ ∀ i ∈ J, ColumnBasis v J (J.erase i) := by
  classical
  let D := S.powerset.filter (fun K : Finset (Fin h) ↦ ¬LinearIndepOn ℚ v (K : Set (Fin h)))
  have hD : S ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), ?_⟩
    intro hi
    obtain ⟨i, hiS⟩ := hS
    have := linearIndepOn_iff'.mp hi S (fun _ ↦ (1 : ℚ)) (by rfl)
      (by simpa using hz) i hiS
    exact one_ne_zero this
  obtain ⟨J, hJ, hm⟩ := D.exists_min_image Finset.card ⟨S, hD⟩
  obtain ⟨hs, hd⟩ := mem_filter.mp hJ
  have hn : J.Nonempty := by
    by_contra! he
    simp [he] at hd
  refine ⟨J, mem_powerset.mp hs, hn, ?_⟩
  intro i hi
  have hI : LinearIndepOn ℚ v (↑(J.erase i) : Set (Fin h)) := by
    by_contra hh
    exact (card_erase_lt_of_mem hi).not_ge (hm _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hs)), hh⟩))
  have he : insert i (↑(J.erase i) : Set (Fin h)) = (J : Set (Fin h)) := by
    rw [← coe_insert, insert_erase hi]
  have hv : v i ∈ span ℚ (v '' (↑(J.erase i) : Set (Fin h))) := by
    by_contra h
    exact hd (he ▸ hI.insert h)
  refine ⟨erase_subset _ _, hI, ?_⟩
  conv_rhs => rw [← he, Set.image_insert_eq, span_insert_eq_span hv]

private theorem lift_basis {B : Finset (Fin h)} (hJ : J ⊆ S) (hI : ColumnBasis v J I)
    (hB : ColumnBasis ((span ℚ (v '' (J : Set (Fin h)))).mkQ ∘ v) (S \ J) B) :
    ColumnBasis v S (I ∪ B) := by
  refine ⟨union_subset (hI.1.trans hJ) (hB.1.trans sdiff_subset), ?_, ?_⟩
  · rw [coe_union]
    apply hI.2.1.union_of_quotient
    rw [hI.2.2]
    exact hB.2.1
  · have hm := hB.2.2
    have hcomp (A : Finset (Fin h)) :
        span ℚ (((span ℚ (v '' (J : Set (Fin h)))).mkQ ∘ v) '' (A : Set (Fin h))) =
          map (span ℚ (v '' (J : Set (Fin h)))).mkQ (span ℚ (v '' (A : Set (Fin h)))) := by
      rw [map_span, Set.image_image]
      rfl
    rw [hcomp, hcomp] at hm
    apply_fun comap (span ℚ (v '' (J : Set (Fin h)))).mkQ at hm
    rw [comap_map_mkQ, comap_map_mkQ] at hm
    rw [coe_union, Set.image_union, span_union, hI.2.2, hm,
      ← span_union, ← Set.image_union, ← coe_union, union_sdiff_of_subset hJ]

/-- Simultaneous choices of a low-cost basis omitting i₀ and two bases that
witness an exponent spread paying for it. Zero columns are permitted. -/
theorem invariant_bases (hc : BlockCosts e c i₀ Q) (hz : ∑ i ∈ S, v i = 0) :
    ∃ B U W, ColumnBasis v S B ∧ ColumnBasis v S U ∧ ColumnBasis v S W ∧
      i₀ ∉ B ∧ ∑ i ∈ B, c i ≤ Q * ((∑ i ∈ U, (e i : ℝ)) - ∑ i ∈ W, (e i : ℝ)) := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he | hS
    · subst S
      exact ⟨∅, ∅, ∅, by simp [ColumnBasis]⟩
    obtain ⟨J, hJ, hne, hb⟩ := circuit hS hz
    let p := span ℚ (v '' (J : Set (Fin h)))
    have hp : ∑ i ∈ S \ J, (p.mkQ ∘ v) i = 0 := by
      rw [Function.comp_def, ← map_sum, eq_sub_of_add_eq (sum_sdiff (f := v) hJ),
        hz, zero_sub, map_neg, neg_eq_zero, mkQ_apply, Quotient.mk_eq_zero]
      exact p.sum_mem fun i hi ↦ subset_span ⟨i, hi, rfl⟩
    obtain ⟨B, U, W, hB, hU, hW, hi, hcost⟩ := ih _ (sdiff_ssubset hJ hne) hp
    have hd {A : Finset (Fin h)} (ha : A ⊆ S \ J) (i : Fin h) : Disjoint (J.erase i) A :=
      disjoint_left.mpr fun _ hx hy ↦ (mem_sdiff.mp (ha hy)).2 (mem_of_mem_erase hx)
    have hblock : ∃ i ∈ J, (i₀ ∈ J → i = i₀) ∧ ∃ a ∈ J, ∃ b ∈ J,
        ∑ l ∈ J.erase i, c l ≤ Q * ((e b : ℝ) - e a) := by
      by_cases h2 : 2 ≤ J.card
      · exact hc J h2
      obtain ⟨i, hi⟩ := card_eq_one.mp (show J.card = 1 by have := card_pos.mpr hne; omega)
      subst J
      exact ⟨i, by simp, by simp [eq_comm], i, by simp, i, by simp, by simp⟩
    obtain ⟨i, hij, hi₀, a, ha, b, hbj, hblock⟩ := hblock
    refine ⟨_, _, _, lift_basis hJ (hb i hij) hB, lift_basis hJ (hb a ha) hU,
      lift_basis hJ (hb b hbj) hW, ?_, ?_⟩
    · intro hh
      obtain h | h := mem_union.mp hh
      · exact (mem_erase.mp h).1 (hi₀ (mem_erase.mp h).2).symm
      exact hi h
    · rw [sum_union (hd hB.1 i), sum_union (hd hU.1 a), sum_union (hd hW.1 b),
        sum_erase_eq_sub ha, sum_erase_eq_sub hbj]
      linarith

end FloorProduct
