module

public import RankJetFlag
public import RankIdealBound

/-! Real projections. Each pivot contributes all but a codimension-two
error in a shifted simplex. The degree allowance for all lifts is fixed
before the upper cutoff tends to infinity. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Finset Module Submodule
open scoped Classical

variable {h r s L : ℕ} {b : Fin h → ℕ} {p : Fin s → Fin h}
    {u : Fin r → Fin h → Functions (L+1)}

theorem part_bound {ι : Type} [Fintype ι] (hL : 1 ≤ L) (b : Fin h → ℕ)
    {G : Polys (L+1)} (hg : G ≠ 0) {j : Fin s}
    {f : ι → Polys (L+1)} {v : ι → Fin h → Polys (L+1)}
    (hf : ∀ w, (∀ i, w ∣ f i) → IsUnit w)
    (hv : ∀ i, kills u (v i) ∧ v i (p j) = G * f i ∧ ∀ l < j, v i (p l) = 0) :
    ∃ (C : ℕ) (H : ℝ), 0 ≤ H ∧ ∀ N, ∀ t ≤ N, ∀ K : Submodule ℚ (Low b (L+1) t → ℚ),
      (∀ w, kills u w → (∀ i, deg (w i) ≤ N+C) → jets b t w ∈ K) →
      count (L+1) t (ord G + b (p j)) ≤ (finrank ℚ (part K p j) : ℝ) + H * ((N:ℝ)+1)^(L-1) := by
  obtain ⟨H,hH,he⟩ := ideal_bound hL f hf
  let C := univ.sup fun i ↦ univ.sup fun l ↦ deg (v i l)
  have hc (i l) : deg (v i l) ≤ C :=
    (le_sup (f := fun k ↦ deg (v i k)) (mem_univ l)).trans
      (le_sup (f := fun k ↦ univ.sup fun m ↦ deg (v k m)) (mem_univ i))
  refine ⟨C,H,hH,?_⟩
  intro N t ht K hK
  let a := ord G + b (p j)
  by_cases ha : a ≤ t
  · let m := t-a
    have hm : m ≤ N := (Nat.sub_le _ _).trans ht
    let J := (jet (L+1) (b (p j)) t).comp (LinearMap.mulLeft ℚ G)
    let U := cut 1 m ⊓ (part K p j).comap J
    have hU : Module.Finite ℚ U := finiteDimensional_of_le (show U ≤ cut 1 m from inf_le_left)
    have hd : ∀ i, cut (f i) m ≤ U := by
      intro i y hy
      refine ⟨⟨one_dvd _,hy.2⟩,?_⟩
      change jet (L+1) (b (p j)) t (G*y) ∈ part K p j
      by_cases hn : y = 0
      · rw [hn,mul_zero,map_zero]
        exact zero_mem _
      obtain ⟨x,hx⟩ := hy.1
      have hdx : deg x ≤ N :=
        (deg_le_of_dvd hn (by rw [hx]; exact dvd_mul_left _ _)).trans (hy.2.trans hm)
      rw [hx,← mul_assoc,mul_comm _ x,← (hv i).2.1]
      exact lift_into_part hK (hv i).1 (hc i) (hv i).2.2 hdx
    have hw := he m U hU hd
    have hs : (finrank ℚ U : ℝ) ≤ finrank ℚ (part K p j) :=
      image_dim hg (Nat.add_sub_of_le ha).le
    have h0 : count (L+1) t (ord G + b (p j)) = count (L+1) m 0 := by
      rw [count,ite_eq_left ha,count_zero]
    rw [h0]
    exact hw.trans (add_le_add hs (by gcongr))
  rw [count,ite_eq_right ha]
  positivity

theorem all_parts (hL : 1 ≤ L) (b : Fin h → ℕ)
    {G : Fin s → Polys (L+1)} (hg : ∀ j, G j ≠ 0)
    (hl : ∀ j, ∃ (f : available r p (j.val+1) → Polys (L+1))
      (v : available r p (j.val+1) → Fin h → Polys (L+1)),
      (∀ w, (∀ i, w ∣ f i) → IsUnit w) ∧
      ∀ i, kills u (v i) ∧ v i (p j) = G j * f i ∧ ∀ l < j, v i (p l) = 0) :
    ∃ (C : ℕ) (H : ℝ), 0 ≤ H ∧ ∀ N, ∀ t ≤ N, ∀ K : Submodule ℚ (Low b (L+1) t → ℚ),
      (∀ w, kills u w → (∀ i, deg (w i) ≤ N+C) → jets b t w ∈ K) →
      ∑ j, count (L+1) t (ord (G j) + b (p j)) ≤ (finrank ℚ K : ℝ) + H * ((N:ℝ)+1)^(L-1) := by
  choose f v hv using hl
  have hb (j) := part_bound hL b (hg j) (hv j).1 (hv j).2
  choose C H h using hb
  refine ⟨univ.sup C,∑ j, H j,sum_nonneg (fun j _ ↦ (h j).1),?_⟩
  intro N t ht K hK
  have hm (j) := (h j).2 N t ht K fun w hw hd ↦ hK w hw fun i ↦
    (hd i).trans (Nat.add_le_add_left (le_sup (f := C) (mem_univ j)) _)
  have hs := sum_le_sum (s := univ) (fun j _ ↦ hm j)
  rw [sum_add_distrib,← sum_mul] at hs
  exact hs.trans (add_le_add_left (parts_le K p) _)

end FloorProduct.Rank
