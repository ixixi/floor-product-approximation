module

public import RankLifts
public import RankCleared
public import RankIdeal
public import RankTest
public import Normalized

/-! Choose the real pivot by the minimum shifted order. The complementary
columns carry exactly the residual shift after subtracting the pivot weights. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Module Finset Geometry
open scoped Classical

theorem optimal_pivot {h L J : ℕ} (e : Profile h) (c : Fin h → ℤ) (i₀ : Fin h) (hc : ∀ i, c i ≤ (J:ℤ))
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) :
    let r := finrank (Functions (L+1)) V
    let s := h-r
    ∃ (p : Fin s → Fin h) (G : Fin s → Polys (L+1)), (∀ j, G j ≠ 0) ∧
      (∑ j, ((ord (G j) + bonus c J (p j) : ℕ) : ℝ)) ≤
        (∑ i,(bonus c J i:ℝ)) - (r:ℝ)*J + (system e L i₀).weight (fun i ↦ (c i:ℝ)) V ∧
      ∀ j, ∃ (f : available r p (j.val+1) → Polys (L+1))
        (v : available r p (j.val+1) → Fin h → Polys (L+1)),
        (∀ w, (∀ b, w ∣ f b) → IsUnit w) ∧ ∀ b, kills (realRows e i₀ L V) (v b) ∧
          v b (p j) = G j * f b ∧ ∀ i < j, v b (p i) = 0 := by
  let r := finrank (Functions (L+1)) V
  let s := h-r
  obtain ⟨a,ha,hmin⟩ := order_minimum e i₀ L V (fun i ↦ (c i:ℝ))
  have hn := (mem_words e i₀ L V a).mp ha
  have hi := minor_injective (right_ne_zero_of_mul hn)
  have hcard : (labels a)ᶜ.card = s := by
    rw [card_compl,labels,card_image_of_injective _ hi,
      card_univ,Fintype.card_fin,Fintype.card_fin]
  let E := (Finset.equivFinOfCardEq hcard).symm
  let p := fun j ↦ (E j).val
  have hp : Function.Injective p := Subtype.val_injective.comp E.injective
  have hm (i k) : a k ≠ p i :=
    fun h ↦ mem_compl.mp (E i).property (mem_image.mpr ⟨k,mem_univ _,h⟩)
  obtain ⟨q,hq⟩ := cleared_array e i₀ L V
  have hqa := mt (hq a).2.1.mp hn
  obtain ⟨G,hG,hord,hl⟩ := lift_factors (fun b ↦ (hq b).1) hp hqa hm
  refine ⟨p,G,hG,?_,hl⟩
  have sumP : ∑ i, (bonus c J (p i) : ℝ) = ∑ i ∈ (labels a)ᶜ, (bonus c J i : ℝ) := by
    rw [← Finset.sum_attach (labels a)ᶜ]
    exact Equiv.sum_comp E (fun i ↦ (bonus c J i.val : ℝ))
  have sumA : ∑ i ∈ labels a, (bonus c J i : ℝ) = (r:ℝ) * J - ∑ k, (c (a k):ℝ) := by
    have hb (i) : (bonus c J i : ℝ) = (J:ℝ) - c i := by
      unfold bonus
      rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg (sub_nonneg.mpr (hc i))]
      push_cast
      rfl
    rw [labels, sum_image hi.injOn]
    simp [hb, sum_sub_distrib, r]
  have ht := sum_add_sum_compl (labels a) (fun i ↦ (bonus c J i : ℝ))
  rw [← sumP,sumA] at ht
  simp only [Nat.cast_add, sum_add_distrib, hmin]
  rw [(hq a).2.2 hqa] at hord
  change (∑ i, polyOrder (G i)) + _ ≤ _
  linarith

end FloorProduct.Rank
