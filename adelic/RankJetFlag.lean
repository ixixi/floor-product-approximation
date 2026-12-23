module

public import RankShift
public import RankLifts

/-! A filtration by earlier zero coordinates in the space of low jets.
Its successive quotients retain the filtered ideal at the pivot. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Finset Module Submodule Geometry
open scoped Classical

variable {h d r s t b' : ℕ} {b : Fin h → ℕ} {p : Fin s → Fin h}

def jets (b : Fin h → ℕ) (t : ℕ) (v : Fin h → Polys d) (x : Low b d t) :=
  jet d (b x.1) t (v x.1) x.2

def proj (b : Fin h → ℕ) (d t : ℕ) (i : Fin h) :
    (Low b d t → ℚ) →ₗ[ℚ] (Labels d (b i) t → ℚ) where
  toFun x γ := x ⟨i,γ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def before (K : Submodule ℚ (Low b d t → ℚ)) (p : Fin s → Fin h) (j : ℕ) :=
  K ⊓ ⨅ i : Fin s, ⨅ _ : i.val < j, (proj b d t (p i)).ker

theorem mem_before (K : Submodule ℚ (Low b d t → ℚ)) (p : Fin s → Fin h) (j : ℕ)
    (x : Low b d t → ℚ) :
    x ∈ before K p j ↔ x ∈ K ∧ ∀ i : Fin s, i.val < j → proj b d t (p i) x = 0 := by
  simp only [before,Submodule.mem_inf,Submodule.mem_iInf,LinearMap.mem_ker]

def part (K : Submodule ℚ (Low b d t → ℚ)) (p : Fin s → Fin h) (j : Fin s) :=
  (before K p j.val).map (proj b d t (p j))

theorem parts_le (K : Submodule ℚ (Low b d t → ℚ)) (p : Fin s → Fin h) :
    ∑ j, (finrank ℚ (part K p j) : ℝ) ≤ finrank ℚ K := by
  let f := fun j ↦ (finrank ℚ (before K p j) : ℝ)
  have he (j : Fin s) : (finrank ℚ (part K p j) : ℝ) = f j.val - f (j.val+1) := by
    let U := before K p j.val
    let g := (proj b d t (p j)).comp U.subtype
    have hk : g.ker.map U.subtype = before K p (j.val+1) := by
      ext x
      rw [mem_before]
      constructor
      · rintro ⟨w,hw,rfl⟩
        obtain ⟨h₁,h₂⟩ := (mem_before K p j.val w.val).mp w.property
        refine ⟨h₁,fun i hi ↦ ?_⟩
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
        · rw [Fin.ext he]
          exact LinearMap.mem_ker.mp hw
        exact h₂ i hl
      · rintro ⟨h₁,h₂⟩
        have hu : x ∈ U := (mem_before K p j.val x).mpr ⟨h₁,fun i hi ↦ h₂ i (by omega)⟩
        exact ⟨⟨x,hu⟩,LinearMap.mem_ker.mpr (h₂ j (by omega)),rfl⟩
    have hr : g.range = part K p j := by
      rw [show g = (proj b d t (p j)).comp U.subtype by rfl,LinearMap.range_comp,
        range_subtype]
      rfl
    unfold f
    rw [← hr,← hk,finrank_map_subtype_eq,eq_sub_iff_add_eq,← Nat.cast_add,
      g.finrank_range_add_finrank_ker]
  rw [sum_congr rfl (fun j _ ↦ he j),
    Fin.sum_univ_eq_sum_range (fun j ↦ f j - f (j+1)) s,sum_range_sub']
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr
    (Submodule.finrank_mono (show before K p 0 ≤ K from inf_le_left)))

theorem lift_into_part {u : Fin r → Fin h → Functions d} {C m : ℕ} {j : Fin s}
    {K : Submodule ℚ (Low b d t → ℚ)}
    (hK : ∀ v, kills u v → (∀ i, deg (v i) ≤ m+C) → jets b t v ∈ K)
    {v : Fin h → Polys d} (hv : kills u v) (hc : ∀ i, deg (v i) ≤ C)
    (hz : ∀ i < j, v (p i) = 0) {x : Polys d} (hx : deg x ≤ m) :
    jet d (b (p j)) t (x * v (p j)) ∈ part K p j := by
  let w := fun i ↦ x * v i
  have hw : kills u w := by
    intro i
    simp only [w,map_mul,mul_assoc,← mul_sum,hv i,mul_zero]
  have hd (i) : deg (w i) ≤ m+C := by
    unfold w deg
    rw [map_mul]
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hx (hc i))
  refine ⟨jets b t w,(mem_before K p j.val _).mpr ⟨hK w hw hd,?_⟩,rfl⟩
  intro i hi
  change jet d (b (p i)) t (x * v (p i)) = 0
  rw [hz i hi,mul_zero,map_zero]

theorem image_dim {U : Submodule ℚ (Labels d b' t → ℚ)} {G : Polys d}
    (hg : G ≠ 0) {m : ℕ} (ht : ord G + b' + m ≤ t) :
    (finrank ℚ ↥(cut 1 m ⊓ U.comap ((jet d b' t).comp (LinearMap.mulLeft ℚ G))) : ℝ)
      ≤ finrank ℚ U := by
  let J := (jet d b' t).comp (LinearMap.mulLeft ℚ G)
  let W := cut 1 m ⊓ U.comap J
  let f := J.comp W.subtype
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    change f x = 0 at hx
    change x = 0
    apply Subtype.ext
    by_contra hn
    exact jet_mul_ne hg hn ((Nat.add_le_add_left x.property.1.2 _).trans ht) hx
  have hf : f.range ≤ U := by
    rintro _ ⟨x,rfl⟩
    exact x.property.2
  exact Nat.cast_le.mpr ((LinearMap.finrank_range_of_inj hi).symm.trans_le
    (Submodule.finrank_mono hf))

end FloorProduct.Rank
