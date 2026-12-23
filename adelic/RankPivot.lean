module

public import MonomialOrder

/-! Complementary pivot identities. Orthogonality to the actual
function-field space gives a Laplace relation on its primitive array. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Finset Module Matrix FloorRigidity Geometry Filter
open scoped Classical

variable {h d s : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ}

theorem orthogonality (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T)
    {g : Fin h → Polys d} (hg : polynomialRelation A T F z g)
    {v : Fin h → Functions d} (hv : v ∈ orthogonalSpace A hF hT ht z d) :
    ∑ i, inc (g i) * v i = 0 := by
  obtain ⟨l,hl,rfl⟩ := hv
  let b := Pi.basisFun (Functions d) (Fin h)
  have h0 : l (vectorCast g) = 0 :=
    (Submodule.mem_dualAnnihilator l).mp hl _ ((mem_relations A hF hT ht z g).mpr hg)
  rw [← b.sum_equivFun (vectorCast g),map_sum] at h0
  change ∑ i, inc (g i) * b.dualBasis.equivFun l i = 0
  simp only [Module.Basis.dualBasis_equivFun]
  simp only [map_smul,smul_eq_mul] at h0
  simpa [b,vectorCast,inc] using h0

variable (V : Submodule (Functions d) (Fin h → Functions d))
  {g : Fin h → Polys d}

theorem pivot_sum (hg : ∀ v ∈ V, ∑ i, inc (g i) * v i = 0)
    (a : Fin (finrank (Functions d) V) → Fin h) (k : Fin (finrank (Functions d) V)) :
    ∑ j, g j * primitive V (Function.update a k j) = 0 := by
  let M := selected (rows V) a
  let u := fun j i ↦ rows V i j
  have det (S : Finset (Fin h)) :
      (M.updateCol k (∑ j ∈ S, inc (g j) • u j)).det =
        ∑ j ∈ S, inc (g j) * minor (rows V) (Function.update a k j) := by
    induction S using Finset.induction_on with
    | empty =>
      rw [sum_empty,sum_empty]
      simpa using M.det_updateCol_smul k 0 0
    | @insert j S hj ih =>
      rw [sum_insert hj,sum_insert hj,det_updateCol_add,det_updateCol_smul,ih]
      have he : M.updateCol k (u j) = selected (rows V) (Function.update a k j) := by
        ext i l
        rw [updateCol_apply]
        by_cases hl : l = k
        · subst l
          simp [M,u,selected]
        · simp [M,selected,hl]
      rw [he,minor]
  have hu : ∑ j, inc (g j) • u j = 0 := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,u]
    exact hg _ (finBasis _ V i).property
  apply (IsFractionRing.to_map_eq_zero_iff (K := Functions d)).mp
  change inc _ = 0
  rw [map_sum]
  simp only [map_mul,primitive_eq,← mul_assoc]
  have hn : ∑ j, inc (g j) * normalizer V * minor (rows V) (Function.update a k j) =
      normalizer V * (M.updateCol k (∑ j, inc (g j) • u j)).det := by
    rw [det,mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [hn,hu,show (M.updateCol k 0).det = 0 by simpa using M.det_updateCol_smul k 0 0,mul_zero]

theorem primitive_injective {a : Fin (finrank (Functions d) V) → Fin h}
    (ha : primitive V a ≠ 0) : Function.Injective a := by
  apply minor_injective (u := rows V)
  intro h
  have he := primitive_eq V a
  rw [h,mul_zero] at he
  exact inc_ne ha he

theorem complementary_zero {a : Fin (finrank (Functions d) V) → Fin h}
    (ha : primitive V a ≠ 0) (hg : ∀ v ∈ V, ∑ i, inc (g i) * v i = 0)
    (hz : ∀ j, j ∉ labels a → g j = 0) : g = 0 := by
  funext i
  by_cases hi : i ∈ labels a
  · obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    have he := pivot_sum V hg a k
    rw [sum_eq_single_of_mem (a k) (mem_univ _),Function.update_eq_self] at he
    · exact (mul_eq_zero.mp he).resolve_right ha
    intro j _ hj
    by_cases hj' : j ∈ labels a
    · obtain ⟨l,_,rfl⟩ := mem_image.mp hj'
      have h : primitive V (Function.update a k (a l)) = 0 := by
        by_contra hn
        have hl : l ≠ k := fun h ↦ hj (congrArg a h)
        exact hl (primitive_injective V hn (by simp [hl]))
      rw [h,mul_zero]
    rw [hz j hj',zero_mul]
  exact hz i hi

theorem primitive_divides {a b : Fin (finrank (Functions d) V) → Fin h}
    (_ha : primitive V a ≠ 0) (hb : labels b ⊆ labels a) :
    primitive V a ∣ primitive V b := by
  by_cases hn : primitive V b = 0
  · rw [hn]
    exact dvd_zero _
  have hx (i) : ∃ j, a j = b i := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (hb (mem_image.mpr ⟨i,mem_univ _,rfl⟩))
    exact ⟨j,hj⟩
  choose f hf using hx
  have hi : Function.Injective f := fun i j hij ↦
    primitive_injective V hn (by rw [← hf,← hf,hij])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have he : selected (rows V) b = (selected (rows V) a).submatrix id σ := by
    ext i j
    exact congrArg (rows V i) (hf j).symm
  refine ⟨(Equiv.Perm.sign σ : ℤ),?_⟩
  apply IsFractionRing.injective (Polys d) (Functions d)
  change inc _ = inc (_ * _)
  rw [map_mul,primitive_eq,primitive_eq,minor,he,det_permute',minor,map_intCast]
  ring

end FloorProduct.Rank
