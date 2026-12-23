module

public import RankGcd
public import RankDegree
public import RankElimination

/-! The finite-place projection bound with the exact degree of
the primitive array of the orthogonal space. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module FloorRigidity Geometry
open scoped Classical

variable {h d : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ}

theorem finite_projection (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T) (z : ℕ → Fin h → ℤ) (d : ℕ) :
    let V := orthogonalSpace A hF hT ht z d
    ∃ a : Fin (h - finrank (Functions d) V) → ℕ,
      arrayDegree V = ∑ j, (a j : ℝ) ∧
      ∀ t, (finrank ℚ (finiteMap A F T z d t).ker : ℝ) ≤ ∑ j, count d t (a j) := by
  let V := orthogonalSpace A hF hT ht z d
  obtain ⟨p,G,hG,hdeg,hp⟩ := pivot_factors V
  let a := fun j ↦ (arc (G j)).natDegree
  refine ⟨a,hdeg,?_⟩
  have hdiv : PivotMultiples A F T z p a G := by
    intro t x hx j hz
    have ho := hp (fromList x) (fun _ hv ↦ orthogonality hF hT ht hx hv)
    exact multiple_mem (hG j) (ho.2 j hz) (degree_list x _)
  exact finite_kernel_bound hdiv (fun g hg ↦ (hp g (fun _ ↦ orthogonality hF hT ht hg)).1)

end FloorProduct.Rank
