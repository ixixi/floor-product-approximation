module

public import Plucker

/-! The common factor of the exterior product. Present the stacked
space by pairs (x,y), where x is in V and y equals the connection on
x modulo V. Lift a basis of the upper space into this presentation
and add the lower space in the left coordinates. The very same
transition matrix works before and after applying the shear. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Module Matrix Finset

variable {K : Type} [Field K] {h : ℕ}
  (D : Connection K (Fin h → K)) (V : Submodule K (Fin h → K))

abbrev leftRows (i : Fin (finrank K V) ⊕ Fin (finrank K V)) : Fin h → K :=
  Sum.elim (rows V) (fun _ ↦ 0) i

abbrev rightRows (i : Fin (finrank K V) ⊕ Fin (finrank K V)) : Fin h → K :=
  Sum.elim (fun j ↦ D.act (rows V j)) (rows V) i

theorem pair_expansion {x y : Fin h → K} (hx : x ∈ V) (hy : y - D.act x ∈ V) :
    ∃ c : Fin (finrank K V) ⊕ Fin (finrank K V) → K,
      (∑ i, c i • leftRows V i) = x ∧ (∑ i, c i • rightRows D V i) = y := by
  let b := finBasis K V
  let a := fun i ↦ b.repr (⟨x,hx⟩ : V) i
  let z := ∑ i, a i • D.act (rows V i)
  have he : ∑ i, a i • b i = (⟨x,hx⟩ : V) := b.sum_repr _
  have hz : y - z ∈ V := by
    have hh := congrArg (D.obstruction V) he
    rw [map_sum] at hh
    simp only [map_smul] at hh
    have he' : V.mkQ z = V.mkQ (D.act x) := by
      rw [show z = _ from rfl, map_sum]
      simp only [map_smul]
      exact hh
    have hm : V.mkQ (y - D.act x) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hy
    rw [map_sub] at hm
    apply (Submodule.Quotient.mk_eq_zero V).mp
    change V.mkQ _ = 0
    rw [map_sub, he']
    exact hm
  let d := fun i ↦ b.repr (⟨y-z,hz⟩ : V) i
  have hd : ∑ i, d i • b i = (⟨y-z,hz⟩ : V) := b.sum_repr _
  refine ⟨Sum.elim a d, ?_, ?_⟩
  · simpa [Fintype.sum_sum_type, leftRows, rows, b, Submodule.coe_sum] using
      congrArg Subtype.val he
  · have hd' : ∑ i, d i • rows V i = y - z := by
      simpa only [b, rows, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
        congrArg Subtype.val hd
    simp only [Fintype.sum_sum_type, rightRows, Sum.elim_inl, Sum.elim_inr, hd']
    exact add_sub_cancel _ _

theorem stack_equiv :
    Nonempty ((Fin (finrank K (D.lower V)) ⊕ Fin (finrank K (D.upper V))) ≃
      (Fin (finrank K V) ⊕ Fin (finrank K V))) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_sum, Fintype.card_fin, D.dim_upper]
  have h := D.dim_lower V
  omega


abbrev Face := Fin (finrank K (D.lower V)) ⊕ Fin (finrank K (D.upper V))
abbrev Pair := Fin (finrank K V) ⊕ Fin (finrank K V)

def combined (σ : Face D V ≃ Pair V) (a : Fin (finrank K (D.lower V)) → Fin h)
    (b : Fin (finrank K (D.upper V)) → Fin h) (i : Pair V) :=
  Sum.map a b (σ.symm i)

theorem adapted (σ : Face D V ≃ Pair V) :
    ∃ (x : Fin (finrank K (D.upper V)) → Fin h → K)
      (A : Matrix (Face D V) (Face D V) K),
    (∀ i, (∑ j, A i j • leftRows V (σ j)) = Sum.elim (rows (D.lower V)) x i) ∧
    (∀ i, (∑ j, A i j • rightRows D V (σ j)) =
      Sum.elim (fun _ ↦ 0) (rows (D.upper V)) i) := by
  have hu (i) := (D.mem_upper V (rows (D.upper V) i)).mp
    (finBasis K (D.upper V) i).property
  choose x hx hy using hu
  have he (i : Face D V) : ∃ c : Pair V → K,
      (∑ j, c j • leftRows V j) = Sum.elim (rows (D.lower V)) x i ∧
      (∑ j, c j • rightRows D V j) = Sum.elim (fun _ ↦ 0) (rows (D.upper V)) i := by
    cases i with
    | inl k =>
      have h := (D.mem_lower V (rows (D.lower V) k)).mp
        (finBasis K (D.lower V) k).property
      exact pair_expansion D V h.1 (by simpa using V.neg_mem h.2)
    | inr k => exact pair_expansion D V (hx k) (hy k)
  choose c hc hd using he
  refine ⟨x, Matrix.of fun i j ↦ c i (σ j), ?_, ?_⟩
  · intro i
    exact (Equiv.sum_comp σ (fun j ↦ c i j • leftRows V j)).trans (hc i)
  · intro i
    exact (Equiv.sum_comp σ (fun j ↦ c i j • rightRows D V j)).trans (hd i)

abbrev EndMap (K : Type) [Field K] (h : ℕ) := Module.End K (Fin h → K)

def pairSelected (σ : Face D V ≃ Pair V) (T : EndMap K h)
    (a : Fin (finrank K (D.lower V)) → Fin h)
    (b : Fin (finrank K (D.upper V)) → Fin h) :=
  (stacked (fun i ↦ T (rows V i)) (fun i ↦ T (D.act (rows V i)))
    (combined D V σ a b)).submatrix σ σ

private theorem pair_left (σ : Face D V ≃ Pair V) (T : EndMap K h) (a b)
    (i : Face D V) (j : Fin (finrank K (D.lower V))) :
    pairSelected D V σ T a b i (.inl j) = T (leftRows V (σ i)) (a j) := by
  cases he : σ i <;> simp [pairSelected, stacked, combined, leftRows, he]

private theorem pair_right (σ : Face D V ≃ Pair V) (T : EndMap K h) (a b)
    (i : Face D V) (j : Fin (finrank K (D.upper V))) :
    pairSelected D V σ T a b i (.inr j) = T (rightRows D V (σ i)) (b j) := by
  cases he : σ i <;> simp [pairSelected, stacked, combined, rightRows, he]

theorem pair_factor (σ : Face D V ≃ Pair V) :
    ∃ B : K, B ≠ 0 ∧ ∀ (T : EndMap K h) a b,
    B * (stacked (fun i ↦ T (rows V i)) (fun i ↦ T (D.act (rows V i)))
        (combined D V σ a b)).det =
      minor (fun i ↦ T (rows (D.lower V) i)) a *
      minor (fun i ↦ T (rows (D.upper V) i)) b := by
  obtain ⟨x, A, hl, hr⟩ := adapted D V σ
  have he (T : EndMap K h) (a b) : A * pairSelected D V σ T a b =
      Matrix.fromBlocks (selected (fun i ↦ T (rows (D.lower V) i)) a)
        0 (Matrix.of fun i j ↦ T (x i) (a j))
        (selected (fun i ↦ T (rows (D.upper V) i)) b) := by
    ext i j
    rw [Matrix.mul_apply]
    cases j with
    | inl k =>
      simp only [pair_left]
      have hh := congrArg (fun f ↦ T f (a k)) (hl i)
      cases i <;> simpa [map_sum, Finset.sum_apply, selected] using hh
    | inr k =>
      simp only [pair_right]
      have hh := congrArg (fun f ↦ T f (b k)) (hr i)
      cases i <;> simpa [map_sum, Finset.sum_apply, selected] using hh
  have hd (T : EndMap K h) (a b) := congrArg Matrix.det (he T a b)
  simp only [det_mul, pairSelected, det_submatrix_equiv_self, det_fromBlocks_zero₁₂] at hd
  refine ⟨A.det, ?_, hd⟩
  obtain ⟨a, ha⟩ := exists_minor (rows_independent (D.lower V))
  obtain ⟨b, hb⟩ := exists_minor (rows_independent (D.upper V))
  intro he'
  have h' := hd LinearMap.id a b
  rw [he', zero_mul] at h'
  exact mul_ne_zero ha hb h'.symm

end FloorProduct.Geometry
