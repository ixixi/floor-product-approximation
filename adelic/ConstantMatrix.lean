module

public import Euler

/-! Invariant spaces give a constant matrix after multiplication by
the diagonal Laurent monomials and normalization on a pivot. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Finset Module Matrix MinorSystem

variable {K : Type} [Field K] {h L r : ℕ}

theorem zero_of_pivot {V : Submodule K (Fin h → K)}
    {a : Fin (finrank K V) → Fin h} (ha : minor (rows V) a ≠ 0)
    {u : Fin h → K} (hu : u ∈ V) (hz : ∀ i, u (a i) = 0) : u = 0 := by
  let c := fun i ↦ (finBasis K V).repr (⟨u, hu⟩ : V) i
  have he : ∑ i, c i • rows V i = u := by
    simpa only [c, rows, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg Subtype.val ((finBasis K V).sum_repr ⟨u, hu⟩)
  have hm : IsUnit (selected (rows V) a) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ha)
  have hc : c = 0 := by
    apply (Matrix.vecMul_injective_iff_isUnit.mpr hm)
    funext j
    have h := congrFun he (a j)
    simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, selected, hz] using h
  rw [hc] at he
  simpa using he.symm

theorem weighted_minor (u : Fin r → Fin h → K) (d : Fin h → K) (a : Fin r → Fin h) :
    minor (fun i t ↦ d t * u i t) a = (∏ i, d (a i)) * minor u a :=
  Matrix.det_mul_row (fun i ↦ d (a i)) (selected u a)

theorem constant_matrix (e : Profile h) (L : ℕ)
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))
    (hs : ∀ j, Stable (connection e L j) V) :
    let r := finrank (Functions (L+1)) V
    ∃ (S : Matrix (Fin r) (Fin r) (Functions (L+1))) (v : Fin h → Fin r → ℚ),
      S.det ≠ 0 ∧ ∀ i t, scalar (L+1) (v t i) =
        multiplier e L t * ∑ k, S i k * rows V k t := by
  let r := finrank (Functions (L+1)) V
  obtain ⟨a, ha⟩ := exists_minor (rows_independent V)
  let B := selected (fun i t ↦ multiplier e L t * rows V i t) a
  have hb : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    change minor (fun i t ↦ multiplier e L t * rows V i t) a ≠ 0
    rw [weighted_minor]
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ ↦ multiplier_ne _ _ _) ha
  let S := B⁻¹
  let w := fun i ↦ ∑ k, S i k • rows V k
  have hw (i) : w i ∈ V := V.sum_mem fun k _ ↦ V.smul_mem _ (finBasis _ V k).property
  have hp (i t) : multiplier e L (a t) * w i (a t) =
      (if i = t then 1 else 0) := by
    have he := congrArg (fun A ↦ A i t) (B.nonsing_inv_mul hb)
    simp only [Matrix.mul_apply, Matrix.one_apply] at he
    rw [← he]
    simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum, B, selected, of_apply, S]
    exact sum_congr rfl fun _ _ ↦ by ring
  have hc (i t) : ∃ b, multiplier e L t * w i t = scalar (L+1) b := by
    apply constant_field
    intro j
    have hz : (connection e L j).act (w i) = 0 := by
      refine zero_of_pivot ha (hs j _ (hw i)) ?_
      intro k
      apply mul_left_cancel₀ (multiplier_ne e L (a k))
      rw [← logDeriv_multiplier, hp, mul_zero]
      split
      · exact logDeriv_one j
      · exact logDeriv_zero j
    rw [logDeriv_multiplier, hz, Pi.zero_apply, mul_zero]
  choose v hv using hc
  refine ⟨S, fun t i ↦ v i t, ?_, fun i t ↦ ?_⟩
  · have h := B.det_nonsing_inv_mul_det hb
    exact left_ne_zero_of_mul (h.symm ▸ one_ne_zero)
  · rw [← hv]
    simp [w, Finset.sum_apply]


def rationalMinor (v : Fin h → Fin r → ℚ) (a : Fin r → Fin h) :=
  minor (fun i t ↦ v t i) a

theorem weighted_identity {S : Matrix (Fin r) (Fin r) (Functions (L+1))}
    {u : Fin r → Fin h → Functions (L+1)} {v : Fin h → Fin r → ℚ} {e : Profile h}
    (he : ∀ i t, scalar (L+1) (v t i) =
      multiplier e L t * ∑ k, S i k * u k t) (a : Fin r → Fin h) :
    scalar (L+1) (rationalMinor v a) =
      S.det * (∏ i, multiplier e L (a i)) * minor u a := by
  have hh : (selected (fun i t ↦ v t i) a).map (scalar (L+1)) =
      S * selected (fun i t ↦ multiplier e L t * u i t) a := by
    ext i j
    simp only [selected, Matrix.map_apply, of_apply, he, mul_sum, Matrix.mul_apply]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [rationalMinor, minor, RingHom.map_det]
  change ((selected (fun i t ↦ v t i) a).map (scalar (L+1))).det = _
  rw [hh, det_mul]
  change S.det * minor (fun i t ↦ multiplier e L t * u i t) a = _
  rw [weighted_minor, mul_assoc]

theorem weighted_shear {S : Matrix (Fin r) (Fin r) (Functions (L+1))}
    {u : Fin r → Fin h → Functions (L+1)} {v : Fin h → Fin r → ℚ} {e : Profile h}
    (he : ∀ i t, scalar (L+1) (v t i) =
      multiplier e L t * ∑ k, S i k * u k t) (i₀ : Fin h) (i : Fin r) (t : Fin h) :
    scalar (L+1) (sumColumn v i₀ t i) =
      multiplier e L t * ∑ k, S i k * shear e i₀ (u k) t := by
  by_cases ht : t = i₀
  · subst t
    simp only [sumColumn, ite_true, Finset.sum_apply, map_sum, he, shear, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm (multiplier _ _ _), mul_div_cancel₀ _
      (multiplier_ne _ _ _), mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  · simp [sumColumn, ht, shear, he]



theorem column_word {v : Fin h → Fin r → ℚ} {I : Finset (Fin h)}
    (hv : ∃ a, rationalMinor v a ≠ 0) (hI : ColumnBasis v univ I) :
    ∃ a, labels a = I ∧ rationalMinor v a ≠ 0 := by
  classical
  obtain ⟨a, ha⟩ := hv
  have hi : LinearIndependent ℚ (v ∘ a) :=
    Matrix.linearIndependent_cols_of_det_ne_zero
      (A := selected (fun i t ↦ v t i) a) ha
  have hg : finrank ℚ (Submodule.span ℚ (v '' (I : Set (Fin h)))) = I.card := by
    rw [Set.image_eq_range, finrank_span_eq_card hI.2.1]
    exact Fintype.card_coe I
  have hs : I.card = r := by
    rw [← hg, hI.2.2]
    apply le_antisymm
    · simpa using (Submodule.span ℚ (v '' (univ : Finset (Fin h)))).finrank_le
    · rw [coe_univ, Set.image_univ]
      have hx : Submodule.span ℚ (Set.range (v ∘ a)) ≤ Submodule.span ℚ (Set.range v) :=
        Submodule.span_mono (Set.range_comp_subset_range a v)
      simpa [finrank_span_eq_card hi] using Submodule.finrank_mono hx
  let f := (Fintype.equivFinOfCardEq (show Fintype.card I = r by simpa)).symm
  refine ⟨fun i ↦ (f i).val, ?_,
    Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_col_iff.mp ?_)⟩
  · ext i
    constructor
    · intro h
      obtain ⟨j, _, rfl⟩ := mem_image.mp h
      exact (f j).property
    · intro h
      obtain ⟨j, hj⟩ := f.surjective ⟨i, h⟩
      exact mem_image.mpr ⟨j, mem_univ _, congrArg Subtype.val hj⟩
  · exact hI.2.1.comp f f.injective

end FloorProduct.Geometry
