module

public import Primitive

/-! The induced shear on primitive Plücker coordinates. We prove the
boundedness pivot by retaining one unchanged nonzero minor. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Finset Module Matrix

variable {K : Type} [Field K] {r h L : ℕ}

private theorem det_replace (u : Fin r → Fin h → K) (a : Fin r → Fin h)
    (k : Fin r) (c : Fin h → K) (S : Finset (Fin h)) :
    ((selected u a).updateCol k (∑ j ∈ S, c j • (fun i ↦ u i j))).det =
      ∑ j ∈ S, c j * minor u (Function.update a k j) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    simpa using (selected u a).det_updateCol_smul k 0 0
  | @insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj, det_updateCol_add, det_updateCol_smul, ih]
    have h : (selected u a).updateCol k (fun i ↦ u i j) = selected u (Function.update a k j) := by
      ext i l
      rw [updateCol_apply]
      by_cases he : l = k
      · subst l
        simp [selected]
      · simp [selected, he]
    rw [h, minor]

variable (e : Profile h) (i₀ : Fin h) (u : Fin r → Fin h → Functions (L+1))

theorem minor_away {a : Fin r → Fin h} (ha : i₀ ∉ labels a) :
    minor (fun i ↦ shear e i₀ (u i)) a = minor u a := by
  unfold minor
  congr 1
  ext i j
  have h : a j ≠ i₀ := by
    intro he
    exact ha (mem_image.mpr ⟨_, mem_univ j, he⟩)
  simp [selected, shear, h]

theorem minor_shear {a : Fin r → Fin h} (ha : Function.Injective a)
    {k : Fin r} (hk : a k = i₀) :
    minor (fun i ↦ shear e i₀ (u i)) a =
      ∑ j, multiplier e L j / multiplier e L i₀ * minor u (Function.update a k j) := by
  let c := fun j ↦ multiplier e L j / multiplier e L i₀
  rw [← det_replace u a k c univ, minor]
  congr 1
  ext i j
  rw [updateCol_apply]
  by_cases hj : j = k
  · subst j
    simp only [selected, of_apply, hk, shear, ite_true, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finset.sum_div, c]
    exact sum_congr rfl fun _ _ ↦ by ring
  · have hn : a j ≠ i₀ := fun h ↦ hj (ha (h.trans hk.symm))
    simp [selected, shear, hn, hj]

theorem unchanged_minor (hu : LinearIndependent (Functions (L+1)) u) :
    ∃ a, minor u a ≠ 0 ∧ minor (fun i ↦ shear e i₀ (u i)) a = minor u a := by
  by_cases h : ∃ a, i₀ ∉ labels a ∧ minor u a ≠ 0
  · obtain ⟨a, hi, ha⟩ := h
    exact ⟨a, ha, minor_away e i₀ u hi⟩
  push Not at h
  obtain ⟨a, ha⟩ := exists_minor hu
  have hi : i₀ ∈ labels a := Classical.byContradiction fun hi ↦ ha (h a hi)
  obtain ⟨k, _, hk⟩ := mem_image.mp hi
  have hj := minor_injective ha
  refine ⟨a, ha, ?_⟩
  rw [minor_shear e i₀ u hj hk, Finset.sum_eq_single_of_mem i₀ (mem_univ _)]
  · rw [div_self (multiplier_ne e L i₀), one_mul, ← hk, Function.update_eq_self]
  · intro j _ hn
    have ho : i₀ ∉ labels (Function.update a k j) := by
      intro hh
      obtain ⟨t, _, ht⟩ := mem_image.mp hh
      by_cases hh : t = k
      · subst t
        exact hn (by simpa using ht)
      · rw [Function.update_of_ne hh] at ht
        exact hh (hj (ht.trans hk.symm))
    rw [h _ ho, mul_zero]


variable (L : ℕ) (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))

def transformedMinor (a : Fin (finrank (Functions (L+1)) V) → Fin h) :=
  normalizer V * minor (fun i ↦ shear e i₀ (rows V i)) a

open scoped Classical in
def words := univ.filter fun a ↦ transformedMinor e i₀ L V a ≠ 0

theorem mem_words (a) : a ∈ words e i₀ L V ↔ transformedMinor e i₀ L V a ≠ 0 := by
  classical
  simp [words]

def support := (words e i₀ L V).image labels

def orderAt (I : Finset (Fin h)) :=
  let S := (words e i₀ L V).filter fun a ↦ labels a = I
  if hs : S.Nonempty then S.inf' hs (fun a ↦ order (transformedMinor e i₀ L V a)) else 0

theorem support_size (I : Finset (Fin h)) (hi : I ∈ support e i₀ L V) :
    I.card = finrank (Functions (L+1)) V := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  exact labels_size (right_ne_zero_of_mul ((mem_words e i₀ L V a).mp ha))

theorem orderAt_le {a} (ha : a ∈ words e i₀ L V) :
    orderAt e i₀ L V (labels a) ≤ order (transformedMinor e i₀ L V a) := by
  have h : a ∈ (words e i₀ L V).filter fun b ↦ labels b = labels a :=
    mem_filter.mpr ⟨ha, rfl⟩
  unfold orderAt
  dsimp only
  rw [dite_eq_left (show ((words e i₀ L V).filter fun b ↦ labels b = labels a).Nonempty
    from ⟨a, h⟩)]
  exact inf'_le _ h

theorem degree_pivot :
    ∃ I ∈ support e i₀ L V, orderAt e i₀ L V I ≤ arrayDegree V := by
  obtain ⟨a, ha, he⟩ := unchanged_minor e i₀ (rows V) (rows_independent V)
  have he' : transformedMinor e i₀ L V a = normalizer V * minor (rows V) a := by
    rw [transformedMinor, he]
  have hw : a ∈ words e i₀ L V := (mem_words e i₀ L V a).mpr
    (he'.symm ▸ mul_ne_zero (normalizer_ne V) ha)
  refine ⟨labels a, mem_image.mpr ⟨a, hw, rfl⟩, (orderAt_le e i₀ L V hw).trans ?_⟩
  rw [he']
  exact primitive_order_le V ha

/-- The actual primitive array and the order of its transformed minors
in §3. Neither a pivot nor a priori boundedness is required as input. -/
def system (e : Profile h) (L : ℕ) (i₀ : Fin h) : MinorSystem (Functions (L+1)) h where
  supp := support e i₀ L
  ord := orderAt e i₀ L
  degree := arrayDegree
  size := support_size e i₀ L
  pivot := degree_pivot e i₀ L

end FloorProduct.Geometry
