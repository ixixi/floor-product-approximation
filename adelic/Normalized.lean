module

public import Plucker

/-! Normalizing a row basis on a nonzero minor. Every nonpivot entry
is given by a single column exchange in the original array. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Finset Module Matrix

variable {K : Type} [Field K] {h L r : ℕ}

def normalizeRows (u : Fin r → Fin h → K) (a : Fin r → Fin h) :=
  fun i ↦ ∑ j, (selected u a)⁻¹ i j • u j

theorem normalize_pivot {u : Fin r → Fin h → K} {a : Fin r → Fin h}
    (h : minor u a ≠ 0) (i j : Fin r) :
    normalizeRows u a i (a j) = if i = j then 1 else 0 := by
  have he := congrArg (fun B ↦ B i j)
    ((selected u a).nonsing_inv_mul (isUnit_iff_ne_zero.mpr h))
  simpa [normalizeRows, Finset.sum_apply, Matrix.mul_apply, Matrix.one_apply, selected] using he

theorem normalize_det {u : Fin r → Fin h → K} {a : Fin r → Fin h}
    (ha : minor u a ≠ 0) (b : Fin r → Fin h) :
    minor u a * minor (normalizeRows u a) b = minor u b := by
  have he : selected (normalizeRows u a) b = (selected u a)⁻¹ * selected u b := by
    ext i j
    simp [normalizeRows, Finset.sum_apply, Matrix.mul_apply, selected]
  unfold minor
  rw [he, det_mul, ← mul_assoc, mul_comm (selected u a).det,
    Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr ha), one_mul]

theorem normalized_entry {u : Fin r → Fin h → K} {a : Fin r → Fin h}
    (ha : minor u a ≠ 0) (i : Fin r) (t : Fin h) :
    minor u a * normalizeRows u a i t = minor u (Function.update a i t) := by
  let c := fun j ↦ normalizeRows u a j t
  have he : selected (normalizeRows u a) (Function.update a i t) =
      (1 : Matrix (Fin r) (Fin r) K).updateCol i (fun k ↦ ∑ j, c j •
        (1 : Matrix (Fin r) (Fin r) K) k j) := by
    ext j k
    rw [updateCol_apply]
    by_cases hk : k = i
    · subst k
      simp [selected, Matrix.one_apply, c]
    · simp [selected, hk, normalize_pivot ha, Matrix.one_apply]
  have hd := normalize_det ha (Function.update a i t)
  unfold minor at hd
  rw [ he, det_updateCol_sum, det_one, smul_eq_mul, mul_one] at hd
  exact hd

theorem normalized_bound {u : Fin r → Fin h → K} {a : Fin r → Fin h}
    (ha : minor u a ≠ 0) {v : K → ℝ} (hv : OrderLaws v) (c : Fin h → ℝ)
    {s : K} (hs : s ≠ 0)
    (hm : ∀ b, minor u b ≠ 0 →
      v (s * minor u a) + ∑ i, c (a i) ≤ v (s * minor u b) + ∑ i, c (b i))
    (i : Fin r) (t : Fin h) (hn : normalizeRows u a i t ≠ 0) :
    c (a i) - c t ≤ v (normalizeRows u a i t) := by
  let b := Function.update a i t
  have he : minor u b = minor u a * normalizeRows u a i t := (normalized_entry ha i t).symm
  have hh := hm b (he.symm ▸ mul_ne_zero ha hn)
  rw [he, ← mul_assoc, hv.mul _ _ (mul_ne_zero hs ha) hn] at hh
  have he' : (∑ j ∈ univ.erase i, c (b j)) = ∑ j ∈ univ.erase i, c (a j) := by
    refine sum_congr rfl fun j hj ↦ ?_
    rw [show b j = a j from Function.update_of_ne (mem_erase.mp hj).1 _ _]
  rw [sum_erase_eq_sub (mem_univ i), sum_erase_eq_sub (mem_univ i),
    show b i = t by simp [b]] at he'
  linarith

variable (e : Profile h) (i₀ : Fin h) (L : ℕ)
  (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))

theorem order_minimum (c : Fin h → ℝ) :
    ∃ a ∈ words e i₀ L V, (system e L i₀).weight c V =
      order (transformedMinor e i₀ L V a) + ∑ i, c (a i) := by
  obtain ⟨I, hi, he⟩ := exists_mem_eq_inf' ((system e L i₀).nonempty V)
    (fun I ↦ orderAt e i₀ L V I + ∑ i ∈ I, c i)
  change I ∈ support e i₀ L V at hi
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  have hs : ((words e i₀ L V).filter fun b ↦ labels b = labels a).Nonempty :=
    ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_mem_eq_inf' hs fun b ↦ order (transformedMinor e i₀ L V b)
  obtain ⟨hw, hl⟩ := mem_filter.mp hb
  have hj := minor_injective (right_ne_zero_of_mul ((mem_words e i₀ L V b).mp hw))
  refine ⟨b, hw, he.trans ?_⟩
  unfold orderAt
  dsimp only
  rw [dite_eq_left hs, hb', ← hl, labels, sum_image hj.injOn]

theorem order_lower (c : Fin h → ℝ) {a} (ha : a ∈ words e i₀ L V) :
    (system e L i₀).weight c V ≤ order (transformedMinor e i₀ L V a) + ∑ i, c (a i) := by
  have hi : labels a ∈ support e i₀ L V := mem_image.mpr ⟨a, ha, rfl⟩
  have hj := minor_injective (right_ne_zero_of_mul ((mem_words e i₀ L V a).mp ha))
  have hs : (∑ i ∈ labels a, c i) = ∑ j, c (a j) := sum_image hj.injOn
  exact (inf'_le (fun I ↦ orderAt e i₀ L V I + ∑ i ∈ I, c i) hi).trans
    (add_le_add (orderAt_le e i₀ L V ha) hs.le)

end FloorProduct.Geometry
