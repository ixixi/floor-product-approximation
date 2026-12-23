module

public import StackFactor
public import Normalized

/-! A common factor for all tensors of primitive coordinates, including
the sheared coordinates. The normalized determinant is restored by
the square of the input pivot. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Finset Matrix Module

variable {K : Type} [Field K] {h r L : ℕ}

theorem normalize_stack (D : Connection K (Fin h → K))
    {u : Fin r → Fin h → K} {a : Fin r → Fin h} (ha : minor u a ≠ 0)
    (f : (Fin r ⊕ Fin r) → Fin h ⊕ Fin h) :
    minor u a ^ 2 * (D.stack (normalizeRows u a) f).det = (D.stack u f).det := by
  unfold normalizeRows
  rw [D.stack_det_change, ← mul_assoc, ← mul_pow, mul_comm (minor u a),
    minor, Matrix.det_nonsing_inv_mul_det _ (isUnit_iff_ne_zero.mpr ha), one_pow, one_mul]

theorem combined_card (D : Connection K (Fin h → K)) (V : Submodule K (Fin h → K))
    (σ : Face D V ≃ Pair V) (a b) :
    (univ.filter fun j ↦ (combined D V σ a b j).isRight).card = finrank K V + D.loss V := by
  rw [← D.dim_upper V]
  have h := Equiv.sum_comp σ fun j ↦ if (combined D V σ a b j).isRight then 1 else (0 : ℕ)
  rw [Fintype.sum_sum_type] at h
  simpa [Fintype.sum_sum_type, combined] using h.symm

theorem combined_cost (D : Connection K (Fin h → K)) (V : Submodule K (Fin h → K))
    (σ : Face D V ≃ Pair V) (a b) (c : Fin h → ℝ) :
    (∑ j, Sum.elim c c (combined D V σ a b j)) = (∑ i, c (a i)) + ∑ i, c (b i) := by
  rw [← Equiv.sum_comp σ]
  simp [Fintype.sum_sum_type, combined]

def linearShear (e : Profile h) (i₀ : Fin h) (L : ℕ) : EndMap (Functions (L+1)) h where
  toFun := shear e i₀
  map_add' u v := by
    funext i
    by_cases he : i = i₀
    · simp [shear, he, mul_add, sum_add_distrib, add_div]
    · simp [shear, he]
  map_smul' a u := by
    funext i
    by_cases he : i = i₀
    · simp only [shear, he, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [mul_div_assoc', mul_sum]
      exact congrArg (fun x ↦ x / multiplier e L i₀)
        (sum_congr rfl fun _ _ ↦ by ring)
    · simp [shear, he]

variable (D : Connection (Functions (L+1)) (Fin h → Functions (L+1)))
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))

def imageMinor (T : EndMap (Functions (L+1)) h)
    (a : Fin (finrank (Functions (L+1)) V) → Fin h) :=
  normalizer V * minor (fun i ↦ T (rows V i)) a

theorem imageMinor_id (a) : imageMinor V LinearMap.id a = inc (primitive V a) :=
  (primitive_eq V a).symm

/-- The same C works for every endomorphism commuting with the connection.
The pivot is chosen after the endomorphism and independently at each place. -/
theorem primitive_tensor (σ : Face D V ≃ Pair V) :
    ∃ C : Functions (L+1), C ≠ 0 ∧
    ∀ (T : EndMap (Functions (L+1)) h), (∀ u, D.act (T u) = T (D.act u)) →
      ∀ a b p, imageMinor V T p ≠ 0 →
        C * (imageMinor (D.lower V) T a * imageMinor (D.upper V) T b) =
        imageMinor V T p ^ 2 *
          (D.stack (normalizeRows (fun i ↦ T (rows V i)) p) (combined D V σ a b)).det := by
  obtain ⟨B, hB, h⟩ := pair_factor D V σ
  let C := normalizer V ^ 2 / (B * (normalizer (D.lower V) * normalizer (D.upper V)))
  have ht : C ≠ 0 := div_ne_zero (pow_ne_zero _ (normalizer_ne _))
    (mul_ne_zero hB (mul_ne_zero (normalizer_ne _) (normalizer_ne _)))
  refine ⟨C, ht, fun T hT a b p hp ↦ ?_⟩
  have hh := h T a b
  have hm : (D.stack (fun i ↦ T (rows V i)) (combined D V σ a b)).det =
      (stacked (fun i ↦ T (rows V i)) (fun i ↦ T (D.act (rows V i)))
        (combined D V σ a b)).det := by
    simp only [Connection.stack, hT]
  have hn : minor (fun i ↦ T (rows V i)) p ≠ 0 := right_ne_zero_of_mul hp
  unfold imageMinor
  rw [mul_pow, mul_assoc (normalizer V ^ 2), normalize_stack D hn, hm]
  unfold C
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hB
    (mul_ne_zero (normalizer_ne _) (normalizer_ne _)))]
  linear_combination -(normalizer V ^ 2 * normalizer (D.lower V) * normalizer (D.upper V)) * hh

end FloorProduct.Geometry
