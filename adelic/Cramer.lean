module

public import Primitive

/-! The cofactor identity holds also at a singular minor. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Matrix

theorem cofactor_identity {K : Type} [Field K] {r h : ℕ}
    (u : Fin r → Fin h → K) (a : Fin r → Fin h) (i : Fin r) (l : Fin h) :
    (∑ k, minor u (Function.update a k l) * u i (a k)) = minor u a * u i l := by
  have he (k : Fin r) : selected u (Function.update a k l) =
      (selected u a).updateCol k (fun j ↦ u j l) := by
    ext j t
    by_cases ht : t = k
    · subst t
      simp [selected]
    · simp [selected, ht]
  have h := congrFun (Matrix.mulVec_cramer (selected u a) (fun j ↦ u j l)) i
  simp only [minor, he, ← Matrix.cramer_apply]
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

end FloorProduct.Geometry
