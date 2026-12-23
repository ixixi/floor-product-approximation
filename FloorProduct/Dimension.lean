module

public import FloorProduct.RankBound
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The two neighboring spaces and the dimension change in Proposition 4.1. -/
@[expose] public section
noncomputable section
open Module Submodule
namespace FloorProduct

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- A logarithmic derivative plus a diagonal operator satisfies these laws.
Only the product rule and additivity are used to construct the two spaces. -/
structure Connection (K E : Type*) [Field K] [AddCommGroup E] [Module K E] where
  deriv : K → K
  act : E → E
  add : ∀ x y, act (x + y) = act x + act y
  leibniz : ∀ a x, act (a • x) = a • act x + deriv a • x

namespace Connection

variable (D : Connection K E) (V : Submodule K E)

/-- The obstruction to stability is linear over the function field. -/
def obstruction : V →ₗ[K] (E ⧸ V) where
  toFun x := V.mkQ (D.act x)
  map_add' x y := by simp [D.add]
  map_smul' a x := by
    change V.mkQ (D.act (a • (x : E))) = a • V.mkQ (D.act x)
    rw [D.leibniz, map_add, map_smul, map_smul, mkQ_apply V (x : E),
      (Quotient.mk_eq_zero V).mpr x.property, smul_zero, add_zero]

def lower := (D.obstruction V).ker.map V.subtype

def upper := (D.obstruction V).range.comap V.mkQ

def loss := finrank K (D.obstruction V).range

theorem mem_lower (x : E) : x ∈ D.lower V ↔ x ∈ V ∧ D.act x ∈ V := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, (Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hy)⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, LinearMap.mem_ker.mpr ((Quotient.mk_eq_zero V).mpr h), rfl⟩

theorem mem_upper (x : E) : x ∈ D.upper V ↔ ∃ y ∈ V, x - D.act y ∈ V := by
  rw [upper, mem_comap, LinearMap.mem_range]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, y.property, ?_⟩
    rw [← Quotient.mk_eq_zero V, ← mkQ_apply, map_sub, sub_eq_zero]
    exact hy.symm
  · rintro ⟨y, hy, hx⟩
    refine ⟨⟨y, hy⟩, ?_⟩
    rw [← Quotient.mk_eq_zero V, ← mkQ_apply, map_sub, sub_eq_zero] at hx
    exact hx.symm

theorem le_upper : V ≤ D.upper V := by
  intro x hx
  rw [upper, mem_comap, mkQ_apply, (Quotient.mk_eq_zero V).mpr hx]
  exact zero_mem _

variable [FiniteDimensional K E]

theorem loss_pos (hn : ∃ x ∈ V, D.act x ∉ V) : 1 ≤ D.loss V := by
  rw [loss, one_le_finrank_iff, Ne, LinearMap.range_eq_bot]
  obtain ⟨x, hx, h⟩ := hn
  intro he
  apply h
  rw [← Quotient.mk_eq_zero V]
  exact DFunLike.congr_fun he (⟨x, hx⟩ : V)

theorem dim_lower : finrank K (D.lower V) + D.loss V = finrank K V := by
  rw [lower, V.finrank_map_subtype_eq, Nat.add_comm]
  exact LinearMap.finrank_range_add_finrank_ker _

theorem dim_upper : finrank K (D.upper V) = finrank K V + D.loss V := by
  let f := V.mkQ.comp (D.upper V).subtype
  have hr : f.range = (D.obstruction V).range := by
    unfold f
    rw [LinearMap.range_comp, range_subtype,
      upper, map_comap_eq_of_surjective V.mkQ_surjective]
  have hk : f.ker.map (D.upper V).subtype = V := by
    rw [show f.ker = V.comap (D.upper V).subtype by
      unfold f
      rw [LinearMap.ker_comp, ker_mkQ]]
    rw [map_comap_eq, range_subtype, inf_eq_right.mpr (D.le_upper V)]
  have h := f.finrank_range_add_finrank_ker
  rw [hr, ← finrank_map_subtype_eq, hk, Nat.add_comm] at h
  exact h.symm

end Connection

end FloorProduct
