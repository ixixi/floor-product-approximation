module

public import RankDegree
public import RankGcd
public import RankDouble

/-! Principal ideals cut off by a bound on weighted degree. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Module Submodule Geometry
open scoped Classical

variable {d t : ℕ}

abbrev deg (f : Polys d) := (arc f).natDegree
abbrev ord (f : Polys d) := (arc f).natTrailingDegree

theorem deg_mul {p q : Polys d} (hp : p ≠ 0) (hq : q ≠ 0) :
    deg (p*q) = deg p + deg q := by
  unfold deg
  rw [map_mul,Polynomial.natDegree_mul (arc_ne hp) (arc_ne hq)]

theorem deg_le_of_dvd {x y : Polys d} (hy : y ≠ 0) (h : x ∣ y) :
    deg x ≤ deg y := Nat.cast_le.mp (degree_of_dvd hy h)

def cut (f : Polys d) (t : ℕ) : Submodule ℚ (Polys d) where
  carrier := {p | f ∣ p ∧ deg p ≤ t}
  zero_mem' := ⟨dvd_zero _,by simp [deg]⟩
  add_mem' := by
    intro p q hp hq
    refine ⟨dvd_add hp.1 hq.1,?_⟩
    unfold deg
    rw [map_add]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le hp.2 hq.2)
  smul_mem' := by
    intro a p hp
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq]
    refine ⟨dvd_mul_of_dvd_right hp.1 _,?_⟩
    unfold deg
    rw [map_mul]
    refine Polynomial.natDegree_mul_le.trans ?_
    have ha : arc (MvPolynomial.C a : Polys d) = Polynomial.C (MvPolynomial.C a) := by simp [arc]
    rw [ha,Polynomial.natDegree_C,zero_add]
    exact hp.2

theorem mem_cut {p f : Polys d} : p ∈ cut f t ↔ f ∣ p ∧ deg p ≤ t := Iff.rfl

theorem cut_span {f : Polys d} (hf : f ≠ 0) (t : ℕ) :
    cut f t = span ℚ (Set.range
      (fun β : {γ : Simplex d t // monomialDegree γ.val + deg f ≤ t} ↦ f * mono β.val)) := by
  refine le_antisymm (fun _ hp ↦ multiple_mem hf hp.1 hp.2) (span_le.mpr ?_)
  rintro _ ⟨β,rfl⟩
  refine ⟨dvd_mul_right _ _,?_⟩
  unfold deg
  rw [map_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [mono,MvPolynomial.coe_basisMonomials,arc_degree _ one_ne_zero,add_comm]
  exact β.property

instance cut_finite (f : Polys d) (t : ℕ) : Module.Finite ℚ (cut f t) := by
  by_cases hf : f = 0
  · have he : cut f t = ⊥ := eq_bot_iff.mpr fun p hp ↦ by
      have h := hp.1
      rw [hf,zero_dvd_iff] at h
      exact h
    rw [he]; infer_instance
  rw [cut_span hf]
  exact Module.Finite.span_of_finite _ (Set.finite_range _)

theorem dim_cut {f : Polys d} (hf : f ≠ 0) (t : ℕ) :
    (finrank ℚ (cut f t) : ℝ) = count d t (deg f) := by
  let v := fun β : {γ : Simplex d t // monomialDegree γ.val + deg f ≤ t} ↦ f * mono β.val
  have hi : LinearIndependent ℚ (mono (d := d) (t := t)) :=
    (MvPolynomial.basisMonomials (Fin d) ℚ).linearIndependent.comp
      (fun γ : Simplex d t ↦ Finsupp.equivFunOnFinite.symm γ.val)
      (fun _ _ h ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
  have hv : LinearIndependent ℚ v :=
    (hi.comp _ Subtype.val_injective).map' (LinearMap.mulLeft ℚ f)
      (LinearMap.ker_eq_bot.mpr fun _ _ h ↦ mul_left_cancel₀ hf h)
  have hc := low_card (fun _ : Fin 1 ↦ deg f) d t
  simp only [Low,Fintype.card_sigma] at hc
  simp at hc
  rw [cut_span hf, finrank_span_eq_card hv]
  exact hc

end FloorProduct.Rank
