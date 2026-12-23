module

public import RankBounds

/-! Identify the finite-place kernel with actual polynomial relations.
This proves the rank estimates outright when the relations vanish. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical

variable {h d L t : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B : ℝ}

def mono (γ : Simplex d t) : Polys d :=
  MvPolynomial.basisMonomials (Fin d) ℚ (Finsupp.equivFunOnFinite.symm γ.val)

def fromList (x : Fin h × Simplex d t → ℚ) (i : Fin h) :=
  ∑ γ : Simplex d t, x (i,γ) • mono γ

theorem fromList_zero {x : Fin h × Simplex d t → ℚ} (hx : fromList x = 0) : x = 0 := by
  have hi : LinearIndependent ℚ (mono (d := d) (t := t)) :=
    (MvPolynomial.basisMonomials (Fin d) ℚ).linearIndependent.comp
      (fun γ : Simplex d t ↦ Finsupp.equivFunOnFinite.symm γ.val)
      (fun _ _ h ↦ Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
  ext ⟨i,γ⟩
  exact Fintype.linearIndependent_iff.mp hi (fun γ ↦ x (i,γ)) (congrFun hx i) γ

theorem eval_mono (y : Fin d → ℚ) (γ : Simplex d t) :
    MvPolynomial.eval y (mono γ) = ∏ j, y j ^ γ.val j := by
  rw [mono,MvPolynomial.coe_basisMonomials,MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (by simp),one_mul]
  rfl

theorem finite_kernel (x : Fin h × Simplex d t → ℚ) :
    x ∈ (finiteMap A F T z d t).ker ↔ polynomialRelation A T F z (fromList x) := by
  let u := fun i γ ↦ monomialColumn A T z i (γ : Simplex d t).val
  have he : finiteMap A F T z d t x =
      Germ.coeRingHom F.toFilter (∑ i, ∑ γ, x (i,γ) • u i γ) := by
    rw [finiteMap,Fintype.linearCombination_apply,Fintype.sum_prod_type,map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [← monomial_germ]
    exact (Filter.Germ.coe_smul (x (i,γ)) (u i γ)).symm
  rw [LinearMap.mem_ker,he]
  change ((∑ i, ∑ γ, x (i,γ) • u i γ : ℕ → ℚ) : Germ F.toFilter ℚ) =
    ((0 : ℕ → ℚ) : Germ F.toFilter ℚ) ↔ _
  rw [Germ.coe_eq, Filter.EventuallyEq, polynomialRelation]
  apply eventually_congr
  filter_upwards with n
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,u,monomialColumn]
  simp only [fromList,Algebra.smul_def,map_sum,map_mul,eval_mono,sum_mul]
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
  apply iff_of_eq
  apply congrArg (fun q : ℚ ↦ q = 0)
  refine sum_congr rfl fun i _ ↦ ?_
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [show algebraMap ℚ ℚ (x (i,γ)) = x (i,γ) by rfl]
  ring

theorem kernel_eq_bot (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a:ℝ)/A.b) T)
    (hfree : relations A hF hT ht z d = ⊥) (t : ℕ) :
    (finiteMap A F T z d t).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have hv := (mem_relations A hF hT ht z (fromList x)).mpr ((finite_kernel x).mp hx)
  rw [hfree,Submodule.mem_bot] at hv
  apply fromList_zero
  funext i
  exact IsFractionRing.to_map_eq_zero_iff.mp (congrFun hv i)

theorem free_ranks (hL : 1 ≤ L) (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a:ℝ)/A.b) T)
    (hfree : relations A hF hT ht z (L+1) = ⊥) :
    RankEstimates A F T z L e i₀ c B h (∑ i, (c i:ℝ)) := by
  obtain ⟨J,hJ⟩ := exists_nat_ge (max B (↑(univ.sup fun i ↦ (c i).natAbs) : ℝ))
  have hc (i) : c i ≤ (J:ℤ) := by
    have hi : (c i).natAbs ≤ univ.sup fun j ↦ (c j).natAbs :=
      le_sup (f := fun j ↦ (c j).natAbs) (mem_univ i)
    have := Nat.cast_le.mp ((le_max_right _ _).trans hJ)
    omega
  let C := reserve L e i₀ + 1
  let a : Fin (h-h) → ℕ := fun _ ↦ 0
  apply of_projections hL hT le_rfl
  refine ⟨J,C,0,a,a,(le_max_left _ _).trans hJ,hc,by unfold C; omega,by unfold C; omega,
    le_rfl,?_,?_,?_⟩
  · have hb (i) : (bonus c J i:ℝ) = (J:ℝ) - c i := by
      rw [bonus,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr (hc i)),
        Int.cast_sub,Int.cast_natCast]
    simp [a,hb,sum_sub_distrib]
  · intro t
    rw [kernel_eq_bot hF hT ht hfree]
    simp [a]
  · intro N t _
    simp [a]

/-- Proposition 3.2 in the absence of polynomial relations. -/
theorem free_bound (hL : 1 ≤ L) (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a:ℝ)/A.b) T)
    (hfree : relations A hF hT ht z (L+1) = ⊥)
    (hz : ∀ᶠ n in F.toFilter, integerBounds A T L e i₀ c B n (z n)) :
    0 ≤ ∑ i, (c i:ℝ) :=
  RankEstimates.nonneg hF ht hz (free_ranks hL hF hT ht hfree)

end FloorProduct.Rank
