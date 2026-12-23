module

public import RankFree
public import MonomialOrder

/-! Comparison of polynomial degree along the generic weighted arc with
the weighted simplex. The top coefficients are distinct monomials, so
cancellation among monomials of the same weight cannot lower degree. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Finset Module Submodule FloorRigidity FloorRigidity.Adelic MvPolynomial Geometry
open scoped Classical

variable {d t h : ℕ}

theorem arc_leading (m : Fin d →₀ ℕ) (a : ℚ) :
    (arc (monomial m a)).leadingCoeff = monomial m a := by
  have hx (j : Fin d) : (arc (X j)).leadingCoeff = X j := by
    have h : (1 : Polynomial (Polys d)).natDegree <
        (Polynomial.C (X j) * Polynomial.X ^ (3^j.val : ℕ) : Polynomial (Polys d)).natDegree := by
      rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X_pow _ _ (X_ne_zero _)]
      positivity
    rw [arc_X,Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h),
      Polynomial.leadingCoeff_C_mul_X_pow]
  have hc : arc (C a : Polys d) = Polynomial.C (C a) := by simp [arc]
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod,hc,
    Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_prod]
  simp only [map_pow,Polynomial.leadingCoeff_pow,hx]

theorem arc_degree (m : Fin d →₀ ℕ) {a : ℚ} (ha : a ≠ 0) :
    (arc (monomial m a)).natDegree = monomialDegree m := by
  have he := monomial_degree m ha
  rw [degree_inc (monomial_eq_zero.not.mpr ha), polyDegree] at he
  unfold monomialDegree
  exact_mod_cast he

theorem degree_support {p : Polys d} {m : Fin d →₀ ℕ} (hm : m ∈ p.support) :
    monomialDegree m ≤ (arc p).natDegree := by
  obtain ⟨b,hb,hmax⟩ := p.support.exists_max_image (fun a ↦ monomialDegree a) ⟨m,hm⟩
  refine (hmax m hm).trans ?_
  by_contra! hs
  have h0 := Polynomial.coeff_eq_zero_of_natDegree_lt hs
  have he : ((arc p).coeff (monomialDegree b)).coeff b = p.coeff b := by
    conv_lhs => rw [as_sum p,map_sum,Polynomial.finsetSum_coeff,coeff_sum]
    rw [sum_eq_single_of_mem b hb]
    · rw [← arc_degree b (mem_support_iff.mp hb),Polynomial.coeff_natDegree,arc_leading,
        coeff_monomial,ite_eq_left rfl]
    intro j hj hjb
    have hj' := arc_degree j (mem_support_iff.mp hj)
    rcases (hmax j hj).eq_or_lt with he|hl
    · rw [← he,← hj',Polynomial.coeff_natDegree,arc_leading,coeff_monomial,ite_eq_right hjb]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hj'.trans_lt hl)]; simp
  exact (mem_support_iff.mp hb) (he.symm.trans (by rw [h0]; simp))

theorem degree_list (x : Fin h × Simplex d t → ℚ) (i : Fin h) :
    (arc (fromList x i)).natDegree ≤ t := by
  rw [fromList,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro γ _
  rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,mono,
    MvPolynomial.coe_basisMonomials,C_mul_monomial,mul_one]
  by_cases hz : x (i,γ) = 0
  · simp [hz]
  rw [arc_degree _ hz]
  exact γ.property

theorem multiple_mem {p G : Polys d} (hG : G ≠ 0) (hp : G ∣ p)
    (ht : (arc p).natDegree ≤ t) :
    p ∈ span ℚ (Set.range
      (fun β : {γ : Simplex d t // monomialDegree γ.val + (arc G).natDegree ≤ t} ↦
        G * mono β.val)) := by
  obtain ⟨q,rfl⟩ := hp
  by_cases hq : q = 0
  · rw [hq,mul_zero]
    exact zero_mem _
  rw [map_mul, Polynomial.natDegree_mul (arc_ne hG) (arc_ne hq)] at ht
  rw [as_sum q,mul_sum]
  apply Submodule.sum_mem
  intro m hm
  have hm' := degree_support hm
  let β : Simplex d t := ⟨m,by omega⟩
  have hβ : monomialDegree β.val + (arc G).natDegree ≤ t := by
    change monomialDegree m + _ ≤ _
    omega
  have he : (monomial m (q.coeff m) : Polys d) = q.coeff m • mono β := by
    simp [mono,β,MvPolynomial.coe_basisMonomials,Algebra.smul_def,C_mul_monomial]
  rw [he,mul_smul_comm]
  exact Submodule.smul_mem _ _ (subset_span ⟨⟨β,hβ⟩,rfl⟩)

end FloorProduct.Rank
