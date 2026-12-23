module

public import RankJetFlag

/-! Evaluation of low jets modulo the retained high columns. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Finset Module Submodule Geometry Filter FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h d L t b N : ℕ} (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
  (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h)

theorem evaluate_X (i : Fin d) :
    evaluate A T d F (MvPolynomial.X i) = Y A F T d i := by
  unfold evaluate Y
  rw [RingHom.comp_apply]
  apply congrArg (Germ.coeRingHom _)
  funext n
  simp

theorem evaluate_C (d : ℕ) (a : ℚ) :
    evaluate A T d F (MvPolynomial.C a) = algebraMap ℚ (Germ F.toFilter ℚ) a := by
  exact DFunLike.congr_fun (Subsingleton.elim ((evaluate A T d F).comp MvPolynomial.C)
    (algebraMap ℚ (Germ F.toFilter ℚ))) a

theorem jet_eval (f : Polys d) (P : Submodule ℚ (Germ F.toFilter ℚ))
    (v : Germ F.toFilter ℚ)
    (hh : ∀ γ : Fin d → ℕ, monomialDegree γ ≤ deg f → t < monomialDegree γ + b →
      term v (fun i ↦ Y A F T d i - 1) γ ∈ P) :
    ∑ γ : Labels d b t, jet d b t f γ •
      P.mkQ (term v (fun i ↦ Y A F T d i - 1) γ.val.val) =
      P.mkQ (evaluate A T d F f * v) := by
  let ι := fun γ : Labels d b t ↦ Finsupp.equivFunOnFinite.symm γ.val.val
  let g := fun m : Fin d →₀ ℕ ↦ (centre f).coeff m •
    P.mkQ (term v (fun i ↦ Y A F T d i - 1) m)
  let U := univ.image ι
  have hi : Function.Injective ι := fun _ _ h ↦
    Subtype.ext (Subtype.ext (Finsupp.equivFunOnFinite.symm.injective h))
  have hg : (∑ m ∈ (centre f).support, g m) = P.mkQ (evaluate A T d F f * v) := by
    conv_rhs => rw [← undo_centre f,MvPolynomial.as_sum (centre f),map_sum,map_sum,sum_mul,map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [undo_mono,map_mul (evaluate A T d F),map_prod (evaluate A T d F),evaluate_C]
    simp only [map_pow,map_sub,map_one,evaluate_X,g,← map_smul,Algebra.smul_def,term]
    congr 1
    ring
  rw [← hg]
  change ∑ γ, g (ι γ) = _
  rw [← sum_image hi.injOn]
  apply Eq.trans (b := ∑ m ∈ U ∪ (centre f).support, g m)
  · apply sum_subset subset_union_left
    intro m hm hn
    have he := (mem_union.mp hm).resolve_left hn
    have h : t < monomialDegree m + b := by
      by_contra! h
      exact hn (mem_image.mpr ⟨⟨⟨m,by omega⟩,h⟩,mem_univ _,Finsupp.equivFunOnFinite.symm_apply_apply m⟩)
    have hz := (Submodule.Quotient.mk_eq_zero P).mpr (hh m (centre_degree he) h)
    simp [g,hz]
  symm
  apply sum_subset subset_union_right
  intro m _ hn
  simp [g,MvPolynomial.notMem_support_iff.mp hn]

def Zstar (L : ℕ) (i : Fin h) :=
  if i = i₀ then ∑ l, term (Z F z l) (Y A F T (L+1)) (powers L e i₀ l) else Z F z i

theorem Zstar_first (hT : ∀ n, 0 < T n) (γ : Fin (L+1) → ℕ) :
    term (Zstar A F T z e i₀ L i₀) (fun i ↦ Y A F T (L+1) i - 1) γ =
    Germ.coeRingHom F.toFilter
      (realMonomial A T (transformed A T L z e i₀) γ (multiplier L e)) := by
  rw [first_expand A F T z e i₀ hT,Zstar,ite_eq_left rfl,term,sum_mul]
  rfl

theorem jets_kernel (hT : ∀ n, 0 < T n) (c : Fin h → ℤ) (J : ℕ)
    (v : Fin h → Polys (L+1)) (hv : ∀ i, deg (v i) + reserve L e i₀ ≤ N)
    (h : ∑ i, evaluate A T (L+1) F (v i) * Zstar A F T z e i₀ L i = 0) :
    jets (bonus c J) t v ∈ (realMap A F T z e i₀ c J L N t).ker := by
  let Q := upper A F T z e i₀ c J L N t
  rw [LinearMap.mem_ker,realMap,Fintype.linearCombination_apply,Fintype.sum_sigma]
  apply Eq.trans (b := Q.mkQ (∑ i, evaluate A T (L+1) F (v i) * Zstar A F T z e i₀ L i))
  · rw [map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hh (γ : Fin (L+1) → ℕ) (hγ : monomialDegree γ ≤ deg (v i))
        (hw : t < monomialDegree γ + bonus c J i) :
        term (Zstar A F T z e i₀ L i) (fun j ↦ Y A F T (L+1) j - 1) γ ∈ Q := by
      have hd := hv i
      by_cases hi : i = i₀
      · subst i
        rw [Zstar_first A F T z e i₀ hT]
        exact subset_span ⟨.inr ⟨⟨γ,by omega⟩,(Nat.add_le_add_right hγ _).trans hd⟩,hw,rfl⟩
      rw [Zstar,ite_eq_right hi,← ordinary_germ]
      apply subset_span
      refine ⟨.inl (i,⟨γ,by omega⟩),?_,rfl⟩
      simpa [realWeight,hi] using hw
    rw [← jet_eval A F T (v i) Q _ hh]
    refine sum_congr rfl fun γ _ ↦ ?_
    by_cases hi : i = i₀
    · subst i
      rw [Zstar_first A F T z e i₀ hT]
      simp [lowValue,jets,Q]
    simp [lowValue,jets,Q,Zstar,hi]
  rw [h,map_zero]

end FloorProduct.Rank
