module

public import RankJetEval
public import RankCleared

/-! The polynomial lifts annihilate the evaluated real rows. We pass
from the annihilator of the function-field space to relations on the
sequence by double annihilation. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Finset Module Geometry Filter FloorRigidity

variable {h d L t N : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ} {e : Profile h} {i₀ : Fin h}

theorem orthogonal_eval (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T)
    (g : Fin h → Polys d)
    (hg : kills (rows (orthogonalSpace A hF hT ht z d)) g) :
    ∑ i, evaluate A T d F (g i) * Z F z i = 0 := by
  let V := orthogonalSpace A hF hT ht z d
  have hv (v : Fin h → Functions d) (hm : v ∈ V) : ∑ i, inc (g i) * v i = 0 := by
    let c := fun i ↦ (finBasis (Functions d) V).repr (⟨v,hm⟩ : V) i
    have he : ∑ i, c i • rows V i = v := by
      have hx := congrArg V.subtype ((finBasis (Functions d) V).sum_repr ⟨v,hm⟩)
      rw [map_sum] at hx
      simp only [map_smul] at hx
      exact hx
    conv_lhs => rw [← he]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ ↦ ?_
    simp_rw [mul_left_comm (inc _) (c j),← mul_sum]
    rw [show ∑ i, inc (g i) * rows V j i = 0 from hg j,mul_zero]
  have hm : vectorCast g ∈ relations A hF hT ht z d := by
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
    intro l hl
    let b := Pi.basisFun (Functions d) (Fin h)
    have hn := hv (b.dualBasis.equivFun l) ⟨l,hl,rfl⟩
    rw [← b.sum_equivFun (vectorCast g),map_sum]
    simp only [map_smul,smul_eq_mul]
    simp only [Module.Basis.dualBasis_equivFun] at hn
    simpa [b,vectorCast,inc] using hn
  change (∑ i, rationalEval A hF hT ht d (vectorCast g i) * Z F z i) = 0 at hm
  simpa only [rationalEval,vectorCast,IsFractionRing.lift_algebraMap] using hm

def transform (L : ℕ) (e : Profile h) (i₀ i l : Fin h) : Polys (L+1) :=
  if i = i₀ then ∏ j, MvPolynomial.X j ^ powers L e i₀ l j else if i = l then 1 else 0

theorem transform_rows (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1))) (k i) :
    realRows e i₀ L V k i =
      ∑ l, inc (transform L e i₀ i l) * rows V k l := by
  by_cases hi : i = i₀ <;> simp [realRows,transform,hi,variableY,map_prod]

theorem transform_eval (i) :
    Zstar A F T z e i₀ L i =
      ∑ l, evaluate A T (L+1) F (transform L e i₀ i l) * Z F z l := by
  by_cases hi : i = i₀
  · simp [Zstar,transform,hi,term,map_prod,evaluate_X,mul_comm]
  simp [Zstar,transform,hi]

theorem kills_kernel (hF : F.toFilter ≤ atTop) (hT : ∀ n, 0 < T n)
    (ht : SmallError ((A.a : ℝ)/A.b) T) (c : Fin h → ℤ) (J : ℕ)
    (v : Fin h → Polys (L+1))
    (hk : kills (realRows e i₀ L (orthogonalSpace A hF hT ht z (L+1))) v)
    (hv : ∀ i, deg (v i) + reserve L e i₀ ≤ N) :
    jets (bonus c J) t v ∈ (realMap A F T z e i₀ c J L N t).ker := by
  apply jets_kernel A F T z e i₀ hT c J v hv
  let g := fun l ↦ ∑ i, v i * transform L e i₀ i l
  have hg : kills (rows (orthogonalSpace A hF hT ht z (L+1))) g := by
    intro k
    simp only [g,map_sum,map_mul,sum_mul,mul_assoc]
    rw [sum_comm]
    simpa only [transform_rows,mul_sum] using hk k
  have hm := orthogonal_eval hF hT ht g hg
  simp only [g,map_sum,map_mul,sum_mul,mul_assoc] at hm
  rw [sum_comm] at hm
  simpa only [transform_eval,mul_sum] using hm

end FloorProduct.Rank
