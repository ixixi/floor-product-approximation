module

public import RankIdeal

/-! Exact Taylor coefficients in the centred variables, with the
degree and order cutoffs measured along the generic weighted arc. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Finset Module Geometry MvPolynomial
open scoped Classical

variable {d t b : ℕ}

def centre : Polys d →+* Polys d := eval₂Hom C fun i ↦ X i + 1
def undo : Polys d →+* Polys d := eval₂Hom C fun i ↦ X i - 1

theorem undo_centre (p : Polys d) : undo (centre p) = p := by
  have he : undo.comp centre = RingHom.id (Polys d) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [centre,undo]
    intro i
    simp [centre,undo]
  exact DFunLike.congr_fun he p

theorem undo_mono (m : Fin d →₀ ℕ) (a : ℚ) :
    undo (monomial m a) = C a * ∏ i, (X i - 1)^m i := by
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),map_mul,map_prod]
  simp [undo]

theorem arc_centre (m : Fin d →₀ ℕ) (a : ℚ) :
    arc (undo (monomial m a)) =
      Polynomial.C (monomial m a) * Polynomial.X ^ monomialDegree m := by
  have hc : arc (C a : Polys d) = Polynomial.C (C a) := by simp [arc]
  rw [undo_mono,map_mul,hc,map_prod,monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_prod,monomialDegree,← Finset.prod_pow_eq_pow_sum]
  simp only [map_pow,map_sub,map_one,arc_X,add_sub_cancel_left,mul_pow,← pow_mul,
    prod_mul_distrib,mul_assoc]
  simp [mul_comm]

theorem centred_coeff (p : Polys d) (m : Fin d →₀ ℕ) (k : ℕ) :
    ((arc p).coeff k).coeff m =
      if k = monomialDegree m then (centre p).coeff m else 0 := by
  conv_lhs =>
    rw [← undo_centre p,as_sum (centre p),map_sum,map_sum,Polynomial.finsetSum_coeff,coeff_sum]
  rw [sum_eq_single m]
  · rw [arc_centre,Polynomial.coeff_C_mul_X_pow]
    split <;> simp
  · intro i _ hi
    rw [arc_centre,Polynomial.coeff_C_mul_X_pow]
    split <;> simp [hi]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem centre_degree {p : Polys d} {m : Fin d →₀ ℕ} (hm : m ∈ (centre p).support) :
    monomialDegree m ≤ deg p := by
  by_contra! h
  have he := centred_coeff p m (monomialDegree m)
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt h,ite_eq_left rfl] at he
  exact mem_support_iff.mp hm (by simpa using he.symm)

abbrev Labels (d b t : ℕ) := {γ : Simplex d t // monomialDegree γ.val + b ≤ t}

def jet (d b t : ℕ) : Polys d →ₗ[ℚ] (Labels d b t → ℚ) where
  toFun p γ := (centre p).coeff (Finsupp.equivFunOnFinite.symm γ.val.val)
  map_add' x y := by ext; simp
  map_smul' a x := by
    ext γ
    rw [Algebra.smul_def,MvPolynomial.algebraMap_eq,map_mul]
    simp [centre]

theorem jet_ne {p : Polys d} (hn : p ≠ 0) (ht : ord p + b ≤ t) : jet d b t p ≠ 0 := by
  intro hz
  apply Polynomial.coeff_natTrailingDegree_ne_zero.mpr (arc_ne hn)
  ext m
  rw [centred_coeff]
  split
  next he =>
    have hm : monomialDegree m + b ≤ t := he ▸ ht
    let γ : Labels d b t := ⟨⟨m,by omega⟩,hm⟩
    have h := congrFun hz γ
    simpa [jet,γ] using h
  simp

theorem jet_mul_ne {p q : Polys d} (hp : p ≠ 0) (hq : q ≠ 0)
    (ht : ord p + b + deg q ≤ t) : jet d b t (p*q) ≠ 0 := by
  apply jet_ne (mul_ne_zero hp hq)
  have he : ord (p*q) = ord p + ord q := by unfold ord; rw [map_mul,Polynomial.natTrailingDegree_mul (arc_ne hp) (arc_ne hq)]
  have hl : ord q ≤ deg q := Polynomial.natTrailingDegree_le_natDegree _
  omega

end FloorProduct.Rank
