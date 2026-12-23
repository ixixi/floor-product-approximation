module

public import RankColumns

/-! Polynomial tests with the true coordinates and fixed Laurent ratios.
Real columns include both the ordinary centred monomials and the cleared
first row in the interior. Repeated original columns do not change either
finite-place span, and no basis change is necessary at the top. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h d L N : ℕ} (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
  (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h)

def Y (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (d : ℕ) (j : Fin d) :=
  Germ.coeRingHom F.toFilter (fun n ↦ blockPoint A T d n j)

def Z (F : Ultrafilter ℕ) (z : ℕ → Fin h → ℤ) (i : Fin h) :=
  Germ.coeRingHom F.toFilter (fun n ↦ (z n i : ℚ))

def coeffSpan (d N : ℕ) := piece (Z F z) (Y A F T d) N

theorem monomial_germ (i : Fin h) (γ : Fin d → ℕ) :
    Germ.coeRingHom F.toFilter (monomialColumn A T z i γ) =
      term (Z F z i) (Y A F T d) γ := by
  let a := fun j (n : ℕ) ↦ blockPoint A T d n j
  have he : monomialColumn A T z i γ =
      (fun n ↦ (z n i : ℚ)) * (∏ j, a j ^ γ j) := by
    funext n
    simp [monomialColumn,a]
  rw [he, map_mul, map_prod]
  simp only [map_pow]
  rfl

private theorem real_germ (u : ℕ → ℚ) (γ β : Fin d → ℕ) :
    Germ.coeRingHom F.toFilter (realMonomial A T u γ β) =
      term (term (Germ.coeRingHom F.toFilter u) (Y A F T d) β)
        (fun j ↦ Y A F T d j - 1) γ := by
  let a := fun j (n : ℕ) ↦ blockPoint A T d n j
  have he : realMonomial A T u γ β = u * (∏ j, a j ^ β j) * ∏ j, (a j - 1) ^ γ j := by
    funext n
    simp [realMonomial,a]
  rw [he,map_mul,map_mul,map_prod,map_prod]
  simp only [map_pow,map_sub,map_one]
  rfl

theorem ordinary_germ (i : Fin h) (γ : Fin d → ℕ) :
    Germ.coeRingHom F.toFilter (realMonomial A T (fun n ↦ (z n i : ℚ)) γ 0) =
      term (Z F z i) (fun j ↦ Y A F T d j - 1) γ := by
  rw [real_germ]
  simp [term,Z]

/-- Weight reserved to clear the Laurent ratios in the first row. -/
def reserve (L : ℕ) (e : Profile h) (i₀ : Fin h) :=
  univ.sup fun i ↦ monomialDegree (powers L e i₀ i)

theorem first_mem (hT : ∀ n, 0 < T n) {γ : Fin (L+1) → ℕ}
    (hγ : monomialDegree γ + reserve L e i₀ ≤ N) :
    Germ.coeRingHom F.toFilter
      (realMonomial A T (transformed A T L z e i₀) γ (multiplier L e)) ∈
      coeffSpan A F T z (L+1) N := by
  have h : term (Germ.coeRingHom F.toFilter (transformed A T L z e i₀))
      (Y A F T (L+1)) (multiplier L e) =
      ∑ i, term (Z F z i) (Y A F T (L+1)) (powers L e i₀ i) := by
    simp_rw [← monomial_germ]
    rw [← map_sum]
    let u := transformed A T L z e i₀
    let a := fun j (n : ℕ) ↦ blockPoint A T (L+1) n j
    have he : ∑ i, monomialColumn A T z i (powers L e i₀ i) =
        u * ∏ j, a j ^ multiplier L e j := by
      funext n
      simpa [u,a] using (cleared_first A T z hT n L e i₀).symm
    rw [he,map_mul,map_prod]
    simp only [map_pow]
    rfl
  rw [real_germ,h,term,sum_mul]
  apply Submodule.sum_mem
  intro i _
  refine mixed_mem (Z F z) (neg_ne_zero.mpr one_ne_zero) (fun j ↦ by simp [sub_eq_add_neg])
    i (α := powers L e i₀ i) (γ := γ) ?_
  have hh : monomialDegree (powers L e i₀ i) ≤ reserve L e i₀ :=
    le_sup (f := fun l ↦ monomialDegree (powers L e i₀ l)) (mem_univ i)
  omega

abbrev Index (h d N C : ℕ) :=
  (Fin h × Simplex d N) ⊕ {γ : Simplex d N // monomialDegree γ.val + C ≤ N}

variable {C : ℕ}

def slot (i₀ : Fin h) (p : Index h d N C) : Fin h × Simplex d N :=
  Sum.elim id (fun γ ↦ (i₀,γ.val)) p

def realList (p : Index h (L+1) N (reserve L e i₀)) : ℕ → ℚ :=
  match p with
  | .inl (i,γ) => realMonomial A T (fun n ↦ z n i) γ.val 0
  | .inr γ => realMonomial A T (transformed A T L z e i₀) γ.val.val (multiplier L e)

theorem same_real (hT : ∀ n, 0 < T n) (L N : ℕ) :
    span ℚ (Set.range (columns F (realList (L := L) (N := N) A T z e i₀))) =
      coeffSpan A F T z (L+1) N := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨i,γ⟩ | γ,rfl⟩
    · change Germ.coeRingHom F.toFilter (realMonomial A T (fun n ↦ (z n i:ℚ)) γ.val 0) ∈ _
      rw [ordinary_germ, coeffSpan, ← piece_shift]
      exact term_mem _ _ _ γ.property
    · exact first_mem A F T z e i₀ hT γ.property
  · rw [coeffSpan,← piece_shift]
    apply span_le.mpr
    rintro _ ⟨⟨i,γ⟩,rfl⟩
    dsimp only
    rw [← ordinary_germ]
    exact subset_span ⟨.inl (i,γ),rfl⟩

def finiteList (p : Index h d N C) :=
  monomialColumn A T z (slot i₀ p).1 (slot i₀ p).2.val

theorem same_finite (d N C : ℕ) :
    span ℚ (Set.range (columns F (finiteList (d := d) (N := N) (C := C) A T z i₀))) =
      coeffSpan A F T z d N := by
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨p,rfl⟩
    change Germ.coeRingHom F.toFilter (monomialColumn A T z (slot i₀ p).1 (slot i₀ p).2.val) ∈ _
    rw [monomial_germ]
    exact term_mem _ _ _ (slot i₀ p).2.property
  · apply span_le.mpr
    rintro _ ⟨⟨i,γ⟩,rfl⟩
    dsimp only
    rw [← monomial_germ]
    exact subset_span ⟨.inl (i,γ),rfl⟩

def bonus (c : Fin h → ℤ) (J : ℕ) (i : Fin h) := ((J:ℤ)-c i).toNat

def realWeight (c : Fin h → ℤ) (J : ℕ) (p : Index h d N C) : ℕ :=
  match p with
  | .inl (i,γ) => monomialDegree γ.val + if i = i₀ then 0 else bonus c J i
  | .inr γ => monomialDegree γ.val.val + bonus c J i₀

variable (c : Fin h → ℤ) {B : ℝ} {J : ℕ} (hT : ∀ n, 0 < T n) (hB : B ≤ J)
  (hc : ∀ i, c i ≤ (J:ℤ))

/-- All columns of a concrete test, at every cutoff N, for the same J. -/
def test (L N : ℕ) : PolynomialTest A F T z L e i₀ c B J where
  ι := Index h (L+1) N (reserve L e i₀)
  i p := (slot i₀ p).1
  γ p := (slot i₀ p).2.val
  y := realList A T z e i₀
  w := realWeight i₀ c J
  k := N + univ.sup (bonus c J)
  hd p := (slot i₀ p).2.property.trans (Nat.le_add_right _ _)
  hw p := by
    rcases p with ⟨i,γ⟩ | γ
    · apply Nat.add_le_add γ.property
      split
      · exact Nat.zero_le _
      · exact le_sup (f := bonus c J) (mem_univ i)
    · exact Nat.add_le_add γ.val.property (le_sup (f := bonus c J) (mem_univ i₀))
  same := (same_real A F T z e i₀ hT L N).trans (same_finite A F T z i₀ _ _ _).symm
  shape p := by
    have he (i : Fin h) : (bonus c J i : ℝ) = (J:ℝ) - c i := by
      rw [bonus,← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (hc i)),
        Int.cast_sub,Int.cast_natCast]
    rcases p with ⟨i,γ⟩ | γ
    · refine ⟨.coordinate i,γ.val,0,rfl,?_⟩
      rw [Row.cost,realWeight,Nat.cast_add]
      split
      · rw [Nat.cast_zero]
        linarith
      · rw [he]
        linarith
    · refine ⟨.first,γ.val.val,multiplier L e,rfl,?_⟩
      rw [Row.cost,realWeight,Nat.cast_add,he]
      linarith

end FloorProduct.Rank
