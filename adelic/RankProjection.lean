module

public import RankTriangle
public import RankComparison

/-! Actual projection kernels at the two kinds of places. The finite
kernel is the full space of polynomial relations through the cutoff.
The real kernel consists of low-coordinate lists that can be lifted
to a relation by adding high real columns. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h d L t N r s : ℕ} (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
  (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ) (J : ℕ)

def finiteMap (d t : ℕ) :=
  Fintype.linearCombination ℚ (fun p : Fin h × Simplex d t ↦
    term (Z F z p.1) (Y A F T d) p.2.val)

theorem finite_dimension (d t : ℕ) :
    dim A F T z d t + (finrank ℚ (finiteMap A F T z d t).ker:ℝ) = h * count d t 0 := by
  have he := (finiteMap A F T z d t).finrank_range_add_finrank_ker
  rw [finiteMap,Fintype.range_linearCombination,Module.finrank_pi,Fintype.card_prod,
    Fintype.card_fin] at he
  rw [dim,count_zero,← Nat.cast_add,← Nat.cast_mul]
  exact congrArg Nat.cast he

def upper (L N t : ℕ) :=
  span ℚ (columns F (realList (L := L) (N := N) A T z e i₀) ''
    {p | t < realWeight i₀ c J p})

abbrev Low (b : Fin h → ℕ) (d t : ℕ) :=
  Σ i : Fin h, {γ : Simplex d t // monomialDegree γ.val + b i ≤ t}

theorem low_card (b : Fin h → ℕ) (d t : ℕ) :
    (Fintype.card (Low b d t) : ℝ) = ∑ i, count d t (b i) := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold count
  split
  next h =>
    let E : {γ : Simplex d t // monomialDegree γ.val + b i ≤ t} ≃ Simplex d (t-b i) :=
      { toFun := fun x ↦ ⟨x.val.val, Nat.le_sub_of_add_le x.property⟩
        invFun := fun x ↦ ⟨⟨x.val,x.property.trans (Nat.sub_le _ _)⟩,
          (Nat.le_sub_iff_add_le h).mp x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact_mod_cast Fintype.card_congr E
  next h =>
    have : IsEmpty {x : Simplex d t // monomialDegree x.val + b i ≤ t} :=
      ⟨fun x ↦ h ((Nat.le_add_left (b i) _).trans x.property)⟩
    simp

def lowValue (p : Low (bonus c J) (L+1) t) :=
  if p.1 = i₀ then Germ.coeRingHom F.toFilter
    (realMonomial A T (transformed A T L z e i₀) p.2.val.val (multiplier L e))
  else term (Z F z p.1) (fun j ↦ Y A F T (L+1) j - 1) p.2.val.val

def realMap (L N t : ℕ) :=
  Fintype.linearCombination ℚ
    ((upper A F T z e i₀ c J L N t).mkQ ∘ lowValue (L := L) (t := t) A F T z e i₀ c J)

theorem low_surjects (hT : ∀ n, 0 < T n) (ht : t + reserve L e i₀ ≤ N) :
    (coeffSpan A F T z (L+1) N).map (upper A F T z e i₀ c J L N t).mkQ ≤
      (realMap A F T z e i₀ c J L N t).range := by
  rw [realMap,Fintype.range_linearCombination,Submodule.map_le_iff_le_comap]
  let Q := upper A F T z e i₀ c J L N t
  have high (p : Index h (L+1) N (reserve L e i₀)) (hp : t < realWeight i₀ c J p) :
      Q.mkQ (columns F (realList A T z e i₀) p) = 0 :=
    (Submodule.Quotient.mk_eq_zero Q).mpr (subset_span ⟨p,hp,rfl⟩)
  apply span_rows A F T z e i₀ hT
  · intro i γ hγ hi
    rw [Submodule.mem_comap]
    by_cases hh : t < monomialDegree γ + if i = i₀ then 0 else bonus c J i
    · rw [← ordinary_germ]
      have he := high (.inl (i,⟨γ,hγ⟩)) hh
      exact he.symm ▸ zero_mem _
    have hi' : i ≠ i₀ := by
      rintro rfl
      simp only [ite_true] at hh
      simp only [ne_eq,not_true_eq_false,false_or] at hi
      omega
    rw [ite_eq_right hi'] at hh
    let p : Low (bonus c J) (L+1) t := ⟨i,⟨⟨γ,by omega⟩,le_of_not_gt hh⟩⟩
    apply subset_span
    refine ⟨p,?_⟩
    simp [p,lowValue,hi']
  · intro γ hγ
    rw [Submodule.mem_comap]
    by_cases hh : t < monomialDegree γ + bonus c J i₀
    · have he := high (.inr ⟨⟨γ,by omega⟩,hγ⟩) hh
      exact he.symm ▸ zero_mem _
    let p : Low (bonus c J) (L+1) t := ⟨i₀,⟨⟨γ,by omega⟩,le_of_not_gt hh⟩⟩
    apply subset_span
    exact ⟨p,by simp [lowValue,p]⟩

theorem real_dimension (hT : ∀ n, 0 < T n) (ht : t + reserve L e i₀ ≤ N) :
    dim A F T z (L+1) N - topRank A F T z e i₀ c J L N t +
      (finrank ℚ (realMap A F T z e i₀ c J L N t).ker:ℝ) ≤
      ∑ i, count (L+1) t (bonus c J i) := by
  let U := coeffSpan A F T z (L+1) N
  let V := upper A F T z e i₀ c J L N t
  let f := V.mkQ.comp U.subtype
  let g := realMap A F T z e i₀ c J L N t
  have hU : Module.Finite ℚ U := Module.Finite.span_of_finite _ (Set.finite_range _)
  have hV : Module.Finite ℚ V := Module.Finite.span_of_finite _ ((Set.toFinite _).image _)
  have hf : f.ker.map U.subtype ≤ V := by
    rintro _ ⟨u,hu,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero V).mp (LinearMap.mem_ker.mp hu)
  have hk := Submodule.finrank_mono hf
  rw [Submodule.finrank_map_subtype_eq] at hk
  have hm : f.range ≤ g.range := by
    rw [show f = V.mkQ.comp U.subtype by rfl, LinearMap.range_comp, range_subtype]
    exact low_surjects A F T z e i₀ c J hT ht
  have h₁ := Submodule.finrank_mono hm
  have h₂ := f.finrank_range_add_finrank_ker
  have h₃ := g.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₃
  rw [← low_card,sub_add_eq_add_sub,sub_le_iff_le_add]
  change (finrank ℚ U:ℝ) + finrank ℚ g.ker ≤ _ + finrank ℚ V
  rw [← h₂,← h₃]
  push_cast
  linarith only [(Nat.cast_le.mpr hk : (finrank ℚ f.ker : ℝ) ≤ finrank ℚ V),
    (Nat.cast_le.mpr h₁ : (finrank ℚ f.range : ℝ) ≤ finrank ℚ g.range)]

end FloorProduct.Rank
