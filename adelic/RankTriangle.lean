module

public import RankPieces

/-! The cleared first row has diagonal coefficient one at the centre.
Descending induction at the distinguished coordinate therefore works
even before taking the quotient by the polynomial relations. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h d L N : ℕ}

section
variable {G : Type*} [CommRing G] [Algebra ℚ G]

/-- Shift a multiplier to the centre. Its constant term is one. -/
theorem leading (P : Submodule ℚ G) (z : G) (y : Fin d → G) (α γ : Fin d → ℕ)
    (hm : ∀ δ, monomialDegree γ < monomialDegree δ →
      monomialDegree δ ≤ monomialDegree γ + monomialDegree α →
      term z (fun j ↦ y j - 1) δ ∈ P) :
    term (term z y α) (fun j ↦ y j - 1) γ - term z (fun j ↦ y j - 1) γ ∈ P := by
  let x := fun j ↦ y j - 1
  let a : Filtration.Box (Fin d) (monomialDegree α) :=
    fun j ↦ ⟨α j, Nat.lt_succ_of_le (le_degree α j)⟩
  let g := fun _ : Unit ↦ term z x γ
  have hx : ∀ j, y j = x j + algebraMap ℚ G 1 := by simp [x]
  have he : term (term z y α) x γ = Filtration.columns (monomialDegree α) g y ((),a) := by
    simp only [Filtration.columns,g,term,a]
    ring
  change term (term z y α) x γ - term z x γ ∈ P
  rw [he,Filtration.columns_translate g hx,← sum_erase_add _ _ (mem_univ (0 : Filtration.Box
    (Fin d) (monomialDegree α)))]
  have ht : Filtration.translateEntry 1 a 0 = 1 := by simp [Filtration.translateEntry]
  rw [ht,one_smul,Filtration.columns_zero,show g () = term z x γ by rfl,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro b hb
  by_cases h : Filtration.translateEntry 1 a b = 0
  · rw [h, zero_smul]; exact zero_mem _
  apply Submodule.smul_mem
  let β := fun i ↦ (b i).val
  have hb₀ : 0 < monomialDegree β := by
    by_contra! hn
    apply (mem_erase.mp hb).1
    exact funext fun i ↦ Fin.ext (Nat.eq_zero_of_le_zero ((le_degree β i).trans hn))
  have hba : β ≤ α := fun i ↦ (Filtration.translateEntry_ne_zero one_ne_zero |>.mp h) i
  have hv := hm (γ+β) (by rw [degree_add]; omega)
    (by rw [degree_add]; exact Nat.add_le_add_left (degree_mono hba) _)
  simpa only [Filtration.columns,g,x,term,Pi.add_apply,pow_add,prod_mul_distrib,
    mul_assoc,β] using hv

end

variable (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
  (e : Profile h) (i₀ : Fin h)

/-- The extra real column contains the distinguished coordinate with
coefficient a monomial specializing to one. -/
theorem first_expand (hT : ∀ n, 0 < T n) (γ : Fin (L+1) → ℕ) :
    Germ.coeRingHom F.toFilter
      (realMonomial A T (transformed A T L z e i₀) γ (multiplier L e)) =
    ∑ i, term (term (Z F z i) (Y A F T (L+1)) (powers L e i₀ i))
      (fun j ↦ Y A F T (L+1) j - 1) γ := by
  let u := fun n ↦ ∏ j, (blockPoint A T (L+1) n j - 1) ^ γ j
  have hh : realMonomial A T (transformed A T L z e i₀) γ (multiplier L e) =
      (∑ i, monomialColumn A T z i (powers L e i₀ i)) * u := by
    funext n
    simp only [u,realMonomial,cleared_first A T z hT,Pi.mul_apply,Finset.sum_apply]
  have he : Germ.coeRingHom F.toFilter u = ∏ j, (Y A F T (L+1) j - 1)^γ j := by
    let a := fun j (n : ℕ) ↦ blockPoint A T (L+1) n j
    have hu : u = ∏ j, (a j - 1) ^ γ j := by funext n; simp [a,u]
    rw [hu,map_prod]
    simp only [map_pow,map_sub,map_one]
    rfl
  rw [hh,map_mul,he,map_sum,sum_mul]
  exact sum_congr rfl fun i _ ↦ by rw [monomial_germ]; rfl

theorem span_rows (hT : ∀ n, 0 < T n)
    (P : Submodule ℚ (Germ F.toFilter ℚ))
    (ho : ∀ (i : Fin h) (γ : Fin (L+1) → ℕ), monomialDegree γ ≤ N →
      (i ≠ i₀ ∨ N < monomialDegree γ + reserve L e i₀) →
      term (Z F z i) (fun j ↦ Y A F T (L+1) j - 1) γ ∈ P)
    (hf : ∀ γ : Fin (L+1) → ℕ, monomialDegree γ + reserve L e i₀ ≤ N →
      Germ.coeRingHom F.toFilter
        (realMonomial A T (transformed A T L z e i₀) γ (multiplier L e)) ∈ P) :
    coeffSpan A F T z (L+1) N ≤ P := by
  rw [coeffSpan,← piece_shift]
  apply span_le.mpr
  rintro _ ⟨⟨i,γ⟩,rfl⟩
  dsimp only
  by_cases hi : i = i₀
  · subst i
    generalize hd : N - monomialDegree γ.val = k
    induction k using Nat.strong_induction_on generalizing γ with
    | h k ih =>
      by_cases hγ : monomialDegree γ.val + reserve L e i₀ ≤ N
      · have hx := hf γ.val hγ
        rw [first_expand A F T z e i₀ hT, ← sum_erase_add _ _ (mem_univ i₀)] at hx
        have hl (i : Fin h) :
            term (term (Z F z i) (Y A F T (L+1)) (powers L e i₀ i))
              (fun j ↦ Y A F T (L+1) j - 1) γ.val -
            term (Z F z i) (fun j ↦ Y A F T (L+1) j - 1) γ.val ∈ P := by
          apply leading
          intro δ hδ htop
          have h₁ : monomialDegree (powers L e i₀ i) ≤ reserve L e i₀ :=
            le_sup (f := fun l ↦ monomialDegree (powers L e i₀ l)) (mem_univ i)
          by_cases h : i = i₀
          · subst i
            exact ih (N-monomialDegree δ) (by omega) ⟨δ,by omega⟩ rfl
          exact ho i δ (by omega) (Or.inl h)
        have her : ∑ j ∈ univ.erase i₀,
            term (term (Z F z j) (Y A F T (L+1)) (powers L e i₀ j))
              (fun l ↦ Y A F T (L+1) l - 1) γ.val ∈ P := by
          apply P.sum_mem
          intro j hj
          simpa using P.add_mem (hl j) (ho j γ.val γ.property (Or.inl (mem_erase.mp hj).1))
        have hm := P.sub_mem hx her
        rw [add_sub_cancel_left] at hm
        simpa using P.sub_mem hm (hl i₀)
      exact ho i₀ γ.val γ.property (Or.inr (by omega))
  exact ho i γ.val γ.property (Or.inl hi)

end FloorProduct.Rank
