module

public import RankTest
public import RankGrowth

/-! Filtered pieces of the concrete test. At the finite places the rank
below t is independent of the cutoff N ≥ t. At the real place the
entire top strip costs only a boundary term, with no hypothesis about
the ranks of the relation module. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h d L N C : ℕ} (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ)
  (z : ℕ → Fin h → ℤ) (e : Profile h) (i₀ : Fin h)
  (c : Fin h → ℤ) {B : ℝ} {J : ℕ} (hT : ∀ n, 0 < T n) (hB : B ≤ J)
  (hc : ∀ i, c i ≤ (J:ℤ))

def dim (d N : ℕ) : ℝ := finrank ℚ (coeffSpan A F T z d N)

def topRank (J L N t : ℕ) : ℝ :=
  finrank ℚ (span ℚ (columns F (realList (L := L) (N := N) A T z e i₀) ''
    {p | t < realWeight i₀ c J p}))

theorem dim_test (L N : ℕ) :
    ((test A F T z e i₀ c hT hB hc L N).dim : ℝ) = dim A F T z (L+1) N := by
  rw [dim,← same_finite A F T z i₀ _ _ (reserve L e i₀)]
  rfl

theorem low_test {t N : ℕ} (L : ℕ) (ht : t ≤ N) :
    ((test A F T z e i₀ c hT hB hc L N).low t : ℝ) = dim A F T z (L+1) t := by
  let P := test A F T z e i₀ c hT hB hc L N
  have he : span ℚ (columns F P.x '' {j | monomialDegree (P.γ j) ≤ t}) =
      coeffSpan A F T z (L+1) t := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨p,hp,rfl⟩
      change Germ.coeRingHom F.toFilter (monomialColumn A T z (P.i p) (P.γ p)) ∈ _
      rw [monomial_germ]
      exact term_mem _ _ _ hp
    · apply span_le.mpr
      rintro _ ⟨⟨i,γ⟩,rfl⟩
      dsimp only
      rw [← monomial_germ]
      let p : Index h (L+1) N (reserve L e i₀) := .inl (i,⟨γ.val,γ.property.trans ht⟩)
      exact subset_span ⟨p,γ.property,rfl⟩
  rw [dim,← he]
  rfl

theorem high_test (L N t : ℕ) :
    ((test A F T z e i₀ c hT hB hc L N).high t : ℝ) =
      topRank A F T z e i₀ c J L N t := rfl

private theorem shell_entries (d N C t J : ℕ) :
    Fintype.card {p : Index h d (t+N) C // t < realWeight i₀ c J p} ≤
      Fintype.card ((Option (Fin h)) ×
        {x : Simplex d (t+N) // ¬ (monomialDegree x.val + (N+univ.sup (bonus c J)) ≤ t+N)}) := by
  let g : Index h d (t+N) C → Option (Fin h) × Simplex d (t+N) :=
    Sum.elim (fun p ↦ (some p.1,p.2)) (fun x ↦ (none,x.val))
  have hg : Function.Injective g := by
    rintro (⟨i,x⟩|x) (⟨j,y⟩|y) hh <;> simp [g] at hh ⊢
    · exact hh
    · exact Subtype.ext hh
  have hb (p : Index h d (t+N) C) :
      realWeight i₀ c J p ≤ monomialDegree (g p).2.val + univ.sup (bonus c J) := by
    rcases p with ⟨i,x⟩|x
    · simp only [g,Sum.elim_inl,realWeight]
      apply Nat.add_le_add_left
      split
      · exact Nat.zero_le _
      · exact le_sup (f := bonus c J) (mem_univ i)
    · exact Nat.add_le_add_left (le_sup (f := bonus c J) (mem_univ i₀)) _
  apply Fintype.card_le_of_injective (fun p ↦ ((g p.val).1, ⟨(g p.val).2,by
    have := p.property.trans_le (hb p.val)
    omega⟩))
  intro p q hpq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj hpq
  exact Subtype.ext (hg (Prod.ext h₁ (congrArg Subtype.val h₂)))

theorem top_bound (J L t C : ℕ) :
    topRank A F T z e i₀ c J L (t+C) t ≤
      ((h:ℝ)+1) * (C+univ.sup (bonus c J) : ℕ) * ((C:ℝ)+1)^L * ((t:ℝ)+1)^L := by
  let s := {p : Index h (L+1) (t+C) (reserve L e i₀) | t < realWeight i₀ c J p}
  have hcard : topRank A F T z e i₀ c J L (t+C) t ≤ Fintype.card s := by
    unfold topRank
    rw [Set.image_eq_range]
    exact Nat.cast_le.mpr (finrank_range_le_card _)
  have he := shell_entries i₀ c (L+1) C (reserve L e i₀) t J
  rw [Fintype.card_prod,Fintype.card_option,Fintype.card_fin] at he
  apply (hcard.trans (Nat.cast_le.mpr he)).trans
  rw [Nat.cast_mul,← shell_count,Nat.cast_add h,Nat.cast_one]
  have ht : (((t+C:ℕ):ℝ)+1) ≤ ((C:ℝ)+1)*((t:ℝ)+1) := by
    push_cast
    nlinarith [show 0 ≤ (C:ℝ) * (t:ℝ) by positivity]
  rw [mul_assoc,mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left ((shell_bound L _ _).2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht _) (by positivity)))
    (by positivity)

end FloorProduct.Rank
