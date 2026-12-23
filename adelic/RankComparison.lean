module

public import RankPieces

/-! From the two projection inequalities to RankEstimates, with the
cutoff error and all changes in dimension accounted for. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Finset Filter Topology Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h L r s J C : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ} {e : Profile h} {c : Fin h → ℤ} {i₀ : Fin h} {B H : ℝ}

def shifts {s : ℕ} (L t : ℕ) (a : Fin s → ℕ) : ℝ :=
  ∑ i, (count (L+1) t 0 - count (L+1) t (a i))

theorem shifts_bounds (L t : ℕ) (a : Fin s → ℕ) :
    0 ≤ shifts L t a ∧ shifts L t a ≤ (∑ i, (a i:ℝ)) * ((t:ℝ)+1)^L := by
  rw [shifts, sum_mul]
  exact ⟨sum_nonneg fun i _ ↦ (shell_bound L t (a i)).1,
    sum_le_sum fun i _ ↦ (shell_bound L t (a i)).2⟩

theorem sum_shifts (L N : ℕ) (a : Fin s → ℕ) :
    (∑ i, (a i:ℝ)) * count (L+1) N 0 - (∑ i, (a i:ℝ)^2) * ((N:ℝ)+1)^L ≤
      ∑ t ∈ range (N+1), shifts L t a ∧
    ∑ t ∈ range (N+1), shifts L t a ≤ (∑ i, (a i:ℝ)) * count (L+1) N 0 := by
  unfold shifts
  rw [sum_comm,sum_mul,sum_mul,← sum_sub_distrib]
  exact ⟨sum_le_sum fun i _ ↦ (sum_shift_bounds L N (a i)).1,
    sum_le_sum fun i _ ↦ (sum_shift_bounds L N (a i)).2⟩

/-- At the finite places this is precisely the upper bound on the
dimension of the polynomial relations up to degree t. The intended a
are the degrees of the successive projected gcds. -/
def FiniteRanks (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
    (L r : ℕ) (a : Fin s → ℕ) : Prop :=
  ∀ t, (r:ℝ) * count (L+1) t 0 + shifts L t a ≤ dim A F T z (L+1) t

/-- At the real place the dual bound is on the codimension after the
high terms are retained. A fixed top strip C is allowed. The intended
a' are the centred orders of the projected gcds plus the bonuses. -/
def RealRanks (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
    (e : Profile h) (i₀ : Fin h) (c : Fin h → ℤ) (J L r : ℕ)
    (a' : Fin s → ℕ) (C : ℕ) (H : ℝ) : Prop :=
  ∀ N, ∀ t ≤ N,
    dim A F T z (L+1) (N+C) - topRank A F T z e i₀ c J L (N+C) t ≤
      r * count (L+1) t 0 + shifts L t a' - shifts L t (bonus c J) + H * ((N:ℝ)+1)^(L-1)

private theorem rank_mono {N t : ℕ} (ht : t ≤ N) (d : ℕ) :
    dim A F T z d t ≤ dim A F T z d N := by
  have : Module.Finite ℚ (coeffSpan A F T z d N) := by
    unfold coeffSpan piece
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  apply Nat.cast_le.mpr
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨⟨i,γ⟩,rfl⟩
  exact term_mem _ _ i (γ.property.trans ht)

variable {a a' : Fin s → ℕ}

theorem dimension_bounds (hf : FiniteRanks A F T z L r a)
    (hr : RealRanks A F T z e i₀ c J L r a' C H) (hH : 0 ≤ H) :
    ∃ D : ℝ, ∀ N : ℕ, 0 ≤ dim A F T z (L+1) (N+C) - r * count (L+1) N 0 ∧
      dim A F T z (L+1) (N+C) - r * count (L+1) N 0 ≤ D * ((N:ℝ)+1)^L := by
  let D := ((h:ℝ)+1) * (C+univ.sup (bonus c J) : ℕ) * ((C:ℝ)+1)^L
  refine ⟨D+(∑ i,(a' i:ℝ))+H, fun N ↦ ⟨?_,?_⟩⟩
  · have hm : dim A F T z (L+1) N ≤ dim A F T z (L+1) (N+C) :=
      rank_mono (Nat.le_add_right _ _) _
    linarith only [hf N,hm,(shifts_bounds L N a).1]
  · have ht : topRank A F T z e i₀ c J L (N+C) N ≤ D * ((N:ℝ)+1)^L :=
      top_bound A F T z e i₀ c _ _ _ _
    have hh := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ N+1) (Nat.sub_le L 1)) hH
    linarith only [hr N N le_rfl,ht,hh,(shifts_bounds L N a').2,(shifts_bounds L N (bonus c J)).1]

theorem excess_bounds (hT : ∀ n, 0 < T n) (hB : B ≤ J) (hc : ∀ i, c i ≤ (J:ℤ))
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hf : FiniteRanks A F T z L r a)
    (hr : RealRanks A F T z e i₀ c J L r a' C H)
    {D gap : ℝ} (hu : ∀ N : ℕ, dim A F T z (L+1) (N+C) - r * count (L+1) N 0 ≤
      D * ((N:ℝ)+1)^L)
    (hg : r * (J:ℝ) - gap ≤
      (∑ i, (a i:ℝ)) + (∑ i, (bonus c J i:ℝ)) - ∑ i, (a' i:ℝ)) :
    ∃ E : ℝ, ∀ N : ℕ, (r * (J:ℝ) - gap) * count (L+1) N 0 - E * ((N:ℝ)+1)^L ≤
      (test A F T z e i₀ c hT hB hc L (N+C)).excess := by
  let U := C + univ.sup (bonus c J) - 1
  let E := (∑ i,(a i:ℝ)^2) + (∑ i,(bonus c J i:ℝ)^2) + H
  refine ⟨E+(U:ℝ)*D, fun N ↦ ?_⟩
  let P := test A F T z e i₀ c hT hB hc L (N+C)
  let f := fun t ↦ (P.high t : ℝ) + P.low t - P.dim
  have hmain : (r * (J:ℝ) - gap) * count (L+1) N 0 - E * ((N:ℝ)+1)^L ≤
      ∑ t ∈ range (N+1), f t := by
    have h : ∑ t ∈ range (N+1), (shifts L t a + shifts L t (bonus c J) -
        shifts L t a' - H * ((N:ℝ)+1)^(L-1)) ≤ ∑ t ∈ range (N+1), f t := by
      apply sum_le_sum
      intro t ht
      have htn := Nat.le_of_lt_succ (mem_range.mp ht)
      unfold f P
      rw [low_test A F T z e i₀ c hT hB hc L (htn.trans (Nat.le_add_right N C)),
        dim_test, high_test]
      linarith only [hr N t htn,hf t]
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,card_range,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_left_comm ((N:ℝ)+1) H,
      ← pow_succ',Nat.sub_add_cancel hL] at h
    unfold E
    linarith only [h,(sum_shifts L N a).1,(sum_shifts L N (bonus c J)).1,
      (sum_shifts L N a').2,mul_le_mul_of_nonneg_right hg (count_nonneg (L+1) N 0)]
  have htail : -((U:ℝ)*D) * ((N:ℝ)+1)^L ≤ ∑ j ∈ range U, f (N+1+j) := by
    calc
      _ = ∑ _ ∈ range U, -(D * ((N:ℝ)+1)^L) := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have ht : (P.low N : ℝ) ≤ P.low (N+1+j) := by
          let := P.finite
          have : Module.Finite ℚ ↥(span ℚ (columns F P.x '' {j' | monomialDegree (P.γ j') ≤ N+1+j})) :=
            Module.Finite.span_of_finite _ ((Set.toFinite _).image _)
          unfold PolynomialTest.low
          apply Nat.cast_le.mpr
          apply Submodule.finrank_mono
          apply span_mono
          apply Set.image_mono
          exact fun i hi ↦ (show monomialDegree (P.γ i) ≤ N from hi).trans (by omega)
        have hh : (P.low N : ℝ) = dim A F T z (L+1) N :=
          low_test A F T z e i₀ c hT hB hc L (Nat.le_add_right N C)
        have hd : (P.dim : ℝ) = dim A F T z (L+1) (N+C) := dim_test A F T z e i₀ c hT hB hc _ _
        unfold f
        linarith only [ht,hh,hd,hu N,hf N,(shifts_bounds L N a).1,Nat.cast_nonneg (α := ℝ) (P.high (N+1+j))]
  have hk : P.k = N+1+U := by
    change N+C+univ.sup (bonus c J) = _
    unfold U
    omega
  change _ ≤ ∑ t ∈ range P.k, f t
  rw [hk,sum_range_add]
  linarith only [hmain,htail]

/-- Assemble the concrete polynomial tests. Only the two projected
rank bounds and their degree/order totals enter. -/
theorem rank_estimates (hT : ∀ n, 0 < T n) (hB : B ≤ J) (hc : ∀ i, c i ≤ (J:ℤ))
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hH : 0 ≤ H)
    (hf : FiniteRanks A F T z L r a)
    (hr : RealRanks A F T z e i₀ c J L r a' C H)
    {gap : ℝ} (hg : r * (J:ℝ) - gap ≤
      (∑ i, (a i:ℝ)) + (∑ i, (bonus c J i:ℝ)) - ∑ i, (a' i:ℝ)) :
    RankEstimates A F T z L e i₀ c B r gap := by
  obtain ⟨D,hD⟩ := dimension_bounds hf hr hH
  obtain ⟨E,hE⟩ := excess_bounds hT hB hc hL hC hf hr (fun N ↦ (hD N).2) hg
  refine ⟨J, fun n ↦ test A F T z e i₀ c hT hB hc L (stride L*n+C),
    fun n ↦ count (L+1) (stride L*n) 0, Eventually.of_forall (fun _ ↦ count_pos _ _), ?_, ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun n ↦ ?_) (relative_error L D)
    have hb := count_pos (L+1) (stride L*n)
    obtain ⟨h₁,h₂⟩ := hD (stride L*n)
    rw [dim_test,Real.norm_eq_abs,div_sub' hb.ne',abs_div,abs_of_pos hb,mul_comm _ (r:ℝ),abs_of_nonneg h₁]
    exact div_le_div_of_nonneg_right h₂ hb.le
  · intro ε hε
    filter_upwards [(relative_error L E).eventually_lt_const hε] with n hn
    have hb := count_pos (L+1) (stride L*n)
    apply (le_div_iff₀ hb).mpr
    rw [sub_mul]
    exact (sub_le_sub_left ((div_lt_iff₀ hb).mp hn).le _).trans (hE _)

end FloorProduct.Rank
