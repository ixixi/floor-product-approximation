module

public import RankColumns

/-! Weighted monomial counts for the arithmetic comparison. Every
translation of the cutoff is allowed, even into negative degrees. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Finset Filter Topology
open scoped Classical

/-- B(t-a) with B of negative arguments set to zero. -/
def count (d t a : ℕ) : ℝ :=
  if a ≤ t then (Fintype.card (Simplex d (t-a)) : ℝ) else 0

theorem count_zero (d t : ℕ) : count d t 0 = Fintype.card (Simplex d t) := by simp [count]

theorem count_nonneg (d t a : ℕ) : 0 ≤ count d t a := by unfold count; split <;> positivity

theorem count_pos (d t : ℕ) : 0 < count d t 0 := by
  rw [count_zero]
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0,by simp [monomialDegree]⟩⟩)

theorem shell_count (L t a : ℕ) :
    count (L+1) t 0 - count (L+1) t a =
      Fintype.card {x : Simplex (L+1) t // ¬ (monomialDegree x.val + a ≤ t)} := by
  let low := fun x : Simplex (L+1) t ↦ monomialDegree x.val + a ≤ t
  have hl : (Fintype.card {x // low x} : ℝ) = count (L+1) t a := by
    unfold count
    split
    next h =>
      let E : {x // low x} ≃ Simplex (L+1) (t-a) :=
        { toFun := fun x ↦ ⟨x.val.val, Nat.le_sub_of_add_le x.property⟩
          invFun := fun x ↦ ⟨⟨x.val,x.property.trans (Nat.sub_le _ _)⟩,
            (Nat.le_sub_iff_add_le h).mp x.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      exact_mod_cast Fintype.card_congr E
    next h =>
      have h0 : IsEmpty {x // low x} :=
        ⟨fun x ↦ h ((Nat.le_add_left a _).trans x.property)⟩
      simp
  have he : count (L+1) t 0 - count (L+1) t a =
      (Fintype.card {x // ¬low x} : ℝ) := by
    rw [count_zero,← hl,Fintype.card_subtype_compl,Nat.cast_sub (Fintype.card_subtype_le low)]
  exact he

/-- A shift by a cuts away at most a points on each line parallel to
the first axis, which has weight one. -/
theorem shell_bound (L t a : ℕ) :
    0 ≤ count (L+1) t 0 - count (L+1) t a ∧
    count (L+1) t 0 - count (L+1) t a ≤ a * ((t:ℝ)+1)^L := by
  let low := fun x : Simplex (L+1) t ↦ monomialDegree x.val + a ≤ t
  rw [shell_count]
  refine ⟨by positivity,?_⟩
  let f : {x // ¬low x} → Fin a × (Fin L → Fin (t+1)) := fun x ↦
    (⟨t - monomialDegree x.val.val, by
      have h := x.property
      have := x.val.property
      unfold low at h
      omega⟩, fun i ↦ ⟨x.val.val i.succ, Nat.lt_succ_of_le
        ((le_degree x.val.val _).trans x.val.property)⟩)
  have hi : Function.Injective f := by
    rintro ⟨⟨x,hx⟩,h⟩ ⟨⟨y,hy⟩,h'⟩ heq
    have hh : t - monomialDegree x = t - monomialDegree y := congrArg (fun u ↦ u.1.val) heq
    have ha (i : Fin L) : x i.succ = y i.succ := congrArg (fun u ↦ (u.2 i).val) heq
    have hd : monomialDegree x = monomialDegree y := by omega
    simp only [monomialDegree, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, ha] at hd
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Fin.cases (by dsimp; omega) ha i
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] at h
  exact_mod_cast h

/-- Sum of the first differences through t=N. The equality is exact. -/
theorem sum_shift (d N a : ℕ) :
    ∑ t ∈ range (N+1), (count d t 0 - count d t a) =
      ∑ j ∈ range a, count d N j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ _ a,← ih, sum_sub_distrib, sum_sub_distrib]
    have h : ∑ t ∈ range (N+1), count d t (a+1) = ∑ t ∈ range N, count d t a := by
      rw [sum_range_succ']
      simp [count]
    rw [h,sum_range_succ (fun t ↦ count d t a)]
    ring

theorem sum_shift_bounds (L N a : ℕ) :
    (a:ℝ) * count (L+1) N 0 - a^2 * ((N:ℝ)+1)^L ≤
      ∑ t ∈ range (N+1), (count (L+1) t 0 - count (L+1) t a) ∧
    ∑ t ∈ range (N+1), (count (L+1) t 0 - count (L+1) t a) ≤
      (a:ℝ) * count (L+1) N 0 := by
  rw [sum_shift]
  have h := fun j ↦ shell_bound L N j
  constructor
  · calc
      _ = ∑ _ ∈ range a, (count (L+1) N 0 - a * ((N:ℝ)+1)^L) := by simp; ring
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        apply sub_le_comm.mp
        exact (h j).2.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (mem_range.mp hj).le) (by positivity))
  · simpa using (sum_le_sum (s := range a) (f := fun j ↦ count (L+1) N j)
      (g := fun _ ↦ count (L+1) N 0) (fun j _ ↦ sub_nonneg.mp (h j).1))

/-- A box inside the simplex. -/
def stride (L : ℕ) := ∑ j : Fin (L+1), 3^j.val

theorem stride_pos (L : ℕ) : 0 < stride L :=
  sum_pos (fun _ _ ↦ by positivity) univ_nonempty

theorem count_lower (L n : ℕ) :
    ((n:ℝ)+1)^(L+1) ≤ count (L+1) (stride L * n) 0 := by
  let f : (Fin (L+1) → Fin (n+1)) → Simplex (L+1) (stride L*n) :=
    fun x ↦ ⟨fun i ↦ (x i).val,by
      rw [stride,sum_mul]
      exact sum_le_sum fun i _ ↦ by
        rw [mul_comm]
        exact Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (x i).isLt)⟩
  have hi : Function.Injective f := fun _ _ h ↦ funext fun i ↦ Fin.ext
    (congrArg (fun x ↦ x.val i) h)
  have h := Fintype.card_le_of_injective f hi
  rw [count_zero]
  simp only [Fintype.card_fun,Fintype.card_fin] at h
  exact_mod_cast h

/-- Errors of surface order vanish relative to the observed volume. -/
theorem relative_error (L : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * (((stride L*n:ℕ):ℝ)+1)^L /
      count (L+1) (stride L*n) 0) atTop (𝓝 0) := by
  have htop : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h0 := (tendsto_inv_atTop_zero.comp htop).const_mul ((stride L:ℝ)^L)
  rw [mul_zero] at h0
  suffices h : Tendsto (fun n : ℕ ↦ (((stride L*n:ℕ):ℝ)+1)^L /
      count (L+1) (stride L*n) 0) atTop (𝓝 0) by
    simpa only [mul_div_assoc, mul_zero] using h.const_mul C
  apply squeeze_zero' _ _ h0
  · exact Eventually.of_forall fun n ↦ div_nonneg (by positivity) (count_nonneg _ _ _)
  refine Eventually.of_forall fun n ↦ ?_
  have ha : (1:ℝ) ≤ stride L := by exact_mod_cast stride_pos L
  have hb : ((stride L*n:ℕ):ℝ)+1 ≤ stride L * ((n:ℝ)+1) := by push_cast; linarith
  calc
    _ ≤ (stride L * ((n:ℝ)+1)) ^ L / ((n:ℝ)+1)^(L+1) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (count_lower L n)).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb L) (by positivity))
    _ = _ := by
      rw [Function.comp_apply, mul_pow,pow_succ]
      field_simp

theorem stride_top (L : ℕ) : Tendsto (fun n : ℕ ↦ stride L * n) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (stride_pos L)) tendsto_id

end FloorProduct.Rank
