module

public import FloorProduct.Region

/-! Exact relations in coefficient boxes at and beyond the boundary. -/

@[expose] public section
noncomputable section
open Filter Finset Topology
namespace FloorProduct

variable {h : ℕ} {J : Finset (Fin h)} {e : Fin h → ℤ} {μ : Fin h → ℝ}

/-- A collision for a rectangular box of integer coefficients. -/
private theorem collision {ι : Type} [Fintype ι] (w : ι → ℕ) (B : ι → ℝ)
    (hb : ∀ i, 0 ≤ B i) (hc : (∑ i, B i * w i) + 1 < ∏ i, B i) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ (∀ i, |(x i : ℝ)| ≤ B i) ∧
      (∑ i, (x i : ℝ) * w i) = 0 := by
  classical
  let V := ∀ i, Fin (⌊B i⌋₊ + 1)
  let f (v : V) := ∑ i, (v i).val * w i
  have hval (v : V) (i : ι) : ((v i).val : ℝ) ≤ B i :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (v i).isLt)).trans (Nat.floor_le (hb i))
  have hc' : (∏ i, B i) ≤ (Fintype.card V : ℝ) := by
    simp only [V, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    exact prod_le_prod₀ (fun i _ ↦ hb i) (fun i _ ↦ (Nat.lt_floor_add_one _).le)
  have hh : ∀ v : V, f v + 1 < Fintype.card V := by
    intro v
    have hf : (f v : ℝ) ≤ ∑ i, B i * w i := by
      unfold f
      push_cast
      exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hval v i) (Nat.cast_nonneg _)
    exact_mod_cast (add_le_add_left hf (1:ℝ)).trans_lt (hc.trans_le hc')
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  let g (v : V) : Fin (Fintype.card V - 1) := ⟨f v, by have := hh v; omega⟩
  obtain ⟨u,v,hn,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g
    (by rw [Fintype.card_fin]; omega)
  have he : f u = f v := congrArg Fin.val heq
  let x (i : ι) : ℤ := (u i).val - (v i).val
  refine ⟨x,?_,?_,?_⟩
  · intro hz
    apply hn
    funext i
    apply Fin.ext
    have hi := congrFun hz i
    simp [x] at hi
    omega
  · intro i
    simp only [x,Int.cast_sub,Int.cast_natCast]
    exact abs_sub_le_iff.mpr ⟨by linarith [hval u i, Nat.cast_nonneg (α := ℝ) (v i).val],
      by linarith [hval v i, Nat.cast_nonneg (α := ℝ) (u i).val]⟩
  · simp only [x,Int.cast_sub,Int.cast_natCast,sub_mul,sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact_mod_cast he


/-- Exact relation supported on J in a box with common dilation C. -/
def BoxRelation (e : Fin h → ℤ) (μ : Fin h → ℝ) (J : Finset (Fin h))
    (C p t : ℝ) : Prop :=
  ∃ x : Fin h → ℤ, x ≠ 0 ∧ (∀ i, i ∉ J → x i = 0) ∧
    (∀ i, |(x i : ℝ)| ≤ C * p ^ μ i) ∧ form e x t = 0

private theorem grid_relation {p q d : ℕ} {l : ℤ} {C D u : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hD : 1 ≤ D) (hq' : (q:ℝ) ≤ D * p)
    (hC : 1 ≤ C) (hu : 0 ≤ u) (hμ : ∀ i ∈ J, μ i ≤ u)
    (he : ∀ i ∈ J, l ≤ e i ∧ e i ≤ l + d)
    (hs : (J.card * D^d + 1) * C <
      C^J.card * (p : ℝ)^((∑ i ∈ J, μ i) - (u + d))) :
    BoxRelation e μ J C p ((p:ℝ) / q) := by
  classical
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 := zero_lt_one.trans_le hp1
  have hq0 : (0:ℝ) < q := by positivity
  have hC0 := zero_lt_one.trans_le hC
  have hD0 := zero_lt_one.trans_le hD
  let k (i : J) := (e i - l).toNat
  have hk (i : J) : k i ≤ d := by
    have := he i i.property
    unfold k
    omega
  let w (i : J) := p ^ k i * q ^ (d - k i)
  let B (i : J) := C * (p:ℝ) ^ μ i
  have hB (i : J) : 0 ≤ B i := by unfold B; positivity
  have hw (i : J) : (w i : ℝ) ≤ D ^ d * (p:ℝ) ^ d := by
    rw [← mul_pow, ← Nat.add_sub_of_le (hk i)] -- split the two powers
    unfold w
    push_cast
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hp0.le (le_mul_of_one_le_left hp0.le hD) _)
      (pow_le_pow_left₀ hq0.le hq' _) (by positivity) (by positivity)
  have hb : (∑ i, B i * w i) ≤ J.card * (C * (p:ℝ)^u * (D^d * (p:ℝ)^d)) := by
    have hl := Finset.sum_le_sum (s := (univ : Finset J)) fun i _ ↦
      mul_le_mul (show B i ≤ C * (p:ℝ)^u from mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hp1 (hμ i i.property)) hC0.le)
        (hw i) (Nat.cast_nonneg _) (by positivity)
    simpa using hl
  have hc : (∑ i, B i * w i) + 1 < ∏ i, B i := by
    have h1 : (1:ℝ) ≤ C * (p:ℝ) ^ (u + d) :=
      one_le_mul_of_one_le_of_one_le hC (Real.one_le_rpow hp1 (by positivity))
    have h2 := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos hp0 (u+d))
    rw [mul_assoc (C^J.card), ← Real.rpow_add hp0, sub_add_cancel,
      Real.rpow_add hp0, Real.rpow_natCast] at h2
    rw [Real.rpow_add hp0, Real.rpow_natCast] at h1
    unfold B
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,
      prod_coe_sort (f := fun i ↦ (p:ℝ)^μ i),
      ← Real.rpow_sum_of_pos hp0]
    unfold B at hb
    linarith only [h1,h2,hb]
  obtain ⟨y,hy,hyb,hyw⟩ := collision w B hB hc
  let x (i : Fin h) := if hi : i ∈ J then y ⟨i,hi⟩ else (0:ℤ)
  have hx (i : J) : x i = y i := by simp [x,i.property]
  refine ⟨x,?_,fun i hi ↦ by simp [x,hi],?_,?_⟩
  · intro hz
    exact hy (funext fun i ↦ by rw [← hx,hz]; rfl)
  · intro i
    by_cases hi : i ∈ J
    · rw [show x i = y ⟨i,hi⟩ from hx ⟨i,hi⟩]
      exact hyb ⟨i,hi⟩
    · simp only [x,dite_eq_right hi,Int.cast_zero,abs_zero]
      positivity
  · let t : ℝ := p / (q:ℝ)
    have ht : 0 < t := by unfold t; positivity
    have hw' (i : J) : (w i : ℝ) = t ^ (e i - l) * (q:ℝ)^d := by
      have hl := (he i i.property).1
      have hm : (k i:ℤ) = e i - l := Int.toNat_of_nonneg (sub_nonneg.mpr hl)
      rw [← hm, zpow_natCast, show t = (p:ℝ)/q by rfl, div_pow]
      unfold w
      push_cast
      rw [pow_sub₀ _ hq0.ne' (hk i)]
      field_simp
    have hm : form e x t = ∑ i : J, (y i:ℝ) * t ^ e i := by
      unfold form
      rw [← Finset.sum_subset (subset_univ J) (fun i _ hi ↦ by simp [x,hi]),
        ← Finset.sum_coe_sort]
      exact sum_congr rfl fun i _ ↦ by rw [hx]
    change form e x t = 0
    rw [hm]
    have heq : (∑ i : J, (y i:ℝ) * t ^ e i) * ((q:ℝ)^d / t ^ l) = 0 := by
      rw [sum_mul, ← hyw]
      exact sum_congr rfl fun i _ ↦ by rw [hw',zpow_sub₀ ht.ne']; ring
    exact (mul_eq_zero.mp heq).resolve_right (by positivity)


variable {A : ℝ} {T : ℕ → ℕ}

private theorem stage_bounds (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T) :
    Tendsto (fun n ↦ (T n : ℝ)) atTop atTop ∧
      ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n in atTop, denomProd T n ^ 2 ≤ D * T n := by
  obtain ⟨R,hR,hRA⟩ := exists_between hA
  have hd := ht.decay hR hRA
  have hf : Tendsto (factor A T) atTop (𝓝 1) := by
    simpa using (hd.summable hR).tendsto_atTop_zero.add_const 1
  obtain ⟨hs,hs0⟩ := hd.stage_limit hR hA hT
  constructor
  · refine (tendsto_atTop.2 fun b ↦ ?_)
    filter_upwards [(target_top hA).eventually (eventually_ge_atTop (2*b)),
      hf.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n hn hfn
    have hx := zero_lt_one.trans_le (target_one hA n)
    have h := (lt_div_iff₀ hx).mp (show (1:ℝ)/2 < factor A T n from hfn)
    linarith
  · refine ⟨max 1 (2 / limit A T), le_max_left _ _, ?_⟩
    filter_upwards [hs.eventually (Ioi_mem_nhds (show limit A T / 2 < limit A T by
      linarith))] with n hn
    have hq := denomProd_pos hT n
    have he := (lt_div_iff₀ (sq_pos_of_pos hq)).mp
      (show limit A T / 2 < stage T n from hn)
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
    linarith

/-- Strict reversal gives an undilated relation. At equality, the
dilation can be fixed independently of the stage. The bounds on e
and μ may be taken to be their actual extrema on J. -/
theorem box_converse (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    {l : ℤ} {d : ℕ} {u : ℝ} (hj : 2 ≤ J.card)
    (hu : 0 ≤ u) (hμ : ∀ i ∈ J, μ i ≤ u)
    (he : ∀ i ∈ J, l ≤ e i ∧ e i ≤ l + d)
    (hrev : u + d ≤ ∑ i ∈ J, μ i) :
    ∃ C : ℝ, 1 ≤ C ∧ (u + d < ∑ i ∈ J, μ i → C = 1) ∧
      ∀ᶠ n in atTop, BoxRelation e μ J C (T n) (stage T n) := by
  obtain ⟨hpt,D,hD,hq⟩ := stage_bounds hA hT ht
  let s := (∑ i ∈ J, μ i) - (u+d)
  let K := J.card * D^d + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by have := zero_le_one.trans hD; positivity)
  have hc : ∃ C : ℝ, 1 ≤ C ∧ (u + d < ∑ i ∈ J, μ i → C = 1) ∧
      ∀ᶠ n in atTop, K * C < C^J.card * (T n:ℝ)^s := by
    rcases hrev.eq_or_lt with h|h
    · refine ⟨K+1,by linarith,fun h' ↦ (h'.ne h).elim,Eventually.of_forall fun n ↦ ?_⟩
      have h0 : s = 0 := sub_eq_zero.mpr h.symm
      rw [h0,Real.rpow_zero,mul_one]
      exact lt_of_lt_of_le (by nlinarith : K * (K+1) < (K+1)^2)
        (pow_le_pow_right₀ (by linarith : 1 ≤ K+1) hj)
    · have hh : 0 < s := sub_pos.mpr h
      refine ⟨1,le_rfl,fun _ ↦ rfl,?_⟩
      filter_upwards [((tendsto_rpow_atTop hh).comp hpt).eventually
        (eventually_gt_atTop K)] with n hn
      simpa using hn
  obtain ⟨C,hC,hCe,hc'⟩ := hc
  refine ⟨C,hC,hCe,?_⟩
  filter_upwards [hq,hc'] with n hn hcn
  let q := (∏ i ∈ range n, T i)^2
  have heq : (q:ℝ) = denomProd T n ^ 2 := by simp [q,denomProd]
  have hqp : 0 < q := by
    have hq0 : (0:ℝ) < q := heq.symm ▸ sq_pos_of_pos (denomProd_pos hT n)
    exact_mod_cast hq0
  rw [stage, ← heq]
  rw [← heq] at hn
  exact grid_relation (hT n) hqp hD hn hC hu hμ he hcn

/-- Use the negation of the region predicate itself to choose the support. -/
theorem relation_of_not_region (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hμ : ∀ i, 0 ≤ μ i) (hnot : ¬Region e μ) :
    ∃ J : Finset (Fin h), 2 ≤ J.card ∧ ∃ C : ℝ, 1 ≤ C ∧
      ∀ᶠ n in atTop, BoxRelation e μ J C (T n) (stage T n) := by
  unfold Region at hnot
  push Not at hnot
  obtain ⟨J,hj,hbad⟩ := hnot
  have hn : J.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi,hmax⟩ := J.exists_max_image μ hn
  obtain ⟨a,ha,hlo⟩ := J.exists_min_image e hn
  obtain ⟨b,hb,hhi⟩ := J.exists_max_image e hn
  let d := (e b - e a).toNat
  have hd : (d:ℤ) = e b - e a := Int.toNat_of_nonneg (sub_nonneg.mpr (hlo b hb))
  have he (j) (hj' : j ∈ J) : e a ≤ e j ∧ e j ≤ e a + d := by
    rw [hd,add_sub_cancel]
    exact ⟨hlo j hj',hhi j hj'⟩
  have hs := hbad i hi a ha b hb
  rw [sum_erase_eq_sub hi] at hs
  have hd' : (d:ℝ) = e b - (e a:ℝ) := by exact_mod_cast hd
  obtain ⟨C,hC,_,hc⟩ := box_converse hA hT ht hj (hμ i) hmax he (by linarith)
  exact ⟨J,hj,C,hC,hc⟩

end FloorProduct
