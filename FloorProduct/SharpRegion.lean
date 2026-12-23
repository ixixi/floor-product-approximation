module

public import FloorProduct.Converse
public import FloorProduct.PolynomialExponent

/-! Sharp common sides at every stage for floors. For general perturbed
products the exact relations already force the interior upper bound. -/
@[expose] public section
noncomputable section
open Filter Finset Topology
namespace FloorProduct

variable {h k : ℕ} {e : Fin h → ℤ} {μ : Fin h → ℝ} {A : ℝ} {T : ℕ → ℕ}

/-- In the floor case the square of the old product never exceeds
the new floor, even when the first few floors equal one. -/
theorem floor_denom_le (hA : 1 < A) (n : ℕ) :
    denomProd (floors A) n ^ 2 ≤ floors A n := by
  induction n with
  | zero =>
    simp only [denomProd,range_zero,prod_empty,one_pow]
    exact_mod_cast floors_one hA 0
  | succ n ih =>
    have hl : floors A n ^ 3 ≤ floors A (n+1) := by
      unfold floors
      rw [target_cube]
      exact Nat.le_floor (by
        rw [Nat.cast_pow]
        exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (zero_le_one.trans (target_one hA n))) 3)
    have hu : (floors A n : ℝ) ^ 3 ≤ floors A (n+1) := by exact_mod_cast hl
    rw [denomProd,prod_range_succ,mul_pow]
    exact (mul_le_mul_of_nonneg_right ih (sq_nonneg (floors A n : ℝ))).trans
      (by linarith)

/-- No dilation is needed on an active two-coordinate face for floors. -/
theorem floor_pair_relation (hA : 1 < A) (n : ℕ) {i j : Fin h} (hne : i ≠ j)
    (he : e j = e i + k) (hi : (k:ℝ) ≤ μ i) (hj : (k:ℝ) ≤ μ j) :
    BoxRelation e μ {i,j} 1 (floors A n) (stage (floors A) n) := by
  let p := floors A n
  let q := (∏ a ∈ range n, floors A a)^2
  let x (a : Fin h) : ℤ := (if a = j then (q:ℤ)^k else 0) -
    (if a = i then (p:ℤ)^k else 0)
  have hp : (1:ℝ) ≤ p := by exact_mod_cast floors_one hA n
  have hp' : p ≠ 0 := Nat.ne_of_gt (floors_one hA n)
  have hq : (q:ℝ) = denomProd (floors A) n ^ 2 := by simp [q,denomProd]
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro h
    simpa [x,hne,hp'] using congrFun h i
  · intro l hl
    simp only [mem_insert,mem_singleton,not_or] at hl
    simp [x,hl]
  · intro l
    rw [one_mul]
    by_cases hli : l = i
    · subst l
      simpa [x,hne] using Real.rpow_le_rpow_of_exponent_le hp hi
    by_cases hlj : l = j
    · subst l
      have hu := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) q)
        (hq.trans_le (floor_denom_le hA n)) k).trans
          ((Real.rpow_natCast _ _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hp hj))
      simpa [x,hli] using hu
    simp only [x,ite_eq_right hlj,ite_eq_right hli,sub_zero,Int.cast_zero,abs_zero]
    positivity
  · simp only [form,x,Int.cast_sub, sub_mul, sum_sub_distrib, Int.cast_ite,
      Int.cast_pow,Int.cast_natCast, Int.cast_zero,ite_mul,zero_mul,sum_ite_eq',
      mem_univ,ite_true,he,hq]
    rw [← pow_mul, boundary (floors_one hA), sub_self]

/-- The obstruction fits in the undilated common box at every stage. -/
theorem floor_common_boundary (hA : 1 < A) (hk : MinGap e k) (n : ℕ) :
    ∃ J : Finset (Fin h), J.card = 2 ∧
      BoxRelation e (fun _ => (k:ℝ)) J 1 (floors A n) (stage (floors A) n) := by
  obtain ⟨i,j,hij,hd⟩ := hk.2.2
  rcases le_total (e i) (e j) with he|he
  · exact ⟨{i,j},by simp [hij],floor_pair_relation hA n hij (by omega) le_rfl le_rfl⟩
  · exact ⟨{j,i},by simp [hij.symm],floor_pair_relation hA n hij.symm (by omega) le_rfl le_rfl⟩

/-- For each support it suffices to test its convex hull in exponent order. -/
theorem region_iff_intervals (hμ : ∀ i, 0 ≤ μ i) : Region e μ ↔
    ∀ J : Finset (Fin h), 2 ≤ J.card →
    (∀ i ∈ J, ∀ j ∈ J, ∀ m, e i ≤ e m → e m ≤ e j → m ∈ J) →
    ∃ i ∈ J, ∃ a ∈ J, ∃ b ∈ J, ∑ l ∈ J.erase i, μ l < (e b : ℝ) - e a := by
  refine ⟨fun h J hj _ => h J hj,fun hi J hj => ?_⟩
  have hn := card_pos.mp (by omega : 0 < J.card)
  obtain ⟨a,ha,hmin⟩ := J.exists_min_image e hn
  obtain ⟨b,hb,hmax⟩ := J.exists_max_image e hn
  let K := univ.filter fun i => e a ≤ e i ∧ e i ≤ e b
  have hs : J ⊆ K := fun i h => mem_filter.mpr ⟨mem_univ i,hmin i h,hmax i h⟩
  have hp (i) (h : i ∈ K) := (mem_filter.mp h).2
  obtain ⟨i,hi,u,hu,v,hv,hl⟩ := hi K (hj.trans (card_le_card hs))
    (fun x hx y hy z hl hr => mem_filter.mpr
      ⟨mem_univ _,(hp x hx).1.trans hl,hr.trans (hp y hy).2⟩)
  obtain ⟨m,hm,he⟩ : ∃ m ∈ J, J.erase m ⊆ K.erase i := by
    by_cases h : i ∈ J
    · exact ⟨i,h,erase_subset_erase i hs⟩
    · exact ⟨a,ha,fun j h' => mem_erase.mpr
        ⟨fun he => h (he ▸ (mem_erase.mp h').2),hs (mem_erase.mp h').2⟩⟩
  refine ⟨m,hm,a,ha,b,hb,lt_of_le_of_lt
    (sum_le_sum_of_subset_of_nonneg he (fun l _ _ => hμ l)) ?_⟩
  exact hl.trans_le (sub_le_sub (by exact_mod_cast (hp v hv).2) (by exact_mod_cast (hp u hu).1))

theorem isOpen_region (e : Fin h → ℤ) : IsOpen {μ | Region e μ} := by
  apply isOpen_iff_mem_nhds.mpr
  intro μ hμ
  change ∀ᶠ ν in 𝓝 μ, Region e ν
  apply eventually_all.mpr
  intro J
  by_cases hj : 2 ≤ J.card
  · obtain ⟨i,hi,a,ha,b,hb,hlt⟩ := hμ J hj
    have hc : Continuous (fun ν : Fin h → ℝ => ∑ j ∈ J.erase i, ν j) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with ν hν _
    exact ⟨i,hi,a,ha,b,hb,hν⟩
  · exact Eventually.of_forall fun _ h => (hj h).elim

/-- The exponents with no exact relation from some stage on. -/
def NoRelation (T : ℕ → ℕ) (e : Fin h → ℤ) (μ : Fin h → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, x ≠ 0 →
    (∀ i, |(x i : ℝ)| ≤ (T n:ℝ) ^ μ i) → form e x (stage T n) ≠ 0

def Admissible (T : ℕ → ℕ) (e : Fin h → ℤ) (μ : Fin h → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : Fin h → ℤ, 1 ≤ height x →
    (∀ i, |(x i : ℝ)| ≤ (T n:ℝ) ^ μ i) → (T n:ℝ)^(-η) ≤ weighted e x (stage T n)

theorem Admissible.free (hT : ∀ n, 0 < T n) (ha : Admissible T e μ) : NoRelation T e μ := by
  filter_upwards [ha 1 zero_lt_one] with n hn x hx hb he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have ht : 1 ≤ height x := by
    refine le_trans ?_ (coeff_le x i)
    norm_cast
    exact Int.one_le_abs hi
  have h' := hn x ht hb
  rw [weighted,he,abs_zero,mul_zero] at h'
  exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hT n)) _).not_ge h'

/-- Even the weaker requirement of no exact relations in a relative
neighbourhood forces every strict subset inequality. -/
theorem region_of_free_nhds (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hμ : ∀ i, 0 ≤ μ i)
    (hf : ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, NoRelation T e ν) : Region e μ := by
  by_contra hnot
  obtain ⟨J,_,C,_,hc⟩ := relation_of_not_region hA hT ht hμ hnot
  have hd : Tendsto (fun d : ℝ => fun i => μ i + d) (𝓝[>] 0) (𝓝[Set.Ici 0] μ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_pi_nhds.mpr fun i => ?_,?_⟩
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (α := ℝ) (x := 𝓝 0))).const_add (μ i)
    · filter_upwards [self_mem_nhdsWithin] with d hd i
      exact add_nonneg (hμ i) (le_of_lt hd)
  obtain ⟨d,hf',hd'⟩ := ((hd.eventually hf).and self_mem_nhdsWithin).exists
  have hp : 0 < d := hd'
  have htop := ht.tendsto_atTop hA
  have ht' := ((tendsto_rpow_atTop hp).comp htop).eventually (eventually_ge_atTop C)
  obtain ⟨n,⟨⟨x,hx,_,hb,he⟩,hn⟩,hn'⟩ := ((hc.and hf').and ht').exists
  refine hn x hx (fun i => (hb i).trans ?_) he
  rw [Real.rpow_add (Nat.cast_pos.mpr (hT n)),mul_comm]
  exact mul_le_mul_of_nonneg_left hn' (by positivity : (0:ℝ) ≤ (T n:ℝ)^μ i)

/-- The two interiors agree as soon as the direct bound holds. -/
theorem interior_criterion (hA : 1 < A) (hT : ∀ n, 0 < T n) (ht : SmallError A T)
    (hμ : ∀ i, 0 ≤ μ i) (hb : BoxEstimate T e) :
    (Region e μ ↔ ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, Admissible T e ν) ∧
    (Region e μ ↔ ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, NoRelation T e ν) := by
  have h1 (hr : Region e μ) : ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, Admissible T e ν := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_region e).mem_nhds hr),
      self_mem_nhdsWithin] with ν hν hn
    exact hb ν hn hν
  have h2 : (∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, Admissible T e ν) →
      ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin h → ℝ)] μ, NoRelation T e ν :=
    fun h => h.mono fun _ ha => ha.free hT
  have h3 := region_of_free_nhds (e := e) hA hT ht hμ
  exact ⟨⟨h1, h3 ∘ h2⟩,⟨h2 ∘ h1, h3⟩⟩

/-- Replace each strict inequality by the corresponding weak one. -/
def WeakRegion (e : Fin h → ℤ) (μ : Fin h → ℝ) : Prop :=
  ∀ J : Finset (Fin h), 2 ≤ J.card →
    ∃ i ∈ J, ∃ a ∈ J, ∃ b ∈ J, ∑ l ∈ J.erase i, μ l ≤ (e b : ℝ) - e a

theorem isClosed_weakRegion (e : Fin h → ℤ) : IsClosed {μ | WeakRegion e μ} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro μ hμ
  change ¬WeakRegion e μ at hμ
  unfold WeakRegion at hμ
  push Not at hμ
  obtain ⟨J,hj,h⟩ := hμ
  have hev : ∀ᶠ ν : Fin _ → ℝ in 𝓝 μ, ∀ i a b, i ∈ J → a ∈ J → b ∈ J →
      (e b : ℝ) - e a < ∑ l ∈ J.erase i, ν l := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases hh : i ∈ J ∧ a ∈ J ∧ b ∈ J
    · have hc : Continuous (fun ν : Fin _ → ℝ => ∑ l ∈ J.erase i, ν l) := by fun_prop
      filter_upwards [hc.continuousAt.eventually
        (lt_mem_nhds (h i hh.1 a hh.2.1 b hh.2.2))] with ν hν _ _ _
      exact hν
    · exact Eventually.of_forall fun _ hi ha hb => (hh ⟨hi,ha,hb⟩).elim
  filter_upwards [hev] with ν hν
  intro hh
  obtain ⟨i,hi,a,ha,b,hb,hl⟩ := hh J hj
  exact (hν i a b hi ha hb).not_ge hl

theorem WeakRegion.shrink (hw : WeakRegion e μ) (hk : MinGap e k) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d < 1) : Region e (fun i => d * μ i) := by
  intro J hj
  obtain ⟨i,hi,a,ha,b,hb,hs⟩ := hw J hj
  obtain ⟨u,hu,v,hv,huv⟩ := hk.span J (card_pos.mp (by omega))
  have hspan : (0:ℝ) < (e v:ℝ) - e u := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk.1
    have hJ' : (1:ℝ) < J.card := by exact_mod_cast hj
    exact lt_of_lt_of_le (mul_pos (by linarith) hk') huv
  by_cases hp : 0 < ∑ l ∈ J.erase i, μ l
  · refine ⟨i,hi,a,ha,b,hb,?_⟩
    rw [← mul_sum]
    exact (mul_lt_of_lt_one_left hp hd').trans_le hs
  · refine ⟨i,hi,u,hu,v,hv,?_⟩
    rw [← mul_sum]
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos hd (not_lt.mp hp)) hspan

/-- Closure in the ambient space, with the nonnegativity constraint
retained on both sides. -/
theorem closure_region (hk : MinGap e k) :
    closure {μ | (∀ i, 0 ≤ μ i) ∧ Region e μ} =
      {μ | (∀ i, 0 ≤ μ i) ∧ WeakRegion e μ} := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_Ici.inter (isClosed_weakRegion e))
    rintro μ ⟨hp,hr⟩
    refine ⟨hp,fun J hj => ?_⟩
    obtain ⟨i,hi,a,ha,b,hb,hl⟩ := hr J hj
    exact ⟨i,hi,a,ha,b,hb,hl.le⟩
  · rintro μ ⟨hp,hw⟩
    have hm : Tendsto (fun d : ℝ => fun i => d * μ i) (𝓝[<] 1) (𝓝 μ) := by
      apply tendsto_pi_nhds.mpr
      intro i
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id (α := ℝ) (x := 𝓝 1))).mul_const (μ i)
    apply mem_closure_of_tendsto hm
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with d h h'
    exact ⟨fun i => mul_nonneg (le_of_lt h') (hp i),hw.shrink hk (le_of_lt h') h⟩

end FloorProduct
