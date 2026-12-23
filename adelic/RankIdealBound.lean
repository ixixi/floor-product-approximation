module

public import RankIdeal

/-! An elementary bound on the colength of a primitive ideal. In a
degree cutoff the intersection of two principal ideals is given by their
lcm. Its contribution is controlled by a second difference. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Module Submodule Geometry
open scoped Classical

variable {L d : ℕ} {ι : Type}
local instance (n : ℕ) : NormalizedGCDMonoid (Polys n) := Classical.arbitrary _

private theorem deg_assoc {f g : Polys d} (h : Associated f g) (hg : g ≠ 0) : deg f = deg g :=
  le_antisymm (deg_le_of_dvd hg h.dvd) (deg_le_of_dvd (h.ne_zero_iff.mpr hg) h.symm.dvd)

private theorem move (d t r a : ℕ) (h : r ≤ t) :
    count d t (r+a) = count d (t-r) a := by
  simp only [count,Nat.le_sub_iff_add_le h,Nat.sub_sub,add_comm a r]

private theorem gcd_bound (hL : 1 ≤ L) {f g : Polys (L+1)} (hf : f ≠ 0) (hg : g ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      count (L+1) t (deg (GCDMonoid.gcd f g)) - count (L+1) t (deg f) -
        count (L+1) t (deg g) + count (L+1) t (deg (GCDMonoid.lcm f g)) ≤
          C * ((t:ℝ)+1)^(L-1) := by
  have hh := gcd_mul_lcm f g
  have hprod := mul_ne_zero hf hg
  have hl := right_ne_zero_of_mul (hh.ne_zero_iff.mpr hprod)
  have hdeg := deg_assoc hh hprod
  rw [deg_mul (gcd_ne_zero_of_left hf) hl,deg_mul hf hg] at hdeg
  let r := deg (GCDMonoid.gcd f g)
  have hr : r ≤ deg f := deg_le_of_dvd hf (gcd_dvd_left f g)
  have hs : r ≤ deg g := deg_le_of_dvd hg (gcd_dvd_right f g)
  let a := deg f - r
  let b := deg g - r
  refine ⟨(a:ℝ)*b, by positivity, fun t ↦ ?_⟩
  have he : deg (GCDMonoid.lcm f g) = r+(a+b) := by change r + _ = _ at hdeg; unfold a b; omega
  have ha : deg f = r+a := (Nat.add_sub_of_le hr).symm
  have hb : deg g = r+b := (Nat.add_sub_of_le hs).symm
  by_cases ht : r ≤ t
  · have h := double_bound L (t-r) a b hL
    have h0 := move (L+1) t r 0 ht
    change count (L+1) t (deg (GCDMonoid.gcd f g)) = count (L+1) (t-r) 0 at h0
    rw [he,ha,hb,move _ _ _ _ ht,move _ _ _ _ ht,move _ _ _ _ ht,h0]
    exact h.trans (by gcongr; exact Nat.sub_le _ _)
  · change count _ _ r - _ - _ + _ ≤ _
    rw [he,ha,hb]
    simp only [count,ite_eq_right ht,ite_eq_right (show ¬ r+a ≤ t by omega),
      ite_eq_right (show ¬ r+b ≤ t by omega),ite_eq_right (show ¬ r+(a+b) ≤ t by omega),
      sub_zero,add_zero]
    positivity

private theorem sum_bound (hL : 1 ≤ L) (f : ι → Polys (L+1)) (s : Finset ι)
    (hs : s.Nonempty) (hn : ∀ i ∈ s, f i ≠ 0) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t, ∀ U : Submodule ℚ (Polys (L+1)), Module.Finite ℚ U →
      (∀ i ∈ s, cut (f i) t ≤ U) →
      count (L+1) t (deg (s.gcd f)) ≤ (finrank ℚ U : ℝ) + H * ((t:ℝ)+1)^(L-1) := by
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert i s _ ih =>
    have hi := hn i (Finset.mem_insert_self _ _)
    by_cases h : s.Nonempty
    · have hne (j) (hj : j ∈ s) := hn j (Finset.mem_insert_of_mem hj)
      let g := s.gcd f
      have hg : g ≠ 0 := Finset.gcd_ne_zero_iff.mpr (h.imp fun j hj ↦ ⟨hj,hne j hj⟩)
      obtain ⟨H,hH,ih'⟩ := ih h hne
      obtain ⟨C,hC,hb⟩ := gcd_bound hL hi hg
      refine ⟨H+C,add_nonneg hH hC,?_⟩
      intro t U hu hx
      let V := U ⊓ cut g t
      let W := cut (f i) t
      let Z := cut (GCDMonoid.lcm (f i) g) t
      have hv : Module.Finite ℚ V := finiteDimensional_of_le (show V ≤ U from inf_le_left)
      have hv' (j) (hj : j ∈ s) : cut (f j) t ≤ V := by
        refine le_inf (hx j (Finset.mem_insert_of_mem hj)) ?_
        intro p hp
        exact ⟨(Finset.gcd_dvd hj).trans hp.1,hp.2⟩
      have h1 := ih' t V hv hv'
      have h2 : V ⊔ W ≤ U := sup_le inf_le_left (hx i (Finset.mem_insert_self _ _))
      have h3 : V ⊓ W ≤ Z := fun p hp ↦
        ⟨lcm_dvd hp.2.1 hp.1.2.1,hp.2.2⟩
      have h4 : finrank ℚ V + finrank ℚ W ≤ finrank ℚ U + finrank ℚ Z := by
        rw [← finrank_sup_add_finrank_inf_eq]
        exact Nat.add_le_add (finrank_mono h2) (finrank_mono h3)
      have h5 : (finrank ℚ V : ℝ) + finrank ℚ W ≤ (finrank ℚ U : ℝ) + finrank ℚ Z :=
        by exact_mod_cast h4
      have hl := right_ne_zero_of_mul ((gcd_mul_lcm _ _).ne_zero_iff.mpr (mul_ne_zero hi hg))
      unfold W Z at h5
      rw [dim_cut hi,dim_cut hl] at h5
      rw [Finset.gcd_insert]
      change count _ _ (deg (GCDMonoid.gcd (f i) g)) ≤ _
      change count _ _ (deg g) ≤ _ at h1
      linarith only [hb t,h1,h5]
    · rw [Finset.not_nonempty_iff_eq_empty.mp h,show insert i (∅ : Finset ι) = {i} by rfl,Finset.gcd_singleton,
        deg_assoc (normalize_associated _) hi]
      refine ⟨0,le_rfl,?_⟩
      intro t U hu hx
      rw [zero_mul,add_zero,← dim_cut hi]
      exact Nat.cast_le.mpr (finrank_mono (hx i (Finset.mem_singleton_self i)))

theorem ideal_bound {ι : Type} [Fintype ι] {L : ℕ} (hL : 1 ≤ L) (f : ι → Polys (L+1))
    (hf : ∀ u, (∀ i, u ∣ f i) → IsUnit u) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ t, ∀ U : Submodule ℚ (Polys (L+1)), Module.Finite ℚ U →
      (∀ i, cut (f i) t ≤ U) → count (L+1) t 0 ≤ (finrank ℚ U : ℝ) + H * ((t:ℝ)+1)^(L-1) := by
  let s := Finset.univ.filter fun i ↦ f i ≠ 0
  have hg : IsUnit (s.gcd f) := by
    apply hf
    intro i
    by_cases hi : f i = 0
    · rw [hi]; exact dvd_zero _
    exact Finset.gcd_dvd (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  have hz : deg (s.gcd f) = 0 :=
    Nat.eq_zero_of_le_zero (by simpa [deg] using deg_le_of_dvd one_ne_zero hg.dvd)
  have hs : s.Nonempty := by
    obtain ⟨i,hi,_⟩ := Finset.gcd_ne_zero_iff.mp hg.ne_zero
    exact ⟨i,hi⟩
  obtain ⟨H,hH,h⟩ := sum_bound hL f s hs (fun _ hi ↦ (Finset.mem_filter.mp hi).2)
  rw [hz] at h
  exact ⟨H,hH,fun t U hu hx ↦ h t U hu (fun i _ ↦ hx i)⟩

end FloorProduct.Rank
