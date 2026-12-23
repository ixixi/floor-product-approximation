module

public import Earlier
public import FloorProduct.VaryingBlock

/-! Actual normalized pivot rows at each place, with a single polynomial
factor independent of the pivot and of the shear. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Module Finset MinorSystem MvPolynomial

variable {L h k : ℕ}
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))

theorem degree_maximum : ∃ a, imageMinor V LinearMap.id a ≠ 0 ∧
    arrayDegree V = degree (imageMinor V LinearMap.id a) := by
  classical
  obtain ⟨b, hb⟩ := exists_minor (rows_independent V)
  let : Nonempty (Fin (finrank (Functions (L+1)) V) → Fin h) := ⟨b⟩
  obtain ⟨a, _, he⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun b ↦ (arc (primitive V b)).natDegree)
  have hd : arrayDegree V = polyDegree (primitive V a) := congrArg Nat.cast he
  by_cases hz : primitive V a = 0
  · have hn := primitive_ne V hb
    refine ⟨b, ?_, ?_⟩
    · rw [imageMinor_id]
      exact inc_ne hn
    · rw [imageMinor_id, degree_inc hn]
      apply le_antisymm _ (primitive_degree_le V b)
      simp [hd, hz, polyDegree]
  refine ⟨a, ?_, ?_⟩
  · rw [imageMinor_id]
    exact inc_ne hz
  · rw [imageMinor_id, degree_inc hz, hd]

private theorem order_integer (z : ℤ) (hz : (z : Functions L) ≠ 0) :
    0 ≤ order (z : Functions L) := by
  have h : (z : ℚ) ≠ 0 := fun he ↦ hz (by rw [← map_intCast (scalar L), he, map_zero])
  simpa using (scalar_order h L).ge

private theorem degree_integer (z : ℤ) (hz : (z : Functions L) ≠ 0) :
    0 ≤ -degree (z : Functions L) := by
  have h : (z : ℚ) ≠ 0 := fun he ↦ hz (by rw [← map_intCast (scalar L), he, map_zero])
  simpa using (scalar_degree h L).le

/-- In the product with fixed exponents, earlier columns contribute
twice the difference between two distinct integers. -/
theorem regular_gap {e : Fin h → ℤ} (hk : MinGap e k) (j : Fin (L+1)) :
    ∀ l : Fin (L+1), l < j → ∀ i t : Fin h, i ≠ t →
      2 ≤ |regular e L l.val i - regular e L l.val t| := by
  intro l hl i t hit
  have hlt : l.val ≠ L := by omega
  have h := hk.2.1 i t hit
  have h' := hk.1
  simp only [regular, ite_eq_right hlt]
  have hp := le_abs_self (-2 * e i - -2 * e t)
  have hn := neg_le_abs (-2 * e i - -2 * e t)
  omega

/-- In a varying block the required bound is exactly the separation
of the corresponding exponent column. -/
theorem varying_gap {w : Fin h → Fin (L+1) → ℤ}
    (hw : Varying.Separated w) (j : Fin (L+1)) :
    ∀ l : Fin (L+1), l < j → ∀ i t : Fin h, i ≠ t →
      2 ≤ |Varying.profile w L l.val i - Varying.profile w L l.val t| := by
  intro l _ i t hit
  simpa only [Varying.profile, dite_eq_left l.isLt, Fin.eta] using hw l i t hit

set_option maxHeartbeats 1000000 in
theorem exterior_data {e : Profile h} (i₀ : Fin h) (c : Fin h → ℝ) (j : Fin (L+1))
    (hk : ∀ l : Fin (L+1), l < j → ∀ i t : Fin h, i ≠ t → 2 ≤ |e L l.val i - e L l.val t|)
    (hs : ∀ l < j, Stable (connection e L l) V) :
    (system e L i₀).ExteriorData c V (connection e L j) j.val := by
  let D := connection e L j
  obtain ⟨σ⟩ := stack_equiv D V
  obtain ⟨C, hC, ht⟩ := primitive_tensor D V σ
  have pick (T : EndMap (Functions (L+1)) h) (hT : ∀ u, D.act (T u) = T (D.act u))
      (v : Functions (L+1) → ℝ) (hv : OrderLaws v) (w : Fin h → ℝ)
      (m : Submodule (Functions (L+1)) (Fin h → Functions (L+1)) → ℝ)
      (q : ℝ)
      (hm : ∀ W, ∃ p, imageMinor W T p ≠ 0 ∧ m W = v (imageMinor W T p) + ∑ i, w (p i))
      (hmin : ∀ p, imageMinor V T p ≠ 0 → m V ≤ v (imageMinor V T p) + ∑ i, w (p i))
      (hd : ∀ p, minor (fun i ↦ T (rows V i)) p ≠ 0 →
        let u := normalizeRows (fun i ↦ T (rows V i)) p
        ∀ i, ∃ z : Functions (L+1), ∀ t,
        (u i t ≠ 0 → w (p i) - w t ≤ v (u i t)) →
        (D.act (u i) - z • u i) t ≠ 0 →
        w (p i) - w t - q ≤ v ((D.act (u i) - z • u i) t)) :
      Pivot D C v (finrank (Functions (L+1)) V) (D.loss V) w q (m V)
        (m (D.lower V) + m (D.upper V)) := by
    obtain ⟨p, hp, hp'⟩ := hm V
    obtain ⟨a, ha, ha'⟩ := hm (D.lower V)
    obtain ⟨b, hb, hb'⟩ := hm (D.upper V)
    have hn : minor (fun i ↦ T (rows V i)) p ≠ 0 := right_ne_zero_of_mul hp
    have hbnd := normalized_bound hn hv w (normalizer_ne V)
      (fun a h ↦ hp' ▸ hmin a (mul_ne_zero (normalizer_ne V) h))
    choose z hz using hd p hn
    refine ⟨hv, _, fun i ↦ w (p i), z, combined D V σ a b, _, _, _,
      combined_card D V σ a b, hbnd, fun i t ↦ hz i t (hbnd i t),
      mul_ne_zero hC (mul_ne_zero ha hb), ht T hT a b p hp, hp', ?_⟩
    rw [combined_cost, ha', hb']
    ring
  have primePivot (d : Polys (L+1)) (hd : Prime d) (q : ℝ)
      (hc : ∀ p, minor (rows V) p ≠ 0 →
        let u := normalizeRows (rows V) p
        ∀ i, ∃ z : Functions (L+1), ∀ t,
        (u i t ≠ 0 → 0 ≤ primeOrder d (u i t)) →
        (D.act (u i) - z • u i) t ≠ 0 →
        -q ≤ primeOrder d ((D.act (u i) - z • u i) t)) :
      Pivot D C (primeOrder d) (finrank (Functions (L+1)) V) (D.loss V) 0 q 0 0 := by
    nth_rw 2 [← add_zero (0 : ℝ)] -- output value is the sum of two zeros
    refine pick LinearMap.id (fun _ ↦ rfl) _ (primeOrder_laws hd) 0 (fun _ ↦ 0) q
      (fun W ↦ ?_) (fun p hp ↦ ?_) ?_
    · obtain ⟨p, hp, hm⟩ := unit_word hd W
      exact ⟨p, by rw [imageMinor_id]; exact hp, by simp [imageMinor_id, hm]⟩
    · rw [imageMinor_id] at hp
      simpa [imageMinor_id] using primeOrder_nonneg hd ((map_ne_zero_iff _ inc_injective).mp hp)
    · simpa only [LinearMap.id_apply, Pi.zero_apply, sub_zero, zero_sub] using hc
  have hpoly : ∃ p, inc p = C := by
    apply is_polynomial
    intro d hd
    have hp := primePivot d hd 0 (by
      intro p _
      dsimp only
      intro i
      refine ⟨0, fun t hx hn ↦ ?_⟩
      rw [zero_smul, sub_zero] at hn ⊢
      rw [neg_zero]
      have hm : normalizeRows (rows V) p i t ≠ 0 := by
        intro h
        simp [D, connection, h, logDeriv_zero] at hn
      exact order_shift (primeOrder_laws hd) (primeOrder_int hd) hx
        (primeOrder_logDeriv hd j (hx hm)) hn)
    simpa using hp.bound
  obtain ⟨p, hp⟩ := hpoly
  refine ⟨C, fun x ↦ -degree x, order, earlierOrder (L+1), ?_, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    refine pick LinearMap.id (fun _ ↦ rfl) _ degree_laws 0 (fun W ↦ -arrayDegree W) 0
      (fun W ↦ ?_) (fun a ha ↦ ?_) ?_
    · obtain ⟨a, ha, he⟩ := degree_maximum W
      exact ⟨a, ha, by simp [he]⟩
    · rw [imageMinor_id] at ha
      have hn := (map_ne_zero_iff _ inc_injective).mp ha
      simpa [imageMinor_id, degree_inc hn] using neg_le_neg (primitive_degree_le V a)
    · intro a _
      dsimp only
      intro i
      refine ⟨0, fun t hx hn ↦ ?_⟩
      simp only [Pi.zero_apply, sub_zero, zero_smul] at hx hn ⊢
      have hm : normalizeRows (rows V) a i t ≠ 0 := by
        intro h
        simp [D, connection, h, logDeriv_zero] at hn
      exact order_shift degree_laws degree_integer hx
        (fun h ↦ (hx hm).trans (neg_le_neg (degree_logDeriv j _ h))) hn
  · refine pick (linearShear e i₀ L) (fun u ↦ connection_shear e i₀ u j)
      order order_laws c ((system e L i₀).weight c) _ (fun W ↦ ?_) (fun a ha ↦ ?_) ?_
    · obtain ⟨a, ha, he⟩ := order_minimum e i₀ L W c
      exact ⟨a, (mem_words e i₀ L W a).mp ha, he⟩
    · exact order_lower e i₀ L V c ((mem_words e i₀ L V a).mpr ha)
    · intro a _
      dsimp only
      intro i
      refine ⟨0, fun t hx hn ↦ ?_⟩
      rw [zero_smul, sub_zero] at hn ⊢
      let x := normalizeRows (fun i ↦ linearShear e i₀ L (rows V i)) a i t
      have hm : x ≠ 0 := by
        intro h
        change logDeriv j x + (exponentColumn e j t : Functions (L+1)) * x ≠ 0 at hn
        simp [h, logDeriv_zero] at hn
      exact order_shift order_laws order_integer
        (fun h ↦ (sub_le_self _ (by positivity)).trans (hx h))
        (fun h ↦ (sub_le_sub (hx hm) le_rfl).trans (order_logDeriv j x h)) hn
  · intro n hn
    have h := hn.trans j.isLt
    rw [earlierOrder, dite_eq_left h]
    let l : Fin (L+1) := ⟨n, h⟩
    refine primePivot (X l) X_prime (-2) (fun a ha i ↦ ?_)
    refine ⟨(exponentColumn e j (a i) : Functions (L+1)), fun t hx ↦ ?_⟩
    rw [neg_neg]
    exact corrected_double hk ha (show l < j from hn) (hs l hn) i t hx
  · rw [neg_neg]
    exact earlier_bound hC hp j

end FloorProduct.Geometry
