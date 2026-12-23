module

public import MonomialOrder

/-! Common logarithmic derivatives and the exponents of the primitive
minors of an invariant space. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Geometry
open Finset Module Matrix MinorSystem MvPolynomial

variable {h L r : ℕ} (e : Profile h) (L : ℕ)

def multiplierProduct (a : Fin r → Fin h) := ∏ i, multiplier e L (a i)

theorem multiplierProduct_ne (a : Fin r → Fin h) : multiplierProduct e L a ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ ↦ multiplier_ne _ _ _

theorem multiplierProduct_order (a : Fin r → Fin h) : order (multiplierProduct e L a) = 0 := by
  rw [multiplierProduct, order_laws.prod _ _ (multiplierProduct_ne e L a)]
  exact sum_eq_zero fun i _ ↦ order_laurent _

def offset (j : Fin (L+1)) (a : Fin r → Fin h) := ∑ i, exponentColumn e j (a i)

theorem logDeriv_product (j : Fin (L+1)) (a : Fin r → Fin h) :
    logDeriv j (multiplierProduct e L a) =
      (offset e L j a : Functions (L+1)) * multiplierProduct e L a := by
  unfold multiplierProduct offset
  generalize (univ : Finset (Fin r)) = S
  induction S using Finset.induction_on with
  | empty => simp [logDeriv_one]
  | @insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi, logDeriv_mul, ih, Int.cast_add,
      show logDeriv j (multiplier e L (a i)) =
        (exponentColumn e j (a i) : Functions (L+1)) * multiplier e L (a i)
        from logDeriv_laurent j _]
    ring

variable (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))

theorem stable_arrays (hs : ∀ j, Stable (connection e L j) V) :
    ∃ (t : Functions (L+1)) (v : Fin h → Fin (finrank (Functions (L+1)) V) → ℚ),
      t ≠ 0 ∧ (∀ a, inc (primitive V a) * multiplierProduct e L a =
        t * scalar (L+1) (rationalMinor v a)) ∧
      ∀ i₀ a, transformedMinor e i₀ L V a * multiplierProduct e L a =
        t * scalar (L+1) (rationalMinor (sumColumn v i₀) a) := by
  obtain ⟨S, v, hS, hv⟩ := constant_matrix e L V hs
  refine ⟨normalizer V / S.det, v, div_ne_zero (normalizer_ne V) hS, ?_, ?_⟩
  · intro a
    rw [primitive_eq, weighted_identity hv, multiplierProduct, div_mul_eq_mul_div, eq_div_iff hS]
    ring
  · intro i₀ a
    rw [transformedMinor, weighted_identity (weighted_shear hv i₀), multiplierProduct,
      div_mul_eq_mul_div, eq_div_iff hS]
    ring

variable {t : Functions (L+1)} {v : Fin h → Fin (finrank (Functions (L+1)) V) → ℚ}

theorem stable_exponents (ht : t ≠ 0) (he : ∀ a, inc (primitive V a) * multiplierProduct e L a =
    t * scalar (L+1) (rationalMinor v a)) (j : Fin (L+1)) :
    ∃ b : ℚ, ∀ a, ∀ m ∈ (primitive V a).support, (m j : ℚ) + offset e L j a = b := by
  apply shifted_exponents _ _ _ (primitive_gcd V) (logDeriv j t / t)
  intro a
  have hd := congrArg (logDeriv j) (he a)
  rw [logDeriv_mul, logDeriv_mul, scalar_constant, mul_zero, zero_add,
    logDeriv_product, logDeriv_inc] at hd
  apply mul_right_cancel₀ (multiplierProduct_ne e L a)
  rw [mul_assoc (logDeriv j t / t), he, ← mul_assoc (logDeriv j t / t), div_mul_cancel₀ _ ht]
  unfold pDiff
  linear_combination hd

theorem stable_monomials (ht : t ≠ 0) (he : ∀ a, inc (primitive V a) * multiplierProduct e L a =
    t * scalar (L+1) (rationalMinor v a)) {a m} (hm : m ∈ (primitive V a).support) :
    primitive V a = monomial m ((primitive V a).coeff m) := by
  refine eq_monomial_of_support_subset_singleton ?_
  intro n hn
  ext j
  obtain ⟨b, hb⟩ := stable_exponents e L V ht he j
  exact_mod_cast add_right_cancel ((hb a n hn).trans (hb a m hm).symm)


private theorem common_order {x : Functions (L+1)} {d : ℚ} {a : Fin r → Fin h}
    (ht : t ≠ 0) (he : x * multiplierProduct e L a = t * scalar (L+1) d)
    (hx : x ≠ 0) : order x = order t := by
  have hd : d ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at he
    exact mul_ne_zero hx (multiplierProduct_ne e L a) he
  have h := congrArg order he
  rw [order_laws.mul _ _ hx (multiplierProduct_ne e L a),
    order_laws.mul _ _ ht (scalar_ne hd _), scalar_order hd, multiplierProduct_order,
    add_zero, add_zero] at h
  exact h

theorem stable_common_order (ht : t ≠ 0)
    (he : ∀ a, inc (primitive V a) * multiplierProduct e L a =
      t * scalar (L+1) (rationalMinor v a)) : order t = 0 := by
  obtain ⟨a, ha⟩ := exists_minor (rows_independent V)
  have hp := primitive_ne V ha
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  rw [← common_order e L ht (he a) (inc_ne hp), stable_monomials e L V ht he hm]
  exact monomial_order m (mem_support_iff.mp hm)

theorem stable_order (ht : t ≠ 0) (ho : order t = 0) (i₀ : Fin h)
    (he : ∀ a, transformedMinor e i₀ L V a * multiplierProduct e L a =
      t * scalar (L+1) (rationalMinor (sumColumn v i₀) a))
    {I} (hi : I ∈ support e i₀ L V) : orderAt e i₀ L V I = 0 := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp hi
  have hs : ((words e i₀ L V).filter fun b ↦ labels b = labels a).Nonempty :=
    ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩
  unfold orderAt
  dsimp only
  rw [dite_eq_left hs]
  obtain ⟨b, hb, hh⟩ := exists_mem_eq_inf' hs fun b ↦ order (transformedMinor e i₀ L V b)
  rw [hh, common_order e L ht (he b) ((mem_words e i₀ L V b).mp (mem_filter.mp hb).1), ho]

theorem stable_bound (ht : t ≠ 0)
    (he : ∀ a, inc (primitive V a) * multiplierProduct e L a =
      t * scalar (L+1) (rationalMinor v a)) :
    ∃ b : ℝ, ∀ I, ColumnBasis v univ I →
      0 ≤ b - ∑ i ∈ I, (e L L i : ℝ) ∧
      (3 : ℝ)^L * (b - ∑ i ∈ I, (e L L i : ℝ)) ≤ arrayDegree V := by
  obtain ⟨b, hb⟩ := stable_exponents e L V ht he (Fin.last L)
  have hv : ∃ a, rationalMinor v a ≠ 0 := by
    obtain ⟨a, ha⟩ := exists_minor (rows_independent V)
    refine ⟨a, fun h ↦ ?_⟩
    have h' := he a
    rw [h, map_zero, mul_zero] at h'
    exact mul_ne_zero (inc_ne (primitive_ne V ha)) (multiplierProduct_ne e L a) h'
  refine ⟨b, fun I hi ↦ ?_⟩
  obtain ⟨a, rfl, ha⟩ := column_word hv hi
  have hp : primitive V a ≠ 0 := by
    intro h
    have h' := he a
    rw [h, map_zero, zero_mul] at h'
    exact mul_ne_zero ht (scalar_ne ha _) h'.symm
  have hu : minor (rows V) a ≠ 0 := by
    intro h
    have h' := primitive_eq V a
    rw [h, mul_zero] at h'
    exact inc_ne hp h'
  obtain ⟨m, hm⟩ := support_nonempty.mpr hp
  have he' : (b : ℝ) - ∑ i ∈ labels a, (e L L i : ℝ) = m (Fin.last L) := by
    rw [labels, sum_image (minor_injective hu).injOn, sub_eq_iff_eq_add]
    have h' := hb a m hm
    simp [offset, exponentColumn] at h'
    exact_mod_cast h'.symm
  rw [he']
  refine ⟨Nat.cast_nonneg _, le_trans ?_ (primitive_degree_le V a)⟩
  rw [← degree_inc hp, stable_monomials e L V ht he hm,
    monomial_degree m (mem_support_iff.mp hm), mul_comm]
  exact single_le_sum (f := fun j ↦ (m j : ℝ) * 3^j.val)
    (fun j _ ↦ by positivity) (mem_univ (Fin.last L))


/-- Full invariant case of Proposition 4.1 for the constructed system.
No specialization, monomial or pivot hypotheses remain. -/
theorem constant_data (i₀ : Fin h) (hs : ∀ j, Stable (connection e L j) V) :
    (system e L i₀).ConstantData (e L L) i₀ ((3 : ℝ)^L) V := by
  obtain ⟨t, v, ht, he, htr⟩ := stable_arrays e L V hs
  have ho := stable_common_order e L V ht he
  obtain ⟨b, hb⟩ := stable_bound e L V ht he
  refine ⟨Nat.cast_nonneg _, v, b, ?_, fun I hi ↦ (hb I hi).1, fun I hi ↦ (hb I hi).2⟩
  intro I hi
  have hv : ∃ a, rationalMinor (sumColumn v i₀) a ≠ 0 := by
    obtain ⟨a, ha, ha'⟩ := unchanged_minor e i₀ (rows V) (rows_independent V)
    refine ⟨a, fun h ↦ ?_⟩
    have hh := htr i₀ a
    rw [transformedMinor, ha', h, map_zero, mul_zero] at hh
    exact mul_ne_zero (mul_ne_zero (normalizer_ne V) ha) (multiplierProduct_ne e L a) hh
  obtain ⟨a, rfl, ha⟩ := column_word hv hi
  have h : a ∈ words e i₀ L V := by
    rw [mem_words]
    intro hh
    have hu := htr i₀ a
    rw [hh, zero_mul] at hu
    exact mul_ne_zero ht (scalar_ne ha _) hu.symm
  have hI : labels a ∈ support e i₀ L V := mem_image.mpr ⟨a, h, rfl⟩
  exact ⟨hI, stable_order e L V ht ho i₀ (htr i₀) hI⟩

theorem invariant_case (i₀ : Fin h) (hs : ∀ j, Stable (connection e L j) V)
    {c : Fin h → ℝ} (hc : BlockCosts (e L L) c i₀ ((3 : ℝ)^L)) (ht : ∑ i, c i ≤ 0)
    (hp : ∀ i, i ≠ i₀ → 0 ≤ c i) : (system e L i₀).gap c V ≤ 0 :=
  (system e L i₀).invariant_bound ((system e L i₀).invariant_of_constant
    (by positivity) (constant_data e L V i₀ hs)) hc ht hp

end FloorProduct.Geometry
