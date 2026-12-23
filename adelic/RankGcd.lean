module

public import RankPivot

/-! Successive gcds of Plücker coordinates after deleting pivot
columns. Their quotients divide the leading entries of all polynomial
relations, and their degrees add up to the full array degree. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Finset Module Geometry
open scoped Classical

variable {h d s : ℕ}

def available (r : ℕ) (p : Fin s → Fin h) (j : ℕ) :=
  univ.filter fun a : Fin r → Fin h ↦ ∀ i : Fin s, i.val < j → ∀ k, a k ≠ p i

theorem mem_available {r : ℕ} {p : Fin s → Fin h} {j : ℕ} {a : Fin r → Fin h} :
    a ∈ available r p j ↔ ∀ i : Fin s, i.val < j → ∀ k, a k ≠ p i := by
  simp [available]

theorem degree_of_dvd {x y : Polys d} (hy : y ≠ 0) (h : x ∣ y) :
    polyDegree x ≤ polyDegree y := by
  obtain ⟨u,rfl⟩ := h
  rw [polyDegree_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact le_add_of_nonneg_right (polyDegree_nonneg _)

variable (V : Submodule (Functions d) (Fin h → Functions d))

theorem top_column :
    ∃ a, primitive V a ≠ 0 ∧ arrayDegree V = polyDegree (primitive V a) := by
  obtain ⟨b,hb⟩ := exists_minor (rows_independent V)
  let S := univ.filter fun i ↦ primitive V i ≠ 0
  obtain ⟨a,ha,hm⟩ := S.exists_max_image (fun i ↦ (arc (primitive V i)).natDegree)
    ⟨b,mem_filter.mpr ⟨mem_univ _,primitive_ne V hb⟩⟩
  refine ⟨a,(mem_filter.mp ha).2,le_antisymm ?_ (primitive_degree_le V a)⟩
  apply Nat.cast_le.mpr
  apply Finset.sup_le
  intro i _
  by_cases he : primitive V i = 0
  · simp [he]
  exact hm i (mem_filter.mpr ⟨mem_univ _,he⟩)

theorem delete_divisor {p : Fin s → Fin h} (j : Fin s) (D : Polys d)
    (hd : ∀ b ∈ available (finrank (Functions d) V) p (j.val+1), D ∣ primitive V b)
    {g : Fin h → Polys d} (hg : ∀ v ∈ V, ∑ i, inc (g i) * v i = 0)
    (hz : ∀ i < j, g (p i) = 0)
    {a} (ha : a ∈ available (finrank (Functions d) V) p j.val) :
    D ∣ g (p j) * primitive V a := by
  by_cases hi : ∃ k, a k = p j
  · obtain ⟨k,hk⟩ := hi
    by_cases hn : primitive V a = 0
    · rw [hn,mul_zero]
      exact dvd_zero _
    have he := pivot_sum V hg a k
    rw [← add_sum_erase _ _ (mem_univ (p j))] at he
    have hh : Function.update a k (p j) = a := by rw [← hk,Function.update_eq_self]
    rw [hh] at he
    rw [eq_neg_of_add_eq_zero_left he]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro l hl
    by_cases hl' : ∃ i < j, p i = l
    · obtain ⟨i,hi,rfl⟩ := hl'
      rw [hz i hi,zero_mul]
      exact dvd_zero _
    apply dvd_mul_of_dvd_right
    apply hd
    apply mem_available.mpr
    intro i hi r
    by_cases hr : r = k
    · rw [hr,Function.update_self]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|he
      · rw [Fin.ext he]
        exact (mem_erase.mp hl).1
      exact fun h ↦ hl' ⟨i,he,h.symm⟩
    rw [Function.update_of_ne hr]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|he
    · rw [Fin.ext he,← hk]
      exact fun h ↦ hr (primitive_injective V hn h)
    exact mem_available.mp ha i he r
  apply dvd_mul_of_dvd_right
  apply hd
  apply mem_available.mpr
  intro i h k
  rcases (Nat.le_of_lt_succ h).eq_or_lt with he|he
  · rw [Fin.ext he]
    exact fun h ↦ hi ⟨k,h⟩
  exact mem_available.mp ha i he k

theorem pivot_factors :
    let s := h - finrank (Functions d) V
    ∃ (p : Fin s → Fin h) (G : Fin s → Polys d),
      (∀ j, G j ≠ 0) ∧ arrayDegree V = ∑ j, polyDegree (G j) ∧
      ∀ g : Fin h → Polys d, (∀ v ∈ V, ∑ i, inc (g i) * v i = 0) →
      ((∀ j, g (p j) = 0) → g = 0) ∧
      ∀ j, (∀ i < j, g (p i) = 0) → G j ∣ g (p j) := by
  let s := h - finrank (Functions d) V
  let r := finrank (Functions d) V
  let : NormalizedGCDMonoid (Polys d) := Classical.arbitrary _
  obtain ⟨a,ha,htop⟩ := top_column V
  have hc : (labels a)ᶜ.card = s := by
    rw [card_compl,labels,card_image_of_injective _ (primitive_injective V ha),
      card_univ,Fintype.card_fin,Fintype.card_fin]
  let e := (Finset.equivFinOfCardEq hc).symm
  let p := fun j ↦ (e j).val
  let D := fun j ↦ (available r p j).gcd (primitive V)
  have hp (i) : p i ∉ labels a := mem_compl.mp (e i).property
  have hh (l) (hl : l ∉ labels a) : ∃ i, p i = l := by
    obtain ⟨i,hi⟩ := e.surjective ⟨l,mem_compl.mpr hl⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  have hm (j) : a ∈ available r p j :=
    mem_available.mpr fun i _ k h ↦ hp i (mem_image.mpr ⟨k,mem_univ _,h⟩)
  have hn (j) : D j ≠ 0 :=
    Finset.gcd_ne_zero_iff.mpr ⟨a,hm j,ha⟩
  have hd (j : Fin s) : D j.val ∣ D (j.val+1) :=
    Finset.gcd_mono fun _ hb ↦ mem_available.mpr fun i h ↦
      mem_available.mp hb i (Nat.lt_succ_of_lt h)
  choose G hG using hd
  have hg (j : Fin s) : G j ≠ 0 :=
    right_ne_zero_of_mul (by rw [← hG]; exact hn _)
  refine ⟨p,G,hg,?_,fun g ho ↦ ⟨?_,?_⟩⟩
  · have h₀ : polyDegree (D 0) = 0 := by
      have hu := primitive_gcd V (D 0) fun b ↦
        Finset.gcd_dvd (mem_available.mpr (by simp))
      apply le_antisymm _ (polyDegree_nonneg _)
      simpa [polyDegree] using degree_of_dvd one_ne_zero (hu.dvd : D 0 ∣ 1)
    have hs : primitive V a ∣ D s := by
      apply Finset.dvd_gcd
      intro b hb
      apply primitive_divides V ha
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      by_contra hlo
      obtain ⟨j,hj⟩ := hh _ hlo
      exact mem_available.mp hb j j.isLt k hj.symm
    have he (j : Fin s) :
        polyDegree (G j) = polyDegree (D (j.val+1)) - polyDegree (D j.val) := by
      rw [hG,polyDegree_mul (hn _) (hg _),add_sub_cancel_left]
    rw [htop,sum_congr rfl (fun j _ ↦ he j),
      Fin.sum_univ_eq_sum_range (fun j ↦ polyDegree (D (j+1)) - polyDegree (D j)) s,
      sum_range_sub (fun j ↦ polyDegree (D j)) s,h₀,sub_zero]
    exact le_antisymm (degree_of_dvd (hn _) hs) (degree_of_dvd ha (Finset.gcd_dvd (hm s)))
  · intro hz
    apply complementary_zero V ha ho
    intro l hl
    obtain ⟨i,rfl⟩ := hh l hl
    exact hz i
  · intro j hz
    rw [← mul_dvd_mul_iff_left (hn j.val),← hG]
    refine dvd_trans ?_ (Finset.gcd_mul_right' (available r p j.val) (primitive V) (g (p j))).dvd
    apply Finset.dvd_gcd
    intro b hb
    rw [mul_comm]
    exact delete_divisor V j _ (fun _ hm ↦ Finset.gcd_dvd hm) ho hz hb

end FloorProduct.Rank
