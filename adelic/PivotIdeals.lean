module

public import RankLifts

/-! The successive polynomial entries have prescribed gcds. Their
product recovers the complementary primitive minor up to a unit. -/
@[expose] public noncomputable section
namespace FloorProduct.Rank
open Finset Module Geometry
open scoped Classical

variable {h d s : ℕ} (V : Submodule (Functions d) (Fin h → Functions d))

private theorem kills_all {g : Fin h → Polys d} (hg : kills (rows V) g)
    (v : Fin h → Functions d) (hm : v ∈ V) : ∑ i, inc (g i) * v i = 0 := by
  let c := fun i ↦ (finBasis (Functions d) V).repr (⟨v,hm⟩ : V) i
  have he : ∑ i, c i • rows V i = v := by
    have hx := congrArg V.subtype ((finBasis (Functions d) V).sum_repr ⟨v,hm⟩)
    rw [map_sum] at hx
    simp only [map_smul] at hx
    exact hx
  conv_lhs => rw [← he]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun j _ ↦ ?_
  simp_rw [mul_left_comm (inc _) (c j),← mul_sum]
  rw [show ∑ i, inc (g i) * rows V j i = 0 from hg j,mul_zero]

theorem pivot_ideals {a : Fin (finrank (Functions d) V) → Fin h}
    (ha : primitive V a ≠ 0) (p : Fin s → Fin h) (hp : Function.Injective p)
    (hm : ∀ i k, a k ≠ p i) (hc : ∀ l, l ∉ labels a → ∃ j, p j = l) :
    ∃ G : Fin s → Polys d, (∀ j, G j ≠ 0) ∧ Associated (∏ j, G j) (primitive V a) ∧
    ∀ j (u : Polys d), u ∣ G j ↔ ∀ g : Fin h → Polys d,
      kills (rows V) g → (∀ i < j, g (p i) = 0) → u ∣ g (p j) := by
  let r := finrank (Functions d) V
  let : NormalizedGCDMonoid (Polys d) := Classical.arbitrary _
  let D := fun j ↦ (available r p j).gcd (primitive V)
  have hav (j) : a ∈ available r p j := mem_available.mpr fun i _ ↦ hm i
  have hn (j) : D j ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨a,hav j,ha⟩
  have hd (j : Fin s) : D j.val ∣ D (j.val+1) :=
    Finset.gcd_mono fun _ hb ↦ mem_available.mpr fun i h ↦
      mem_available.mp hb i (Nat.lt_succ_of_lt h)
  choose G hG using hd
  have hg (j : Fin s) : G j ≠ 0 :=
    right_ne_zero_of_mul (by rw [← hG]; exact hn _)
  refine ⟨G,hg,?_,?_⟩
  · have hu := primitive_gcd V (D 0) fun b ↦
      Finset.gcd_dvd (mem_available.mpr (by simp))
    have hs : primitive V a ∣ D s := by
      apply Finset.dvd_gcd
      intro b hb
      apply primitive_divides V ha
      intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      by_contra hlo
      obtain ⟨j,hj⟩ := hc _ hlo
      exact mem_available.mp hb j j.isLt k hj.symm
    let f : ℕ → Polys d := fun n ↦ if h : n < s then G ⟨n,h⟩ else 1
    have he (n : ℕ) (hn : n ≤ s) : D n = D 0 * ∏ j ∈ range n, f j := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [prod_range_succ,← mul_assoc,← ih (by omega)]
        exact (hG ⟨n,hn⟩).trans (by simp only [f, dite_eq_left (show n < s from hn)])
    have ht : D s = (∏ j, G j) * D 0 := by
      rw [he s le_rfl, ← Fin.prod_univ_eq_prod_range f s,mul_comm]
      simp [f]
    refine (associated_mul_unit_right _ _ hu).trans ?_
    rw [← ht]
    exact associated_of_dvd_dvd (Finset.gcd_dvd (hav s)) hs
  intro j u
  constructor
  · intro hu g ho hz
    apply hu.trans
    rw [← mul_dvd_mul_iff_left (hn j.val),← hG]
    refine dvd_trans ?_ (Finset.gcd_mul_right' (available r p j.val) (primitive V) (g (p j))).dvd
    apply Finset.dvd_gcd
    intro b hb
    rw [mul_comm]
    exact delete_divisor V j _ (fun _ hm ↦ Finset.gcd_dvd hm) (kills_all V ho) hz hb
  intro hu
  rw [← mul_dvd_mul_iff_left (hn j.val),← hG]
  apply Finset.dvd_gcd
  intro b hb
  have hm' : D j.val ∣ primitive V b :=
    Finset.gcd_dvd (mem_available.mpr fun i hi ↦ mem_available.mp hb i (by omega))
  obtain ⟨y,hy⟩ := hm'
  obtain ⟨g,hg,he,hz⟩ := cofactor_lift (primitive_eq V) hp j (D j.val) (hn _)
    (fun _ hw ↦ Finset.gcd_dvd hw) hb hy
  rw [hy,← he]
  exact mul_dvd_mul_left _ (hu g hg hz)

end FloorProduct.Rank
