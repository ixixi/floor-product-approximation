module

public import RankGcd
public import Cramer

/-! Polynomial lifts in complementary columns, by the cofactor identity.
Dividing every coefficient by the gcd from the preceding step is crucial. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Finset Geometry
open scoped Classical

variable {h r s d : ℕ} {p : Fin s → Fin h} {u : Fin r → Fin h → Functions d}
  {q : (Fin r → Fin h) → Polys d} {c : Functions d}

def kills (u : Fin r → Fin h → Functions d) (v : Fin h → Polys d) : Prop :=
  ∀ i, ∑ l, inc (v l) * u i l = 0

theorem cofactor_lift (hc : ∀ a, inc (q a) = c * minor u a)
    (hp : Function.Injective p) (j : Fin s) (D : Polys d) (hn : D ≠ 0)
    (hd : ∀ b ∈ available r p j.val, D ∣ q b)
    {a} (ha : a ∈ available r p (j.val+1))
    {y : Polys d} (hy : q a = D * y) :
    ∃ v, kills u v ∧ v (p j) = y ∧ ∀ i < j, v (p i) = 0 := by
  have hm (k) : D ∣ q (Function.update a k (p j)) := by
    apply hd
    apply mem_available.mpr
    intro i hi l
    by_cases h : l = k
    · rw [h,Function.update_self]
      exact hp.ne (ne_of_gt (show i < j from hi))
    rw [Function.update_of_ne h]
    exact mem_available.mp ha i (by omega) l
  choose b hb using hm
  let v := fun l ↦ (if p j = l then y else 0) - ∑ k, (if a k = l then b k else 0)
  have he (i) (hi : i.val ≤ j.val) : v (p i) = if j = i then y else 0 := by
    have hz (k) : a k ≠ p i := mem_available.mp ha i (by omega) k
    simp [v,hz,hp.eq_iff]
  refine ⟨v,?_,by simp [he j le_rfl],fun i hi ↦ by rw [he i hi.le,ite_eq_right hi.ne']⟩
  intro i
  have h : ∑ k, inc (b k) * u i (a k) = inc y * u i (p j) := by
    apply mul_left_cancel₀ (inc_ne hn)
    rw [mul_sum,← mul_assoc,← map_mul,← hy,hc,mul_assoc,← cofactor_identity,mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc,← map_mul,← hb,hc,mul_assoc]
  simp only [v,map_sub,map_sum,sub_mul,sum_sub_distrib,sum_mul]
  rw [sum_comm (s := univ) (t := (univ : Finset (Fin r)))]
  simpa [apply_ite,ite_mul] using sub_eq_zero.mpr h.symm

theorem lift_factors (hc : ∀ a, inc (q a) = c * minor u a)
    (hp : Function.Injective p) {a} (hq : q a ≠ 0) (ha : ∀ i k, a k ≠ p i) :
    ∃ G : Fin s → Polys d, (∀ j, G j ≠ 0) ∧
      (∑ j, polyOrder (G j)) ≤ polyOrder (q a) ∧
      ∀ j, ∃ (f : available r p (j.val+1) → Polys d)
        (v : available r p (j.val+1) → Fin h → Polys d),
        (∀ w, (∀ b, w ∣ f b) → IsUnit w) ∧
        ∀ b, kills u (v b) ∧ v b (p j) = G j * f b ∧ ∀ i < j, v b (p i) = 0 := by
  let : NormalizedGCDMonoid (Polys d) := Classical.arbitrary _
  let D := fun j ↦ (available r p j).gcd q
  have hm (j) : a ∈ available r p j := mem_available.mpr fun i _ ↦ ha i
  have hn (j) : D j ≠ 0 := Finset.gcd_ne_zero_iff.mpr ⟨a,hm j,hq⟩
  have hd (j : Fin s) : D j.val ∣ D (j.val+1) :=
    Finset.gcd_mono fun _ hb ↦ mem_available.mpr fun i h ↦
      mem_available.mp hb i (Nat.lt_succ_of_lt h)
  choose G hG using hd
  have hg (j : Fin s) : G j ≠ 0 :=
    right_ne_zero_of_mul (by rw [← hG]; exact hn _)
  refine ⟨G,hg,?_,?_⟩
  · have he (j : Fin s) :
        polyOrder (G j) = polyOrder (D (j.val+1)) - polyOrder (D j.val) := by
      rw [hG,polyOrder_mul (hn _) (hg _),add_sub_cancel_left]
    rw [sum_congr rfl (fun j _ ↦ he j),
      Fin.sum_univ_eq_sum_range (fun j ↦ polyOrder (D (j+1)) - polyOrder (D j)) s,
      sum_range_sub (fun j ↦ polyOrder (D j)) s]
    obtain ⟨t,ht⟩ : D s ∣ q a := Finset.gcd_dvd (hm s)
    have ht' : t ≠ 0 := right_ne_zero_of_mul (ht ▸ hq)
    rw [ht,polyOrder_mul (hn _) ht']
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  intro j
  have hf (b : available r p (j.val+1)) : D (j.val+1) ∣ q b.val := Finset.gcd_dvd b.property
  choose f hf' using hf
  have hv (b : available r p (j.val+1)) := cofactor_lift hc hp j (D j.val) (hn _)
    (fun _ hr ↦ Finset.gcd_dvd hr) b.property
    (y := G j * f b) (by rw [hf' b,hG,mul_assoc])
  choose v hv using hv
  refine ⟨f,v,?_,hv⟩
  intro w hw
  have hx : D (j.val+1) * w ∣ D (j.val+1) := by
    apply Finset.dvd_gcd
    intro b hb
    change _ ∣ q (⟨b,hb⟩ : available r p (j.val+1)).val
    rw [hf']
    exact mul_dvd_mul_left _ (hw _)
  exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (hn (j.val+1))).mp (by simpa using hx))

end FloorProduct.Rank
