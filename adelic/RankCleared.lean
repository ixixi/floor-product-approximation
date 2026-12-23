module

public import RankColumns
public import MonomialOrder
import all Plucker

/-! Multiplying the distinguished column by the clearing monomial
leaves its initial order unchanged. The normalized minors then have
actual polynomial representatives, including at repeated columns. -/
@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Module Finset Geometry MvPolynomial

variable {h : ℕ} (e : Profile h) (i₀ : Fin h) (L : ℕ)
    (V : Submodule (Functions (L+1)) (Fin h → Functions (L+1)))

def realRows (i : Fin (finrank (Functions (L+1)) V)) (k : Fin h) :=
  if k = i₀ then ∑ l, (∏ j, variableY j ^ powers L e i₀ l j) * rows V i l else rows V i k

private theorem clearing_ratio (i : Fin h) :
    (∏ j, variableY j ^ powers L e i₀ i j) =
      laurent (fun j ↦ (Rank.multiplier L e j : ℤ)) *
        (Geometry.multiplier e L i / Geometry.multiplier e L i₀) := by
  unfold Geometry.multiplier laurent
  rw [← prod_div_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← zpow_sub₀ (variableY_ne j), ← zpow_add₀ (variableY_ne j), ← zpow_natCast,
    powers_cast]
  rfl

private theorem cleared_polynomial (a : Fin (finrank (Functions (L+1)) V) → Fin h) :
    ∃ q : Polys (L+1), inc q = normalizer V * minor (realRows e i₀ L V) a := by
  by_cases hi : Function.Injective a
  · by_cases h : i₀ ∈ labels a
    · obtain ⟨k, _, hk⟩ := mem_image.mp h
      let c := fun l ↦ ∏ j, (X j : Polys (L+1)) ^ powers L e i₀ l j
      have hm : minor (realRows e i₀ L V) a =
          ∑ l, inc (c l) * minor (rows V) (Function.update a k l) := by
        rw [← det_replace (rows V) a k (fun l ↦ inc (c l)) univ, minor]
        congr 1
        ext i j
        rw [Matrix.updateCol_apply]
        by_cases hj : j = k
        · subst j
          simp [realRows, selected, hk, c, map_prod, variableY, Finset.sum_apply]
        · have hj' : a j ≠ i₀ := fun h ↦ hj (hi (h.trans hk.symm))
          simp [realRows, selected, hj, hj']
      refine ⟨∑ l, c l * primitive V (Function.update a k l), ?_⟩
      rw [map_sum, hm, mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [map_mul, primitive_eq]
      ring
    · refine ⟨primitive V a, ?_⟩
      rw [primitive_eq, minor, minor]
      congr 2
      ext i j
      have hj : a j ≠ i₀ := fun hh ↦ h (mem_image.mpr ⟨j, mem_univ j, hh⟩)
      simp [selected, realRows, hj]
  · have hz : minor (realRows e i₀ L V) a = 0 :=
      of_not_not (fun hh ↦ hi (minor_injective hh))
    exact ⟨0, by rw [map_zero, hz, mul_zero]⟩

theorem cleared_array :
    ∃ q : (Fin (finrank (Functions (L+1)) V) → Fin h) → Polys (L+1), ∀ a,
    inc (q a) = normalizer V * minor (realRows e i₀ L V) a ∧
    (q a = 0 ↔ transformedMinor e i₀ L V a = 0) ∧
    (q a ≠ 0 → polyOrder (q a) = order (transformedMinor e i₀ L V a)) := by
  let M := laurent (fun j ↦ (Rank.multiplier L e j : ℤ))
  let d : Fin h → Functions (L+1) := fun t ↦ if t = i₀ then M else 1
  have hd (i) : d i ≠ 0 := by
    unfold d
    split
    · exact laurent_ne _
    · exact one_ne_zero
  have ho (i) : order (d i) = 0 := by
    unfold d
    split
    · exact order_laurent _
    · exact order_laws.one
  have he : realRows e i₀ L V = fun i t ↦ d t * shear e i₀ (rows V i) t := by
    funext i t
    by_cases ht : t = i₀
    · subst t
      simp only [realRows, d, shear, ite_true, sum_div, mul_sum]
      refine sum_congr rfl fun l _ ↦ ?_
      rw [clearing_ratio]
      unfold M
      ring
    · simp [realRows, d, shear, ht]
  choose q hq using cleared_polynomial e i₀ L V
  refine ⟨q, fun a ↦ ⟨hq a, ?_⟩⟩
  have hx : inc (q a) = (∏ i, d (a i)) * transformedMinor e i₀ L V a := by
    rw [hq, he, weighted_minor, transformedMinor]
    ring
  have hn : (∏ i, d (a i)) ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ hd _
  have hz : q a = 0 ↔ transformedMinor e i₀ L V a = 0 := by
    rw [← map_eq_zero_iff _ inc_injective, hx, mul_eq_zero, or_iff_right hn]
  refine ⟨hz, fun hp ↦ ?_⟩
  rw [← order_inc hp, hx, order_laws.mul _ _ hn (mt hz.mpr hp),
    order_laws.prod _ _ hn, sum_eq_zero (fun i _ ↦ ho (a i)), zero_add]

end FloorProduct.Rank
