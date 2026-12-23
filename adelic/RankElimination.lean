module

public import RankFree

/-! Finite-place elimination on actual polynomial coefficient lists.
Restriction to the next pivot has kernel the next step of the flag. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical

variable {h d s t : ℕ} {A : Base} {F : Ultrafilter ℕ} {T : ℕ → ℕ}
  {z : ℕ → Fin h → ℤ}

def entry (i : Fin h) : (Fin h × Simplex d t → ℚ) →ₗ[ℚ] Polys d where
  toFun x := fromList x i
  map_add' x y := by simp [fromList,add_smul,sum_add_distrib]
  map_smul' a x := by simp [fromList,smul_sum,mul_smul]

def flag (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
    (d t : ℕ) (p : Fin s → Fin h) (j : ℕ) :
    Submodule ℚ (Fin h × Simplex d t → ℚ) :=
  (finiteMap A F T z d t).ker ⊓ ⨅ i : Fin s, ⨅ _ : i.val < j, (entry (p i)).ker

theorem mem_flag (p : Fin s → Fin h) (x : Fin h × Simplex d t → ℚ) (j : ℕ) :
    x ∈ flag A F T z d t p j ↔
    polynomialRelation A T F z (fromList x) ∧ ∀ i : Fin s, i.val < j → fromList x (p i) = 0 := by
  rw [flag,Submodule.mem_inf,finite_kernel]
  simp only [Submodule.mem_iInf,LinearMap.mem_ker]
  rfl

/-- The pivot entries at step j are multiples of a fixed G j with
multiplier of weighted degree at most t - a j. -/
def PivotMultiples (A : Base) (F : Ultrafilter ℕ) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)
    (p : Fin s → Fin h) (a : Fin s → ℕ) (G : Fin s → Polys d) : Prop :=
  ∀ t, ∀ x : Fin h × Simplex d t → ℚ, polynomialRelation A T F z (fromList x) →
    ∀ j, (∀ i < j, fromList x (p i) = 0) →
      fromList x (p j) ∈ span ℚ (Set.range
        (fun β : {γ : Simplex d t // monomialDegree γ.val + a j ≤ t} ↦ G j * mono β.val))

private theorem one_pivot {p : Fin s → Fin h} {a : Fin s → ℕ} {G : Fin s → Polys d}
    (hp : PivotMultiples A F T z p a G) (j : Fin s) (t : ℕ) :
    (finrank ℚ (flag A F T z d t p j.val) : ℝ) ≤
      count d t (a j) + finrank ℚ (flag A F T z d t p (j.val+1)) := by
  let U := flag A F T z d t p j.val
  let f := (entry (d := d) (t := t) (p j)).comp U.subtype
  have hk : f.ker.map U.subtype = flag A F T z d t p (j.val+1) := by
    ext x
    rw [mem_flag]
    constructor
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨h₁,h₂⟩ := (mem_flag p w.val j.val).mp w.property
      refine ⟨h₁,fun i hi ↦ ?_⟩
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with he|hl
      · rw [Fin.ext he]
        exact LinearMap.mem_ker.mp hw
      exact h₂ i hl
    · rintro ⟨h₁,h₂⟩
      have hu : x ∈ U := (mem_flag p x j.val).mpr ⟨h₁,fun i hi ↦ h₂ i (by omega)⟩
      exact ⟨⟨x,hu⟩,LinearMap.mem_ker.mpr (h₂ j (by omega)),rfl⟩
  let v := fun β : {γ : Simplex d t // monomialDegree γ.val + a j ≤ t} ↦ G j * mono β.val
  have hm : f.range ≤ span ℚ (Set.range v) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨he,hz⟩ := (mem_flag p x.val j.val).mp x.property
    exact hp t x.val he j hz
  have hfin : Module.Finite ℚ ↥(span ℚ (Set.range v)) :=
    Module.Finite.span_of_finite _ (Set.finite_range v)
  have hb := (Submodule.finrank_mono hm).trans (finrank_range_le_card v)
  have hc := low_card (fun _ : Fin 1 ↦ a j) d t
  simp only [Low,Fintype.card_sigma] at hc
  simp at hc
  rw [← hk,finrank_map_subtype_eq]
  change (finrank ℚ U:ℝ) ≤ _
  rw [← f.finrank_range_add_finrank_ker,Nat.cast_add,← hc]
  exact add_le_add_left (Nat.cast_le.mpr hb) _

theorem finite_kernel_bound {p : Fin s → Fin h} {a : Fin s → ℕ} {G : Fin s → Polys d}
    (hp : PivotMultiples A F T z p a G)
    (hi : ∀ g : Fin h → Polys d, polynomialRelation A T F z g → (∀ j, g (p j) = 0) → g = 0)
    (t : ℕ) :
    (finrank ℚ (finiteMap A F T z d t).ker:ℝ) ≤ ∑ j, count d t (a j) := by
  let f := fun j ↦ (finrank ℚ (flag A F T z d t p j):ℝ)
  have h₀ : flag A F T z d t p 0 = (finiteMap A F T z d t).ker := by
    ext x
    rw [mem_flag,finite_kernel]
    simp
  have h₁ : flag A F T z d t p s = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨he,hz⟩ := (mem_flag p x s).mp hx
    exact fromList_zero (hi _ he (fun j ↦ hz j j.isLt))
  have hu : ∑ j : Fin s, (f j.val - f (j.val+1)) ≤ ∑ j, count d t (a j) :=
    sum_le_sum fun j _ ↦ sub_le_iff_le_add.mpr (one_pivot hp j t)
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ f j - f (j+1)) s, sum_range_sub'] at hu
  unfold f at hu
  rw [h₀,h₁] at hu
  simpa using hu

end FloorProduct.Rank
