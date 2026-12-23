module

public import Filtrations

/-! Actual columns of the weighted polynomial test at one cutoff.
We clear the Laurent row by a common monomial, a unit at the centre.
This retains its true rate at infinity. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Rank
open Filter Finset Module Submodule FloorRigidity FloorRigidity.Adelic
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {h d L N : ℕ} {i₀ : Fin h} {e : Profile h}

theorem degree_mono {α β : Fin d → ℕ} (h : α ≤ β) :
    monomialDegree α ≤ monomialDegree β :=
  sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (h j)

theorem degree_add (α β : Fin d → ℕ) :
    monomialDegree (α+β) = monomialDegree α + monomialDegree β := by
  simp [monomialDegree,add_mul,sum_add_distrib]

theorem le_degree (α : Fin d → ℕ) (j : Fin d) : α j ≤ monomialDegree α :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < 3^j.val)).trans
    (single_le_sum (f := fun i ↦ α i * 3^i.val) (fun _ _ ↦ Nat.zero_le _) (mem_univ j))

/-- Weighted simplex with the true weights 1,3,...,3^(d-1). -/
def Simplex (d N : ℕ) := {α : Fin d → ℕ // monomialDegree α ≤ N}

instance (d N : ℕ) : Fintype (Simplex d N) := by
  have hf : {α : Fin d → ℕ | monomialDegree α ≤ N}.Finite := by
    apply (Set.Finite.pi fun _ : Fin d ↦ Set.finite_Iic N).subset
    exact fun α hα j _ ↦ (le_degree α j).trans hα
  exact hf.fintype

section Span
variable {G : Type*} [CommRing G] [Algebra ℚ G]

def term (z : G) (y : Fin d → G) (α : Fin d → ℕ) := z * ∏ j, y j ^ α j

def piece (z : Fin h → G) (y : Fin d → G) (N : ℕ) : Submodule ℚ G :=
  span ℚ (Set.range (fun p : Fin h × Simplex d N ↦ term (z p.1) y p.2.val))

theorem term_mem (z : Fin h → G) (y : Fin d → G) (i : Fin h)
    {α : Fin d → ℕ} (hα : monomialDegree α ≤ N) :
    term (z i) y α ∈ piece z y N :=
  subset_span ⟨(i,⟨α,hα⟩),rfl⟩

/-- Binomial change of coordinates with a reserved initial monomial. -/
theorem mixed_mem (z : Fin h → G) {x y : Fin d → G} {k : ℚ} (hk : k ≠ 0)
    (hxy : ∀ j, x j = y j + algebraMap ℚ G k) (i : Fin h)
    {α γ : Fin d → ℕ} (hαγ : monomialDegree α + monomialDegree γ ≤ N) :
    term (term (z i) y α) x γ ∈ piece z y N := by
  let a : Filtration.Box (Fin d) N := fun j ↦
    ⟨γ j, Nat.lt_succ_of_le ((le_degree γ j).trans (by omega))⟩
  let g : Unit → G := fun _ ↦ term (z i) y α
  change Filtration.columns N g x ((),a) ∈ _
  rw [Filtration.columns_translate g hxy]
  apply Submodule.sum_mem
  intro b _
  by_cases he : Filtration.translateEntry k a b = 0
  · rw [he,zero_smul]
    exact zero_mem _
  apply Submodule.smul_mem
  let β := fun j ↦ (b j).val
  have hle : β ≤ γ := fun j ↦ (Filtration.translateEntry_ne_zero hk |>.mp he) j
  have hu := term_mem z y i (α := α+β) (by rw [degree_add]; have := degree_mono hle; omega : _ ≤ N)
  simpa only [Filtration.columns, g, term, Pi.add_apply, pow_add, prod_mul_distrib,
    mul_assoc, β] using hu

theorem piece_le (z : Fin h → G) {x y : Fin d → G} {k : ℚ} (hk : k ≠ 0)
    (hxy : ∀ j, x j = y j + algebraMap ℚ G k) (N : ℕ) :
    piece z x N ≤ piece z y N := by
  apply span_le.mpr
  rintro _ ⟨⟨i,γ⟩,rfl⟩
  have h : monomialDegree (0 : Fin d → ℕ) + monomialDegree γ.val ≤ N := by
    simpa [monomialDegree] using γ.property
  simpa [term] using mixed_mem z hk hxy i h

theorem piece_shift (z : Fin h → G) (y : Fin d → G) (N : ℕ) :
    piece z (fun j ↦ y j - 1) N = piece z y N := by
  apply le_antisymm
  · exact piece_le z (neg_ne_zero.mpr one_ne_zero) (fun _ ↦ by simp [sub_eq_add_neg]) N
  · exact piece_le z one_ne_zero (fun _ ↦ by simp) N

end Span

/-- Every column can be cleared independently. The height and gap estimates
only use the resulting factors at the all-ones point. -/
def multiplier (L : ℕ) (e : Profile h) (j : Fin (L+1)) :=
  2 * (univ.sup fun i ↦ (e L j.val i).natAbs)

def powers (L : ℕ) (e : Profile h) (i₀ i : Fin h) (j : Fin (L+1)) :=
  ((multiplier L e j : ℤ) + (e L j.val i - e L j.val i₀)).toNat

theorem powers_cast (L : ℕ) (e : Profile h) (i₀ i : Fin h) (j : Fin (L+1)) :
    (powers L e i₀ i j : ℤ) = (multiplier L e j : ℤ) + (e L j.val i - e L j.val i₀) := by
  have h (l : Fin h) : (e L j.val l).natAbs ≤ univ.sup fun k ↦ (e L j.val k).natAbs :=
    le_sup (f := fun k ↦ (e L j.val k).natAbs) (mem_univ l)
  have := h i
  have := h i₀
  unfold powers multiplier
  omega

variable (A : Base) (T : ℕ → ℕ) (z : ℕ → Fin h → ℤ)

theorem cleared_ratio (hT : ∀ n, 0 < T n) (n L : ℕ) (e : Profile h) (i₀ i : Fin h) :
    rationalMonomial A T L n e i / rationalMonomial A T L n e i₀ *
      (∏ j, blockPoint A T (L+1) n j ^ multiplier L e j) =
      ∏ j, blockPoint A T (L+1) n j ^ powers L e i₀ i j := by
  unfold rationalMonomial
  rw [← prod_div_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j _ ↦ ?_
  have hp : 0 < blockPoint A T (L+1) n j :=
    div_pos (by exact_mod_cast hT _) (A.X_pos _)
  rw [mul_comm,← zpow_sub₀ hp.ne',← zpow_natCast,← zpow_add₀ hp.ne',
    ← zpow_natCast _ (powers L e i₀ i j),powers_cast]

theorem cleared_first (hT : ∀ n, 0 < T n) (n L : ℕ) (e : Profile h) (i₀ : Fin h) :
    transformed A T L z e i₀ n * (∏ j, blockPoint A T (L+1) n j ^ multiplier L e j) =
      ∑ i, monomialColumn A T z i (powers L e i₀ i) n := by
  simp only [transformed, sum_div, sum_mul]
  apply sum_congr rfl
  intro i _
  rw [monomialColumn,← cleared_ratio A T hT]
  ring

end FloorProduct.Rank
