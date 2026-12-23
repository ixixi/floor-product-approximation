module

public import FloorProduct.VaryingClear

/-! A failure of the varying finite box produces a single exponent array
and integer costs recurring on arbitrarily late blocks. -/

@[expose] public section
noncomputable section
namespace FloorProduct.Varying
open Filter Finset Real Topology

variable {a b E h K L : ℕ} {T : ℕ → ℕ} {u : Fin h → ℕ → ℤ}
  {w : Fin h → Fin (L+1) → ℤ} {A Q p η : ℝ}
  {x c : Fin h → ℤ} {i₀ : Fin h}

def Separated (w : Fin h → Fin (L+1) → ℤ) : Prop :=
  ∀ j, ∀ i k : Fin h, i ≠ k → 2 ≤ |w i j - w k j|

def last (w : Fin h → Fin (L+1) → ℤ) (i : Fin h) := w i (Fin.last L)

theorem separated_windows (hg : Gaps u) (L : ℕ) :
    ∀ᶠ n in atTop, Separated (window u L n) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  filter_upwards [eventually_ge_atTop N] with n hn
  exact fun j ↦ hN (n+j.val) (by omega)

/-- Uniform rounding is possible because the bounded last exponent
column has only finitely many values. The region is checked only on the
current column, so its ordering can change with the stage. -/
theorem block_costs (hh : 0 < h) (E C : ℕ) (μ : Fin h → ℝ) :
    ∀ᶠ Q : ℝ in atTop, ∀ e : Fin h → ℤ, (∀ i, (e i).natAbs ≤ E) → Region e μ →
      ∀ (z : Fin h → ℕ) (i₀ : Fin h),
        (∀ i, (z i : ℝ) ≤ Q * μ i + 1) → (∀ i, z i ≤ z i₀) →
        BlockCosts e (fun i ↦ (costs z i₀ C i : ℝ) + h + 1) i₀ Q := by
  let S : Set (Fin h → ℤ) := {e | (∀ i, (e i).natAbs ≤ E) ∧ Region e μ}
  have hS : S.Finite := by
    apply (Set.Finite.pi (fun _ : Fin h ↦ Set.finite_Icc (-(E:ℤ)) (E:ℤ))).subset
    intro e he i _
    have h := he.1 i
    exact ⟨by omega, by omega⟩
  have hu : ∀ᶠ Q : ℝ in atTop, ∀ e ∈ S, ∀ (z : Fin h → ℕ) (i₀ : Fin h),
      (∀ i, (z i : ℝ) ≤ Q * μ i + 1) → (∀ i, z i ≤ z i₀) →
      BlockCosts e (fun i ↦ (costs z i₀ C i : ℝ) + h + 1) i₀ Q :=
    hS.eventually_all.mpr fun _ he ↦ he.2.rounded hh C
  exact hu.mono fun _ h e he hr ↦ h e ⟨he, hr⟩

private theorem levels_linear (hQ : 0 < Q) (hp : 1 < p) (hx : 1 ≤ height x)
    (hi : height x = |(x i₀ : ℝ)|) (C : ℕ)
    (hη : (h : ℝ) * (C + h + 2 : ℝ) ≤ Q * η)
    {y : Fin h → ℝ} (hf : weight x y < p ^ (-η)) :
    |linear x y| ≤ p ^ (((costs (levels Q p x) i₀ C i₀ : ℝ) - C) / Q) := by
  have h1 := zero_lt_one.trans hp
  have hu := (mul_le_mul_of_nonneg_right (levels_product hQ hp hx hi)
    (abs_nonneg (linear x y))).trans hf.le
  rw [mul_comm, ← le_div_iff₀ (rpow_pos_of_pos h1 _), ← rpow_sub h1] at hu
  refine hu.trans (rpow_le_rpow_of_exponent_le hp.le ?_)
  simp only [costs, ite_true, Int.cast_add, Int.cast_natCast, Int.cast_sub, Int.cast_mul,
    Int.cast_neg, Int.cast_sum, Int.cast_one]
  rw [sub_div' hQ.ne', div_le_div_iff_of_pos_right hQ]
  linarith

private theorem change_scale (hA : 1 < A) (n L : ℕ) (r : ℝ) :
    target A (n+(L+1)) ^ (r / ((3:ℝ)^L * 3)) = target A n ^ r := by
  have he : target A (n+(L+1)) = target A n ^ (3^(L+1) : ℕ) := by
    rw [target, target, ← pow_mul, exponent, exponent, ← pow_add,
      show n+(L+1)+1 = n+1+(L+1) by omega]
  rw [he, ← Real.rpow_natCast_mul (zero_le_one.trans (target_one hA n))]
  push_cast
  rw [pow_succ (3:ℝ) L, mul_div_cancel₀ _ (by positivity : (3:ℝ)^L * 3 ≠ 0)]

/-- A recurring solution of the fixed Laurent block, with the distinguished
coordinate replaced by the linear form divided by its own monomial. -/
def BlockSolution (A : ℝ) (T : ℕ → ℕ) (w : Fin h → Fin (L+1) → ℤ)
    (i₀ : Fin h) (c : Fin h → ℤ) : Prop :=
  ∃ B : ℝ, ∃ᶠ n in atTop, ∃ z : Fin h → ℤ, z ≠ 0 ∧
    (∀ i, |(z i : ℝ)| ≤ target A n ^ B) ∧
    |linear z (monomial A T w n) / monomial A T w n i₀| ≤ target A n ^ c i₀ ∧
    ∀ i, i ≠ i₀ → |(z i : ℝ)| ≤ target A n ^ c i

private def Small (A : ℝ) (T : ℕ → ℕ) (u : Fin h → ℕ → ℤ) (L n : ℕ)
    (i₀ : Fin h) (C : ℕ) (c : Fin h → ℤ) (D : ℝ) : Prop :=
  ∃ x : Fin h → ℤ, 1 ≤ height x ∧ height x ≤ target A (n+(L+1)) ^ D ∧
    |linear x (fun i ↦ partialProd A T (u i) (n+(L+1)))| ≤ target A n ^ ((c i₀ : ℝ) - C) ∧
    ∀ i, i ≠ i₀ → |(x i : ℝ)| ≤ target A n ^ ((c i : ℝ) - C)

private theorem absorb {X y z : ℝ} {K : ℕ} {d : ℤ} (hX : 0 < X) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hu : y ≤ X ^ K * X) (hv : z ≤ X ^ ((d : ℝ) - ((K+1 : ℕ):ℝ))) :
    y * z ≤ X ^ d := by
  refine (mul_le_mul hu hv hz (hy.trans hu)).trans_eq ?_
  rw [← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add hX, add_sub_cancel, Real.rpow_intCast]

private theorem block_of_repeat {D : ℝ} (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a:ℝ)/b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a:ℝ)/b) T)
    (hu : ∀ i j, (u i j).natAbs ≤ E)
    (hk : ∀ᶠ n in atTop, ∀ v : ℕ → ℤ, (∀ j, (v j).natAbs ≤ E) →
      (numerator a b T E n v : ℝ) ≤ target ((a:ℝ)/b) n ^ K)
    (hf : ∃ᶠ n in atTop, window u L n = w ∧ Small ((a:ℝ)/b) T u L n i₀ (K+1) c D) :
    BlockSolution ((a:ℝ)/b) T w i₀ c := by
  let A := (a:ℝ)/b
  obtain ⟨_,hp,hpos⟩ := product hA hT ht (hu i₀)
  have hlim : Tendsto (fun n ↦ (partialProd A T (u i₀) (n+(L+1)))⁻¹)
      atTop (𝓝 (coord A T (u i₀))⁻¹) :=
    (hp.tendsto_prod_nat.comp (tendsto_add_atTop_nat (L+1))).inv₀ hpos.ne'
  obtain ⟨B,hB⟩ := hlim.bddAbove_range
  refine ⟨(K:ℝ) + ((3:ℝ)^L * 3) * D, ?_⟩
  refine (hf.and_eventually (hk.and ((target_top hA).eventually (eventually_ge_atTop B)))).mono ?_
  rintro n ⟨⟨hw,x,hx,hxp,hl,hc⟩,hkn,hbn⟩
  let z := fun i ↦ (numerator a b T E n (u i) : ℤ) * x i
  have hX := target_one hA n
  have hX₀ := zero_lt_one.trans_le hX
  have hz (i) : |(z i : ℝ)| = (numerator a b T E n (u i) : ℝ) * |(x i : ℝ)| := by
    simp only [z, Int.cast_mul, Int.cast_natCast, abs_mul, Nat.abs_cast]
  refine ⟨z,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨j,hj⟩ := height_witness x i₀.pos
    have hzp : 0 < |(z j : ℝ)| := by
      rw [hz]
      exact mul_pos (Nat.cast_pos.mpr (numerator_pos ha hb hT _ _ _))
        ((zero_lt_one.trans_le hx).trans_eq hj)
    simp [h] at hzp
  · intro i
    have he : target A (n+(L+1)) ^ D = target A n ^ (((3:ℝ)^L * 3) * D) := by
      rw [← change_scale hA n L]
      congr 1
      field_simp
    rw [hz,Real.rpow_add hX₀, Real.rpow_natCast]
    exact mul_le_mul (hkn _ (hu i)) ((coeff_le x i).trans (hxp.trans_eq he)) (abs_nonneg _)
      (by positivity)
  · have h₁ := positive hA hT (u i₀) n
    have h₂ := positive hA hT (u i₀) (n+(L+1))
    have hinv : (partialProd A T (u i₀) (n+(L+1)))⁻¹ ≤ target A n :=
      (hB ⟨n,rfl⟩).trans hbn
    have he : linear z (monomial A T w n) / monomial A T w n i₀ =
        (numerator a b T E n (u i₀) : ℝ) * (partialProd A T (u i₀) (n+(L+1)))⁻¹ *
          linear x (fun i ↦ partialProd A T (u i) (n+(L+1))) := by
      rw [← hw, cleared_linear ha hb hT hu, numerator_eq ha hb hT (hu i₀),
        split_product A T u L n i₀, mul_inv, ← mul_assoc, mul_assoc _ (partialProd A T (u i₀) n),
        mul_inv_cancel₀ h₁.ne']
      ring
    rw [he,abs_mul,abs_of_nonneg (show 0 ≤ (numerator a b T E n (u i₀) : ℝ) *
      (partialProd A T (u i₀) (n+(L+1)))⁻¹ by positivity)]
    exact absorb hX₀ (by positivity) (abs_nonneg _)
      (mul_le_mul (hkn _ (hu i₀)) hinv (by positivity) (by positivity)) hl
  · intro i hi
    rw [hz]
    exact absorb hX₀ (Nat.cast_nonneg _) (abs_nonneg _)
      ((hkn _ (hu i)).trans (le_mul_of_one_le_right (by positivity) hX)) (hc i hi)

/-- A counterexample yields fixed integer costs and a fixed array on each
sufficiently long block, without requiring the supports of x to be fixed. -/
theorem failing_block (ha : 0 < a) (hb : 0 < b) (hA : 1 < (a:ℝ)/b)
    (hT : ∀ n, 0 < T n) (ht : SmallError ((a:ℝ)/b) T)
    (hh : 0 < h) (hu : Bounded u) (hg : Gaps u) (hf : ¬ BoxEstimate ((a:ℝ)/b) T u) :
    ∀ᶠ L : ℕ in atTop, ∃ (w : Fin h → Fin (L+1) → ℤ) (i₀ : Fin h) (c : Fin h → ℤ),
      Separated w ∧ (∑ i, ((c i : ℝ) + h + 1)) = 0 ∧ (∀ i, i ≠ i₀ → 0 ≤ c i) ∧
      BlockCosts (last w) (fun i ↦ (c i : ℝ) + h + 1) i₀ ((3:ℝ)^L) ∧
      BlockSolution ((a:ℝ)/b) T w i₀ c := by
  let A := (a:ℝ)/b
  obtain ⟨E,hE⟩ := hu
  obtain ⟨K,hK⟩ := numerator_bound ha hb hA hT ht E
  let C := K+1
  unfold BoxEstimate at hf
  push Not at hf
  obtain ⟨μ,hμ,η,hη,hfail⟩ := hf
  obtain ⟨j,_,hj⟩ := univ.exists_max_image μ ⟨⟨0, hh⟩, mem_univ _⟩
  let D := μ j / 3
  have htop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)
  filter_upwards [htop.eventually (block_costs hh E C μ),
    htop.eventually (eventually_ge_atTop ((h:ℝ) * (C + h + 2 : ℝ) / η))] with L hq hη'
  let Q := (3:ℝ)^L
  have hQ : 0 < Q*3 := by unfold Q; positivity
  have hloss : (h:ℝ) * (C + h + 2 : ℝ) ≤ Q * 3 * η :=
    ((div_le_iff₀ hη).mp hη').trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) (by norm_num)) hη.le)
  let S : Set (Fin h → ℕ) := {z | ∀ i, (z i : ℝ) ≤ Q * μ i + 1}
  have hS : S.Finite := by
    apply (Set.Finite.pi (fun i : Fin h ↦ Set.finite_Iic ⌈Q * μ i + 1⌉₊)).subset
    intro z hz i _
    exact Nat.cast_le.mp ((hz i).trans (Nat.le_ceil _))
  let W : Set (Fin h → Fin (L+1) → ℤ) :=
    {w | ∀ i j, (w i j).natAbs ≤ E}
  have hW : W.Finite := by
    apply (Set.Finite.pi (fun _ : Fin h ↦ Set.Finite.pi (fun _ : Fin (L+1) ↦
      Set.finite_Icc (-(E:ℤ)) (E:ℤ)))).subset
    intro w hw i _ j _
    have := hw i j
    exact ⟨by omega,by omega⟩
  have hrec : ∃ᶠ n in atTop, ∃ w ∈ W, ∃ i₀ : Fin h, ∃ z ∈ S,
      Separated w ∧ Region (last w) μ ∧ (∀ i, z i ≤ z i₀) ∧
      window u L n = w ∧ Small A T u L n i₀ C (costs z i₀ C) D := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨N',hN'⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and (separated_windows hg L))
    obtain ⟨m,hm,⟨hreg,x,hx,hb,hsmall⟩,hp⟩ := frequently_atTop.mp (hfail.and_eventually
      ((target_top hA).eventually (eventually_gt_atTop 1))) (N'+(L+1))
    let n := m-(L+1)
    have he : n+(L+1) = m := Nat.sub_add_cancel (by omega)
    obtain ⟨hn,hsep⟩ := hN' n (by unfold n; omega)
    obtain ⟨i₀,hi⟩ := height_witness x hh
    refine ⟨n,hn,window u L n,fun i j ↦ hE i _,i₀,levels (Q*3) (target A m) x,
      ?_,hsep,?_,levels_max hQ hp hi,rfl,x,hx,?_,?_,?_⟩
    · intro i
      have hb' := levels_le hQ hp (μ := fun i ↦ μ i / 3)
        (fun i ↦ div_nonneg (hμ i) (by norm_num)) hb i
      exact hb'.trans_eq (by ring)
    · have hm' : m - 1 = n + L := by omega
      rw [hm'] at hreg
      exact hreg
    · rw [he,hi]
      exact (hb i₀).trans (Real.rpow_le_rpow_of_exponent_le hp.le
        (div_le_div_of_nonneg_right (hj _ (mem_univ _)) (by norm_num)))
    · rw [he, ← change_scale hA n L,he]
      exact levels_linear hQ hp hx hi C hloss hsmall
    · intro i hne
      simp only [costs, ite_eq_right hne, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]
      rw [← change_scale hA n L,he]
      exact levels_bound hQ hp x i
  obtain ⟨w,hw₀,hw⟩ := hW.frequently_exists.mp hrec
  obtain ⟨i₀,hi⟩ := frequently_exists.mp hw
  obtain ⟨z,hz,hr⟩ := hS.frequently_exists.mp hi
  obtain ⟨hsep,hreg,hmax,_⟩ := hr.exists.choose_spec
  refine ⟨w,i₀,costs z i₀ C,hsep,costs_sum z i₀ C,?_,
    hq (last w) (fun i ↦ hw₀ i (Fin.last L)) hreg z i₀ hz hmax,
    block_of_repeat ha hb hA hT ht hE hK (D := D) (hr.mono fun _ h ↦ h.2.2.2)⟩
  intro i hi
  simp only [costs, ite_eq_right hi]
  positivity

end FloorProduct.Varying
