module

public import FloorProduct.Spacing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite Fourier smoothing by samples of powers of the Fejér kernel. -/
@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace FloorProduct.Fourier

variable {K H D m : ℕ} {x u : ℝ}

/-- The additive character of period one. -/
def E (x : ℝ) : ℂ := exp (x * (2 * Real.pi * I))

theorem E_add (x y : ℝ) : E (x+y) = E x * E y := by
  rw [E, ofReal_add, add_mul, exp_add]; rfl

theorem E_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    E (∑ i ∈ s, f i) = ∏ i ∈ s, E (f i) := by
  rw [E, ofReal_sum, sum_mul, exp_sum]; rfl

@[simp] theorem E_zero : E 0 = 1 := by simp [E]
@[simp] theorem E_int (n : ℤ) : E n = 1 := by
  rw [E, ofReal_intCast, exp_int_mul_two_pi_mul_I]

@[simp] theorem norm_E (x : ℝ) : ‖E x‖ = 1 := by
  rw [E, show (x:ℂ) * (2 * Real.pi * I) = ↑(x * (2 * Real.pi)) * I by
    push_cast; ring, norm_exp_ofReal_mul_I]

theorem E_neg (x : ℝ) : E (-x) = conj (E x) := by
  rw [E, E, ← exp_conj]
  simp [map_ofNat]

theorem E_sub_int (x : ℝ) (n : ℤ) : E (x-n) = E x := by
  rw [sub_eq_add_neg, E_add, ← Int.cast_neg, E_int, mul_one]

theorem E_lower (x : ℝ) : 4 * distance x ≤ ‖E x - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| ≤ 1/2 := abs_sub_round x
  rw [← E_sub_int x (round x), E,
    show ((x - (round x : ℝ) : ℝ) : ℂ) * (2 * Real.pi * I) =
        I * ↑(2 * Real.pi * y) by unfold y; push_cast; ring,
    norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2),
    show 2 * Real.pi * y / 2 = Real.pi * y by ring]
  have hb : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hl := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc,
      div_mul_cancel₀ _ Real.pi_ne_zero] at hl
  change 4 * |y| ≤ _
  linarith

def geom (D : ℕ) (x : ℝ) : ℂ := ∑ j ∈ range D, E (j*x)

@[simp] theorem geom_zero (D : ℕ) : geom D 0 = D := by simp [geom]

theorem geom_identity (D : ℕ) (x : ℝ) :
    geom D x * (E x - 1) = E (D*x) - 1 := by
  have h (n : ℕ) : E (n*x) = E x ^ n := by
    rw [E, ofReal_mul, ofReal_natCast, mul_assoc, exp_nat_mul]; rfl
  simpa only [geom, h] using (geom_sum_mul (E x) D)

theorem geom_trivial (D : ℕ) (x : ℝ) : ‖geom D x‖ ≤ D := by
  exact (norm_sum_le _ _).trans (by simp)

theorem geom_bound (D : ℕ) (hx : 0 < distance x) : ‖geom D x‖ ≤ 1 / distance x := by
  rw [le_div_iff₀ hx]
  have h := mul_le_mul_of_nonneg_left (E_lower x) (norm_nonneg (geom D x))
  rw [← norm_mul, geom_identity] at h
  have h' := h.trans (norm_sub_le _ _)
  rw [norm_E, norm_one] at h'
  linarith

theorem geom_grid {n : ℤ} (hn : |n| < (H:ℤ)) :
    geom H ((n:ℝ) / H) = if n = 0 then (H:ℂ) else 0 := by
  have hH : 0 < (H:ℝ) := by exact_mod_cast ((abs_nonneg _).trans_lt hn)
  by_cases h : n = 0
  · simp [h]
  rw [ite_eq_right h]
  have hne : E ((n:ℝ) / H) ≠ 1 := by
    intro he
    obtain ⟨z, hz⟩ := exp_eq_one_iff.mp he
    have hz' : (n:ℝ)/H = z := by
      apply ofReal_injective
      rw [ofReal_intCast]
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
        (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero) hz
    have hz₀ : |(z:ℝ)| < 1 := by
      rw [← hz', abs_div, abs_of_pos hH, div_lt_one hH]
      exact_mod_cast hn
    have hz₁ : |z| < (1:ℤ) := by exact_mod_cast hz₀
    obtain rfl : z = 0 := by rw [abs_lt] at hz₁; omega
    simp [h, hH.ne'] at hz'
  have hi := geom_identity H ((n:ℝ)/H)
  rw [mul_div_cancel₀ _ hH.ne', E_int, sub_self] at hi
  exact (mul_eq_zero.mp hi).resolve_right (sub_ne_zero.mpr hne)

/-- The unnormalised kernel is the m-th power of the squared geometric sum. -/
def kernel (D m : ℕ) (x : ℝ) := (‖geom D x‖ ^ 2) ^ m

private theorem kernel_one (D : ℕ) (x : ℝ) :
    (kernel D 1 x : ℂ) = ∑ i ∈ range D, ∑ j ∈ range D, E (((i:ℝ)-j)*x) := by
  rw [kernel, pow_one, ← normSq_eq_norm_sq, ← mul_conj, geom, map_sum, sum_mul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sub_mul, sub_eq_add_neg, E_add, E_neg]

theorem square_mass (hD : D ≤ H) (x : ℝ) :
    ∑ j ∈ range H, kernel D 1 (x - j / (H:ℝ)) = H * (D:ℝ) := by
  apply ofReal_injective
  rw [ofReal_sum, ofReal_mul, ofReal_natCast, ofReal_natCast]
  simp_rw [kernel_one]
  rw [sum_comm]
  have aux (a : ℕ) (ha : a ∈ range D) :
      (∑ j ∈ range H, ∑ b ∈ range D, E (((a:ℝ)-b) * (x-j/(H:ℝ)))) = H := by
    rw [sum_comm]
    rw [sum_eq_single_of_mem a ha]
    · simp
    intro b hb hba
    have hn : |(b:ℤ)-a| < (H:ℤ) := by
      rw [abs_lt]
      rw [mem_range] at ha hb
      omega
    have h := geom_grid hn
    rw [ite_eq_right (by omega : (b:ℤ)-a ≠ 0)] at h
    calc
      _ = E (((a:ℝ)-b) * x) * geom H (((b:ℤ)-a:ℤ)/ (H:ℝ)) := by
        rw [geom, mul_sum]
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← E_add]; congr 1; push_cast; ring
      _ = 0 := by rw [h, mul_zero]
  rw [sum_congr rfl aux]
  simp [mul_comm]

theorem kernel_poly (hd : m * (D-1) ≤ K) :
    ∃ c : ℤ → ℂ, ∀ x, (kernel D m x : ℂ) = ∑ n ∈ band K, c n * E (n*x) := by
  let T := Fintype.piFinset (fun _ : Fin m ↦ range D ×ˢ range D)
  let f (v : Fin m → ℕ × ℕ) : ℤ := ∑ i, (((v i).1 : ℤ) - (v i).2)
  have hf (v) (hv : v ∈ T) : f v ∈ band K := by
    rw [band, mem_Icc, ← abs_le]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h (i : Fin m) (_ : i ∈ univ) : |((v i).1 : ℤ) - (v i).2| ≤ ↑(D-1 : ℕ) := by
      have ⟨h₁,h₂⟩ := mem_product.mp (Fintype.mem_piFinset.mp hv i)
      rw [mem_range] at h₁ h₂
      rw [abs_le]; omega
    refine (sum_le_card_nsmul _ _ _ h).trans ?_
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast hd
  refine ⟨fun n ↦ ((T.filter fun v ↦ f v = n).card : ℂ), fun x ↦ ?_⟩
  calc
    _ = ∏ _i : Fin m, (kernel D 1 x : ℂ) := by simp [kernel]
    _ = ∏ _i : Fin m, ∑ a ∈ range D ×ˢ range D,
        E (((a.1:ℝ)-a.2)*x) := by simp only [kernel_one, sum_product]
    _ = ∑ v ∈ T, E (f v*x) := by
      rw [prod_univ_sum]
      refine sum_congr rfl fun v _ ↦ ?_
      simp only [f, Int.cast_sum, Int.cast_sub, Int.cast_natCast, sum_mul, E_sum]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hf]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun v hv ↦ by rw [(mem_filter.mp hv).2]

private theorem grid_orthogonal (hH : 2*K < H) {n k : ℤ} (hn : n ∈ band K)
    (hk : k ∈ band K) (x : ℝ) :
    ∑ j ∈ range H, E (n * (x - j/(H:ℝ))) * E (k * (j/(H:ℝ))) =
      if n = k then E (n*x) * H else 0 := by
  have h : |k-n| < (H:ℤ) := by
    rw [band, mem_Icc] at hn hk
    rw [abs_lt]; omega
  calc
    _ = E (n*x) * geom H (((k-n:ℤ):ℝ)/H) := by
      rw [geom, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← E_add, ← E_add]
      congr 1; push_cast; ring
    _ = _ := by
      simp only [geom_grid h, sub_eq_zero, eq_comm (a := k)]
      split <;> simp

theorem grid_spectrum (hH : 2*K < H) (f : ℝ → ℝ) (c : ℤ → ℂ)
    (hf : ∀ x, (f x : ℂ) = ∑ n ∈ band K, c n * E (n*x)) {k : ℤ}
    (hk : k ∈ band K) (x : ℝ) :
    ∑ j ∈ range H, (f (x - j/(H:ℝ)) : ℂ) * E (k * (j/(H:ℝ))) = c k * (E (k*x) * H) := by
  simp_rw [hf, sum_mul]
  rw [sum_comm, sum_eq_single_of_mem k hk]
  · simp_rw [mul_assoc, ← mul_sum, grid_orthogonal hH hk hk, ite_true]
  intro n hn hne
  simp_rw [mul_assoc, ← mul_sum, grid_orthogonal hH hn hk, ite_eq_right hne, mul_zero]

/-- Sampling at more than twice the degree kills aliasing. Positivity bounds
every spectral coefficient by the total mass divided by the grid size. -/
theorem grid_normalization (hH : 2*K < H) (hd : m * (D-1) ≤ K) (hD : 1 ≤ D) :
    ∃ (c : ℤ → ℂ) (A : ℝ), 0 < A ∧ ((D:ℝ)^2)^m ≤ A ∧
      (∀ x, (kernel D m x : ℂ) = ∑ n ∈ band K, c n * E (n*x)) ∧
      (∀ x, ∑ j ∈ range H, kernel D m (x - j/(H:ℝ)) = A) ∧
      c 0 * H = A ∧ ∀ n ∈ band K, ‖c n‖ * H ≤ A := by
  obtain ⟨c,hc⟩ := kernel_poly hd
  let A := ∑ j ∈ range H, kernel D m (0 - j/(H:ℝ))
  have hpos (x : ℝ) : 0 ≤ kernel D m x := by unfold kernel; positivity
  have hbound : ((D:ℝ)^2)^m ≤ A := by
    have h := single_le_sum (s := range H) (f := fun j : ℕ ↦ kernel D m (0-j/(H:ℝ)))
      (fun j _ ↦ hpos _) (show 0 ∈ range H from mem_range.mpr (by omega))
    simpa [kernel, A] using h
  have hz : (0:ℤ) ∈ band K := by simp [band]
  have he (x : ℝ) :
      ((∑ j ∈ range H, kernel D m (x - j/(H:ℝ)) : ℝ) : ℂ) = c 0 * H := by
    simpa using grid_spectrum hH _ c hc hz x
  refine ⟨c, A, (by positivity : 0 < ((D:ℝ)^2)^m).trans_le hbound,
      hbound, hc, fun x ↦ ofReal_injective ((he x).trans (he 0).symm), (he 0).symm, ?_⟩
  intro n hn
  have h := grid_spectrum hH _ c hc hn 0
  simp only [mul_zero, E_zero, one_mul] at h
  rw [← norm_natCast (α := ℂ) H, ← norm_mul, ← h]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun j _ ↦ by
    rw [norm_mul, norm_E, mul_one, norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos _)])

/-- One quadratic factor is summed exactly. The other m factors use the
geometric sum estimate on the tail. -/
theorem grid_tail (hD : 1 ≤ D) (hd : D ≤ H) (hu : 0 < u)
    {A : ℝ} (ha : ((D:ℝ)^2)^(m+1) ≤ A)
    (S : Finset ℕ) (hS : S ⊆ range H)
    (h : ∀ j ∈ S, u ≤ distance (x - j/(H:ℝ))) :
    ∑ j ∈ S, kernel D (m+1) (x - j/(H:ℝ)) / A ≤
      (H:ℝ) / D * (1 / (D*u))^(2*m) := by
  have hd₀ : 0 < (D:ℝ) := by positivity
  have ha₀ : 0 < A := (by positivity : 0 < ((D:ℝ)^2)^(m+1)).trans_le ha
  let L := (1/u)^(2*m)
  have hL : 0 ≤ L := by unfold L; positivity
  rw [← sum_div]
  calc
    _ ≤ (∑ j ∈ S, L * kernel D 1 (x - j/(H:ℝ))) / A := by
      apply div_le_div_of_nonneg_right _ ha₀.le
      refine sum_le_sum fun j hj ↦ ?_
      have hb := (geom_bound D (hu.trans_le (h j hj))).trans
        (one_div_le_one_div_of_le hu (h j hj))
      unfold kernel L
      rw [pow_succ, pow_one, pow_mul]
      gcongr
    _ ≤ (∑ j ∈ range H, L * kernel D 1 (x - j/(H:ℝ))) / ((D:ℝ)^2)^(m+1) := by
      have hn (j : ℕ) : 0 ≤ L * kernel D 1 (x - j/(H:ℝ)) := by unfold kernel; positivity
      refine (div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hS
        (fun j _ _ ↦ hn j)) ha₀.le).trans ?_
      exact div_le_div_of_nonneg_left (sum_nonneg fun j _ ↦ hn j) (by positivity) ha
    _ = _ := by
      rw [← mul_sum, square_mass hd]
      unfold L
      rw [pow_succ, ← pow_mul, div_pow, div_pow, mul_pow]
      field_simp

end FloorProduct.Fourier
