module

public import RankGrowth

/-! Cutting a shell in two coordinate directions. The error counts only
points near a face of the shell. -/

@[expose] public noncomputable section
namespace FloorProduct.Rank
open scoped Classical

private abbrev Shell (d t a : ℕ) :=
  {x : Simplex d t // ¬ (monomialDegree x.val + a ≤ t)}

private theorem face (L t a b : ℕ) :
    (Fintype.card {x : Shell (L+2) t a // x.val.val 0 < b} : ℝ) ≤
      (a:ℝ)*b*((t:ℝ)+1)^L := by
  let f : {x : Shell (L+2) t a // x.val.val 0 < b} →
      (Fin a × Fin b) × (Fin L → Fin (t+1)) := fun x ↦
    ((⟨t - monomialDegree x.val.val.val, by
      have h := x.val.property
      have hu := x.val.val.property
      omega⟩, ⟨_,x.property⟩), fun i ↦ ⟨x.val.val.val i.succ.succ, Nat.lt_succ_of_le
        ((le_degree x.val.val.val _).trans x.val.val.property)⟩)
  have hi : Function.Injective f := by
    rintro ⟨⟨⟨x,hx⟩,_⟩,_⟩ ⟨⟨⟨y,hy⟩,_⟩,_⟩ heq
    have hh : t - monomialDegree x = t - monomialDegree y := congrArg (fun u ↦ u.1.1.val) heq
    have hz : x 0 = y 0 := congrArg (fun u ↦ u.1.2.val) heq
    have ha (i : Fin L) : x i.succ.succ = y i.succ.succ := congrArg (fun u ↦ (u.2 i).val) heq
    have hd : monomialDegree x = monomialDegree y := by omega
    simp only [monomialDegree, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero,
      mul_one, hz, ha] at hd
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    funext i
    dsimp only
    exact Fin.cases hz (fun j ↦ Fin.cases (by omega) ha j) i
  have h := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_fun] at h
  exact_mod_cast h

private theorem shifted_shell (L t a b : ℕ) :
    (Fintype.card {x : Shell (L+1) t a // ¬ x.val.val 0 < b} : ℝ) ≤
      count (L+1) t b - count (L+1) t (a+b) := by
  by_cases h : b ≤ t
  · have he : count (L+1) t b - count (L+1) t (a+b) =
        count (L+1) (t-b) 0 - count (L+1) (t-b) a := by
      simp only [count,ite_eq_left h,zero_add,Nat.sub_zero,
        Nat.le_sub_iff_add_le h, Nat.sub_sub, add_comm b a]
    rw [he, shell_count]
    let shift (x : Fin (L+1) → ℕ) : Fin (L+1) → ℕ :=
      Fin.cons (x 0 - b) (fun i ↦ x i.succ)
    have deg (x : Fin (L+1) → ℕ) (hx : ¬ x 0 < b) :
        monomialDegree (shift x) + b = monomialDegree x := by
      simp only [monomialDegree, Fin.sum_univ_succ, shift, Fin.cons_zero, Fin.cons_succ,
        Fin.val_zero,pow_zero,mul_one]
      omega
    let f : {x : Shell (L+1) t a // ¬ x.val.val 0 < b} → Shell (L+1) (t-b) a :=
      fun x ↦ ⟨⟨shift x.val.val.val,by
        have hu := x.val.val.property
        have hd := deg _ x.property
        omega⟩, by
        have hu := x.val.property
        have hd := deg _ x.property
        dsimp only
        omega⟩
    have hi : Function.Injective f := by
      rintro ⟨⟨⟨x,_⟩,_⟩,hx⟩ ⟨⟨⟨y,_⟩,_⟩,hy⟩ heq
      have hxy : shift x = shift y := congrArg (fun u ↦ u.val.val) heq
      have hz := congrFun hxy 0
      simp only [shift,Fin.cons_zero] at hz
      apply Subtype.ext
      apply Subtype.ext
      apply Subtype.ext
      funext i
      dsimp only at hx hy ⊢
      exact Fin.cases (by omega) (fun j ↦ by simpa [shift] using congrFun hxy j.succ) i
    exact_mod_cast Fintype.card_le_of_injective f hi
  · have hs : IsEmpty {x : Shell (L+1) t a // ¬ x.val.val 0 < b} := by
      refine ⟨fun x ↦ x.property ?_⟩
      exact ((le_degree x.val.val.val _).trans x.val.val.property).trans_lt (lt_of_not_ge h)
    rw [Fintype.card_eq_zero]
    simp [count,h,show ¬ a+b ≤ t by omega]

theorem double_bound (L t a b : ℕ) (hL : 1 ≤ L) :
    count (L+1) t 0 - count (L+1) t a - count (L+1) t b + count (L+1) t (a+b) ≤
      (a:ℝ)*b*((t:ℝ)+1)^(L-1) := by
  obtain _|L := L
  · omega
  have hp := shifted_shell (L+1) t a b
  rw [Fintype.card_subtype_compl, Nat.cast_sub (Fintype.card_subtype_le _)] at hp
  rw [shell_count, Nat.add_sub_cancel]
  linarith only [hp,face L t a b]

end FloorProduct.Rank
