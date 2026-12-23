module

public import Paper

public section
open Polynomial

open Filter Finset Classical
open scoped ENNReal Topology
namespace ProductCertificate

theorem boxes (a b : ℕ) (hb : 1 < b) (ha : b < a) (hc : a.Coprime b)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      Real.log (1 + |(T n : ℝ) - ((a:ℝ)/b)^(3^(n+1) : ℕ)|) ≤ ↑(3^(n+1) : ℕ) * δ)
    {s : ℕ} (e : Fin s → ℤ) (hs : 2 ≤ s) (he : Function.Injective e)
    (μ : Fin s → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    let θ := fun n : ℕ => (T n : ℝ) / (∏ i ∈ range n, (T i : ℝ))^2
    let H := fun x : Fin s → ℤ => ((univ.sup fun i => (x i).natAbs : ℕ) : ℝ)
    let L := fun (x : Fin s → ℤ) (u : ℝ) => ∑ i, (x i:ℝ) * u ^ e i
    let W := fun (x : Fin s → ℤ) (u : ℝ) =>
      (∏ i, max 1 |(x i : ℝ)|) / H x * |L x u|
    let R := ∀ J : Finset (Fin s), 2 ≤ J.card →
      ∃ i ∈ J, ∃ u ∈ J, ∃ v ∈ J, ∑ l ∈ J.erase i, μ l < (e v : ℝ) - e u
    let small := fun (ν : Fin s → ℝ) (n : ℕ) (x : Fin s → ℤ) =>
      ∀ i, |(x i:ℝ)| ≤ (T n:ℝ) ^ ν i
    let good := fun ν => ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, 1 ≤ H x →
      small ν n x → (T n:ℝ)^(-η) ≤ W x (θ n)
    (R → good μ) ∧
    (R ↔ ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin s → ℝ)] μ, good ν) ∧
    (R ↔ ∀ᶠ ν in 𝓝[Set.Ici (0 : Fin s → ℝ)] μ,
      ∀ᶠ n in atTop, ∀ x, x ≠ 0 → small ν n x → L x (θ n) ≠ 0) :=
  ⟨FloorProduct.rational_boxes ⟨a,b,hb,ha,hc⟩ hT ht s hs e he μ hμ,
   FloorProduct.rational_region ⟨a,b,hb,ha,hc⟩ hT ht hs he hμ⟩

theorem limit (a b : ℕ) (hb : 1 < b) (ha : b < a) (hc : a.Coprime b)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      Real.log (1 + |(T n : ℝ) - ((a:ℝ)/b)^(3^(n+1) : ℕ)|) ≤ ↑(3^(n+1) : ℕ) * δ)
    {s : ℕ} (e : Fin s → ℤ) (hs : 2 ≤ s) (he : Function.Injective e) :
    let A := (a:ℝ)/b
    let t := A^3 / (∏' n : ℕ, (T n:ℝ) / A^(3^(n+1) : ℕ))^2
    let H := fun x : Fin s → ℤ => ((univ.sup fun i => (x i).natAbs : ℕ) : ℝ)
    let L := fun (x : Fin s → ℤ) (u : ℝ) => ∑ i, (x i:ℝ) * u ^ e i
    let W := fun (x : Fin s → ℤ) (u : ℝ) =>
      (∏ i, max 1 |(x i : ℝ)|) / H x * |L x u|
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x, M ≤ H x → H x ^ (-ε) ≤ W x t) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ x, M ≤ H x → H x ^ (1-(s:ℝ)-ε) ≤ |L x t|) ∧
    IsLUB {w : ℝ | ∀ M : ℝ, ∃ x, M ≤ H x ∧ 0 < |L x t| ∧ |L x t| < H x ^ (-w)}
      ((s:ℝ)-1) ∧ Transcendental ℤ t ∧
    ∀ d : ℕ, 1 ≤ d → IsLUB {w : ℝ | {p : ℤ[X] | p.natDegree ≤ d ∧
      0 < |aeval t p| ∧ |aeval t p| <
        ((univ.sup fun i => ((toFn (d+1) p) i).natAbs : ℕ) : ℝ) ^ (-w)}.Infinite} (d:ℝ) :=
  FloorProduct.rational_limit ⟨a,b,hb,ha,hc⟩ hT ht hs he

theorem discrepancy (a b : ℕ) (hb : 1 < b) (ha : b < a) (hc : a.Coprime b)
    (T : ℕ → ℕ) (hT : ∀ n, 0 < T n)
    (ht : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      Real.log (1 + |(T n : ℝ) - ((a:ℝ)/b)^(3^(n+1) : ℕ)|) ≤ ↑(3^(n+1) : ℕ) * δ)
    {s : ℕ} (e : Fin s → ℤ) (hs : 1 ≤ s) (he : Function.Injective e) (h₀ : ∀ i, e i ≠ 0) :
    let θ := fun n : ℕ => (T n : ℝ) / (∏ i ∈ range n, (T i : ℝ))^2
    let A := (a:ℝ)/b
    let t := A^3 / (∏' n : ℕ, (T n:ℝ) / A^(3^(n+1) : ℕ))^2
    let v : Fin (s+1) → ℤ := Fin.cons 0 e
    let err := fun (u : ℝ) (z : ℤ) (N : ℕ) (lo hi : Fin s → ℝ) =>
      let y := fun (j : ℕ) (i : Fin s) => Int.fract ((z + (j:ℝ)) * u ^ e i)
      |(((range N).filter fun j => ∀ i, lo i ≤ y j i ∧ y j i < hi i).card : ℝ) -
        N * ∏ i, (hi i - lo i)|
    ∃ k : ℕ, (1 ≤ k ∧ (∀ i j, i ≠ j → k ≤ (v i - v j).natAbs) ∧
      ∃ i j, i ≠ j ∧ (v i - v j).natAbs = k) ∧
      ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
        ∀ lo hi : Fin s → ℝ, (∀ i, 0 ≤ lo i) → (∀ i, lo i ≤ hi i) → (∀ i, hi i ≤ 1) →
        (∀ (n : ℕ) (z : ℤ) (N : ℕ), (N:ℝ) ≤ (T n:ℝ)^k →
          err (θ n) z N lo hi ≤ C * (T n:ℝ)^η) ∧
        ∀ (z : ℤ) (N : ℕ), 1 ≤ N → err t z N lo hi ≤ C * (N:ℝ)^η :=
  by
    intro θ A t v err
    obtain ⟨k,hk,h⟩ := FloorProduct.rational_discrepancy ⟨a,b,hb,ha,hc⟩ hT ht hs he h₀
    refine ⟨k,hk,?_⟩
    intro η hη
    obtain ⟨C,hC,hf,hl⟩ := h η hη
    refine ⟨C,hC,?_⟩
    intro lo hi h1 h2 h3
    exact ⟨fun n z N hn => hf n z N hn ⟨lo,hi,h1,h2,h3⟩,
      fun z N hn => hl z N hn ⟨lo,hi,h1,h2,h3⟩⟩

end ProductCertificate
