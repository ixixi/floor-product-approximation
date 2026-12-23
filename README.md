# Multiplicative approximation for products of integer parts

[Preprint (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex)

Lean 4 proofs of the product limit, the transfer of uniform finite-stage inequalities to that limit, and consequences for integer linear forms. The transfer and its Diophantine consequences **assume** a finite-stage estimate. The repository does not contain a proof of the Subspace Theorem or of that estimate.

## Products

Let $A>1$ be real and set $X_j=A^{3^j}$ for $j\ge 1$. For a positive integer sequence $T$ define

$$
U_j=T_j/X_j,\qquad \theta_j=T_j\left(\prod_{i<j} T_i\right)^{-2},
\qquad \Theta=A^3\left(\prod_{j\ge1}U_j\right)^{-2}.
$$

The Lean index $n$ corresponds to $j=n+1$. The theorem [`product_limit`](FloorProduct/ProductLimit.lean) proves absolute convergence of the logarithms, positivity of the product and $\theta_j\to\Theta>0$ under $\log(1+|T_j-X_j|)=o(3^j)$. For $P_j=\lfloor X_j\rfloor$, [`floor_limit`](FloorProduct/Error.lean) gives $|\theta_j-\Theta|\le C/P_j$ for all sufficiently large $j$. These results require no arithmetic hypothesis on $A$.

## Arithmetic hypothesis and conclusions

The intended arithmetic setting is a nonintegral rational $A>1$. Fix $h\ge 2$ distinct integer exponents $e_i$ with minimum gap $k$. For $x\in\mathbb Z^h$ set

$$
H=\max_i |x_i|,\qquad B=\prod_i\max(1,|x_i|),\qquad
W_x(t)=\frac{B}{H}\left|\sum_i x_i t^{e_i}\right|\quad (H\ge1).
$$

[`FiniteEstimate T e k`](FloorProduct/Forms.lean) states that for every $\epsilon,\eta>0$, at all sufficiently large stages, **every** vector with $1\le H\le T_j^{k-\epsilon}$ satisfies $W_x(\theta_j)\ge T_j^{-\eta}$. The stage threshold is independent of $x$. The theorem [`boundary`](FloorProduct/Basic.lean) exhibits an exact two-term relation at the endpoint scale.

Given this hypothesis, [`floor_transfer` and `perturbation_transfer`](FloorProduct/LimitTransfer.lean) prove $W_x(\Theta)\ge H^{-\epsilon}$ for every $\epsilon>0$ and all sufficiently large heights. Each uses the finite-stage bound for its own sequence.

| Module | Further results in the namespace `FloorProduct` |
|---|---|
| [Consequences](FloorProduct/Consequences.lean) | `LimitEstimate.sparse` and `LimitEstimate.nonzero` give a height bound and exclude exact relations. `floor_transcendental` assumes the finite-stage bounds for all consecutive supports. |
| [Optimality](FloorProduct/Optimality.lean) | `LimitEstimate.optimal` proves the sharp exponent $h-1$ by pigeonholing. `floor_exponent` gives $w_d=d$ for consecutive exponents, conditional on the corresponding finite estimate. The formulation uses coefficient vectors of unbounded height. |
| [Separation](FloorProduct/Separation.lean) | `floor_separation` and `limit_separation` give multiplicative lower bounds for distance to the nearest integer after adjoining exponent zero. Box discrepancy estimates are outside the formalization. |
| [Region](FloorProduct/Region.lean) | `BoxEstimate.finite` derives the common height cap from the coefficient-wise hypothesis. `Region.shift` treats all subsets at one scale. |
| [RankBound](FloorProduct/RankBound.lean) | `differential_loss` and `rank_bound` prove the numerical and rank inequalities given the required minor estimates and dimension step. |

## Reproduce the checks

Use elan, Lean 4.36.0 and the committed Lake manifest. The pinned [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) matches the toolchain.

```sh
lake resolve-deps
lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Summable Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.Calculus.Deriv.ZPow Mathlib.RingTheory.Algebraic.Defs Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.GCongr Mathlib.Tactic.Ring
lake build
lake env lean -DwarningAsError=true checks/Examples.lean
lake env lean -DwarningAsError=true checks/Verify.lean
```

[Examples](checks/Examples.lean) checks the first three stages at $A=3/2$, an endpoint relation, negative powers and a zero coefficient. [Verify](checks/Verify.lean) prints definitions, theorem types and axiom dependencies. The 32 inspected proofs use only `propext`, `Classical.choice` and `Quot.sound`. Explicit hypotheses are visible in the theorem types.
