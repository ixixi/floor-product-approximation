# Multiplicative approximation for products of integer parts

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · Yuri Odagiri

**Lean 4 formalization.** Every theorem, lemma and proposition in the paper has a Lean 4 proof under its stated hypotheses. The proofs require no unproved external theorem. The [axiom checks](#reproduce-the-checks) show that the transitive axiom dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`.

Take a nonintegral rational $A>1$, for instance $3/2$. For $j\ge1$ put

$$
P_j=\lfloor A^{3^j}\rfloor,\qquad
\theta_j=\frac{P_j}{(P_1\cdots P_{j-1})^2}.
$$

Every $\theta_j$ is rational. How large can the integer coefficients of a linear combination of its powers be before exact cancellation becomes possible?

For the powers $1,\theta_j,\theta_j^8$, the relation $(P_1\cdots P_{j-1})^2\theta_j-P_j=0$ already fits inside the common coefficient bound $P_j$. Yet for all sufficiently large $j$, **no nonzero integer relation** exists under the unequal bounds

$$
|x_0|\le P_j^{0.9},\qquad |x_1|\le P_j^{6.9},\qquad |x_8|\le P_j^{6.9}.
$$

Theorem 1.1 determines the relative interior of the region of nonnegative exponents for which exact relations eventually disappear. In this interior it gives a quantitative lower bound weighted by the product of the nonzero coefficient sizes divided by the largest of them.

At the limit $\Theta=\lim_j\theta_j$, Theorem 1.2 gives **$w_d(\Theta)=d$ for every integer $d\ge1$**. Here $w_d$ is the supremum of the exponents $w$ for which infinitely many integer polynomials $f$ of degree at most $d$ satisfy $0<|f(\Theta)|<H(f)^{-w}$, with $H(f)$ the largest absolute coefficient. Theorem 1.3 bounds the absolute counting error for rotations by distinct nonzero integral powers of $\Theta$ by $O_\eta(N^\eta)$ for every $\eta>0$, uniformly over starting indices and half-open axis-parallel boxes.

## Perturbing the floors

For a nonintegral rational $A>1$, the estimates inside the region and at the limit survive replacing every $P_j$ by a positive integer $T_j$ satisfying $\log(1+|T_j-A^{3^j}|)=o(3^j)$. The following normalization also makes sense for real bases.

Let $A>1$ be real and set $X_j=A^{3^j}$ for $j\ge 1$. For a positive integer sequence $T$ define

$$
U_j=T_j/X_j,\qquad \theta_j=T_j\Bigl(\prod_{i \lt j} T_i\Bigr)^{-2},
\qquad \Theta=A^3\Bigl(\prod_{j\ge1}U_j\Bigr)^{-2}.
$$

The Lean index $n$ corresponds to $j=n+1$. The theorem [`product_limit`](FloorProduct/ProductLimit.lean) proves absolute convergence of the logarithms, positivity of the product and $\theta_j\to\Theta>0$ under $\log(1+|T_j-X_j|)=o(3^j)$.

For $P_j=\lfloor X_j\rfloor$, Lean [verifies the small-error condition](FloorProduct/Applications.lean) and [`floor_limit`](FloorProduct/Error.lean) gives $|\theta_j-\Theta|\le C/P_j$ for all sufficiently large $j$. The [two-sided estimates](adelic/AnalyticBounds.lean) compare the squared denominator product with $T_j$ and bound the change in the weighted form when passing to the limit. These results require no arithmetic hypothesis on $A$.

## Arithmetic hypothesis and conclusions

For the direct bound take a nonintegral rational $A>1$ and a sequence $T$ satisfying the small-error condition above. Fix $h\ge 2$ distinct integer exponents $e_i$ with minimum gap $k$. For $x\in\mathbb Z^h$ set

$$
H=\max_i |x_i|,\qquad B=\prod_i\max(1,|x_i|),\qquad
W_x(t)=\frac{B}{H}\left|\sum_i x_i t^{e_i}\right|\quad (H\ge1).
$$

[`FiniteEstimate T e k`](FloorProduct/Forms.lean) states that for every $\epsilon,\eta>0$, at all sufficiently large stages, **every** vector with $1\le H\le T_j^{k-\epsilon}$ satisfies $W_x(\theta_j)\ge T_j^{-\eta}$. The stage threshold is independent of $x$. The theorem [`boundary`](FloorProduct/Basic.lean) exhibits an exact two-term relation at the endpoint scale.

More generally, fix nonnegative $\mu_i$ and take $|x_i|\le T_j^{\mu_i}$. For every $\eta>0$, the [combined Lean proof](adelic/Paper.lean) gives the same bound $W_x(\theta_j)\ge T_j^{-\eta}$ for all nonzero vectors in this box at every sufficiently late stage if

$$
\sum_{i\in J}\mu_i-\max_{i\in J}\mu_i < \max_{i\in J}e_i-\min_{i\in J}e_i \qquad (|J|\ge2).
$$

The [converse](FloorProduct/Converse.lean) holds for all real $A>1$ and positive integer sequences satisfying the small-error assumption. At all sufficiently large stages, `box_converse` produces a nonzero exact relation supported on the offending subset. Strict reversal gives the original box and equality allows one fixed enlargement. `relation_of_not_region` selects a subset directly from failure of `Region`.

For floors the two-term relation fits the common side $P_j^k$ at **every stage**. This follows from $N_j^2\le P_j$ by induction. [SharpRegion](FloorProduct/SharpRegion.lean) proves this obstruction, the reduction to consecutive blocks and the closure description. It also proves that eventual absence of exact relations throughout a relative neighbourhood forces the strict inequalities. The theorem `rational_region` identifies both relative interiors with the strict region.

## From a fixed block to the limit

[Theorem 1.1](adelic/RankReal.lean) takes a reduced base $a/b$ with $a>b>1$, a positive integer sequence satisfying the small-error condition, and distinct integral exponents with prescribed minimum gap. The proof of `finite_estimates` supplies all rank and minor estimates. The following results can also be used separately.

| Result | Lean proof |
| --- | --- |
| Nonvanishing on a fixed block | [`block_nonvanishing`](adelic/FloorArithmetic.lean) |
| Proposition 3.2 on any selected subsequence, with a separate $o(M)$ error in each row | [`Rank.selected_block_bound`](adelic/Subsequence.lean#L152) |
| Selecting a further subsequence from any given one and proving the same bound | [`Rank.subsequence_block_bound`](adelic/Subsequence.lean#L173) |
| Successive projected gcds and the dimension estimate for a finite family | [`Rank.pivot_ideals`](adelic/PivotIdeals.lean), [`Rank.ideal_bound`](adelic/RankIdealBound.lean) |
| Real projection using the cleared Laurent row | [`Rank.real_projection`](adelic/RankReal.lean) |
| Proposition 4.1 for general Laurent monomials, including one variable | [`Geometry.profile_bound`](adelic/ProfileBound.lean) |
| Strict region, common endpoint obstruction and exact relative interiors | [`rational_boxes`, `floor_finite_sharp`, `rational_region`](adelic/Paper.lean) |
| Theorem 1.2, including transcendence and optimal polynomial exponents | [`rational_limit`](adelic/Paper.lean) |
| Spacing and smoothing in Lemmas 6.1 and 6.2 | [`spacing_log`](FloorProduct/Discrepancy.lean#L43), [`smoothing`](FloorProduct/BoxCounts.lean#L160) |
| Theorem 1.3, uniform over all starting indices and rectangles | [`rational_discrepancy`](adelic/Paper.lean) |

In Proposition 3.2, $y$ is the block of normalized factors, $z$ the integer vector and $K$ the field of rational functions in the block variables. On a selected subsequence each rational polynomial in $(y,z)$ is eventually zero or eventually nonzero. [`Selected.space_eq`](adelic/Subsequence.lean#L115) identifies the annihilator of the $K$-span of the eventual relations on that same subsequence with the space in the [ultrafilter proof](adelic/Asymptotic.lean).

## Varying exponents

The [varying-exponent theorem](adelic/VaryingResult.lean) allows the order of the powers to change at every stage. Let $u_{ij}$ be bounded integers with $|u_{ij}-u_{\ell j}|\ge2$ for $i\ne\ell$ at all sufficiently large stages. For $\xi_{i,n}=\prod_{j\le n} U_j^{u_{ij}}$, the sufficient box conditions depend only on the final column $u_{\cdot n}$. In Theorem 5.1, `Varying.last_box` gives the lower bound $X_n^{-\eta}$ for the weighted form at every sufficiently late stage satisfying those inequalities. Taking $k_n$ to be the minimum gap in that column, `Varying.last_gap` covers $H\le X_n^{k_n-\epsilon}$. The limit bound $H^{-\epsilon}$ is part of `Varying.all_estimates`.

## Reproduce the checks

Use elan, Lean 4.36.0 and the committed Lake manifest. The pinned [mathlib revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) matches the toolchain.

```sh
lake resolve-deps
lake exe cache get Mathlib.Algebra.Polynomial.OfFn Mathlib.Analysis.Calculus.Deriv.ZPow Mathlib.Analysis.SpecialFunctions.Log.Summable Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.RingTheory.Algebraic.Defs Mathlib.Tactic.FieldSimp Mathlib.Tactic.GCongr Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.Ring
lake build
lake env lean -DwarningAsError=true checks/Examples.lean
lake env lean -DwarningAsError=true checks/Verify.lean
lake env lean -DwarningAsError=true checks/Applications.lean
```

[Examples](checks/Examples.lean) checks the first three stages at $A=3/2$, an endpoint relation, negative powers and a zero coefficient. [Verify](checks/Verify.lean) prints definitions, theorem types and axiom dependencies for 132 proofs. [Application checks](checks/Applications.lean) include boundary cases and a separate audit of 57 proofs.

The [adelic package](adelic/lakefile.toml) uses Lean 4.35.0-rc3 to match the pinned [Subspace-Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc) and [rational-power-floor-rigidity at 5094f5c](https://github.com/ixixi/rational-power-floor-rigidity/tree/5094f5cf82f4e9bf5b71f3067a2413ec69470205) libraries. Run the following commands from the repository root using elan. This package compiles shared modules from the parent directory with its own dependencies.

```sh
cd adelic
lake resolve-deps
lake exe cache get
lake build
for file in Verify*.lean RankVerify.lean; do
  lake env lean -DautoImplicit=false -DwarningAsError=true "$file" || exit 1
done
```

The adelic checks cover 333 distinct declarations. [VerifyAsymptotic](adelic/VerifyAsymptotic.lean) checks the selection, the passage from ultrafilter relations to eventual relations and the two-sided analytic estimates. [VerifyPaper](adelic/VerifyPaper.lean) and [VerifyVarying](adelic/VerifyVarying.lean) print the final types and axiom lists for Theorems 1.1–1.3 and 5.1.

## Independent statements

The [Comparator configuration](adelic/comparator.json) pairs the [statements](adelic/ProductReview/Challenge.lean) with their [proofs](adelic/ProductReview/Solution.lean). The statement file imports only mathlib. Its three intentional proof placeholders are isolated from the solution.

| Declaration in `ProductCertificate` | Scope |
| --- | --- |
| `boxes` | Finite lower bound in Theorem 1.1 and both relative interiors |
| `limit` | Multiplicative bound, ordinary exponents, transcendence and all polynomial exponents in Theorem 1.2 |
| `discrepancy` | Both counting estimates of Theorem 1.3, uniformly in the starting integer and the rectangle |

For the converse at arbitrary real bases, including the fixed enlargement at equality, see [box_converse](FloorProduct/Converse.lean). For the products with varying exponents in Theorem 5.1 see [VaryingResult](adelic/VaryingResult.lean).

After building the adelic package, run the optional comparison from `adelic/` on Linux with bubblewrap.

```sh
lake build ProductReview.Challenge ProductReview.Solution
lake comparator
```

## Publication and license

The [paper](https://doi.org/10.5281/zenodo.25584556) and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original code in this repository is licensed under [Apache-2.0](LICENSE). Dependencies retain their own licenses.
