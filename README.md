# Frieze (1985): the weight of a random minimum spanning tree tends to ζ(3)/D, in Lean 4

A. M. Frieze, *On the value of a random minimum spanning tree problem*, Discrete Applied
Mathematics 10 (1985) 47–56, doi:[10.1016/0166-218X(85)90058-7](https://doi.org/10.1016/0166-218X(85)90058-7).

Give the edges of the complete graph `K_n` i.i.d. nonnegative random weights with distribution
function `F`, finite mean, and `F(x)/x → D > 0` as `x ↓ 0`. Then the weight `L_n` of the minimum
spanning tree satisfies `E L_n → ζ(3)/D` (Frieze's Theorem, (1a)) and `L_n → ζ(3)/D` in
probability ((1b)); for uniform `[0, 1]` weights the limit is `ζ(3) = 1.202…`.

Built on the registered entry
[jtraverso/matrix-tree](https://github.com/jtraverso/matrix-tree) (PALOMAR-2026-10-16-000019,
Cayley's formula), required as a lake dependency at the registered commit
`aeab0f267c523dd3cac9a287b589f65a99d20d01`; no code is copied. From it we use only
`MatrixTree.cayley` (`n ^ (n - 2)` trees on `Fin n`, `n ≥ 1`).

## Statements (`FriezeZeta3Challenge.lean`, Mathlib only)

Definitions (made here): `KEdge n := {e : Sym2 (Fin n) // ¬ e.IsDiag}`, the edges of `K_n`;
`treeWeight w T`, the sum of `w e` over the edges of a graph `T : SimpleGraph (Fin n)`;
`mstWeight n w := ⨅ T : {T : SimpleGraph (Fin n) // T.IsTree}, treeWeight w T`, the minimum
weight of a spanning tree (Mathlib's `IsTree`: connected and acyclic; for `n = 0` there is no tree
and the infimum is `0`). The random weights have the product law
`Measure.pi fun _ : KEdge n => ν`, i.e. one independent weight with law `ν` per edge of `K_n`.
Write `ζ₃ = ∑' k : ℕ, 1/(k+1)³`.

Hypotheses (H): `ν` is a probability measure on `ℝ` with `ν (Iio 0) = 0` (nonnegative weights),
`Integrable (fun x => x) ν` (finite mean), and `ν.real (Iic x) / x → D` as `x → 0⁺`, `D > 0`.

1. `FriezeZeta3.frieze_mst` (Theorem (1a)): under (H), for every `n` the map `mstWeight n` is
   integrable, and `∫ mstWeight n ∂(Measure.pi fun _ => ν) → ζ₃ / D`.
2. `FriezeZeta3.frieze_mst_prob` (Theorem (1b)): under (H), for every `ε > 0`,
   `(Measure.pi fun _ => ν) {w | ε < |mstWeight n w - ζ₃ / D|} → 0`.
3. `FriezeZeta3.frieze_uniform`, `FriezeZeta3.frieze_uniform_prob`: the same two statements for
   `ν` the uniform distribution on `[0, 1]` (`volume.restrict (Icc 0 1)`), with limit `ζ₃`.
4. `FriezeZeta3.zeta_three_eq`: `riemannZeta 3 = ζ₃` (Mathlib's ζ).
5. `FriezeZeta3.mstWeight_one`, `FriezeZeta3.mstWeight_two`: sanity checks of the definition:
   `mstWeight 1 w = 0`, and `mstWeight 2 w = w e` for the unique edge `e` of `K_2`.

### Hypotheses compared with the paper

* (1a) is proved under the paper's hypotheses. **(1b) is proved under the same hypotheses (H):
  the paper assumes in addition that the weights have finite variance; this proof does not need
  it**, so statement 2 is (formally) stronger than the paper's (1b).
* The paper says "`F` is differentiable at zero and `D = F'(0) > 0`". For a nonnegative weight
  `F(x) = 0` for `x < 0`, so a two-sided derivative at `0` would be `0`; the hypothesis can only
  mean the right derivative, with `F(0) = 0` (the paper uses it exactly in the form
  `(D - ε) x ≤ F(x) ≤ (D + ε) x` for `0 ≤ x ≤ h`, and writes `F(x) = Pr(X < x)`, which vanishes
  at `0`). The formal hypothesis `ν(-∞, x]/x → D` as `x ↓ 0` states exactly this (it forces
  `ν({0}) = 0`).

## Proof

The proof does not follow Frieze's, which compares the Kruskal ordering with the Erdős–Rényi
evolution `G_M` through concentration estimates (Lemmas 1–6, proved there only in outline) and a
variance computation for (1b). Here:

* **Integral formula** (`FriezeZeta3/Graph.lean`, `Identity.lean`). For nonnegative weights and
  `n ≥ 1`, `MST(w) = ∫_{t>0} (κ(G_w(t)) − 1) dt`, where `G_w(t)` has the edges of weight `≤ t` and
  `κ` counts connected components. A forest with edge set `A` has `|A| + κ(A) = n`; by an exchange
  argument, in a minimum spanning tree `T₀` the edges of weight `≤ t` form a spanning forest of
  `G_w(t)` for every `t`, so `#{e ∈ T₀ : w e > t} = κ(G_w(t)) − 1`.
* **Expectation** (`Comp.lean`, `Prob.lean`). By Tonelli, `E[MST] = ∫_{t>0} (Φ_n(t) − 1) dt`
  with `Φ_n(t) = E κ(G_w(t))`; `G_w(t)` contains each edge independently with probability
  `p = F(t)`. Counting components by vertex sets `S`, and the spanning trees of `S` by Cayley's
  formula, gives for every `K`
  `∑_{k≤K} C(n,k) k^{k−2} p^{k−1} (1−p)^{C(k,2)+k(n−k)−(k−1)} ≤ Φ_n ≤ (same) + ∑_{k≤K} C(n,k) C(C(k,2),k) p^k + n/(K+1)`,
  and two bounds on `Φ_n − 1` by the components of size `≤ n/2`.
* **(1a)** (`Asymp.lean`, `Bounds.lean`, `Main.lean`). If `n p_n → c`, then
  `(Φ_n − 1)/n → H(c) = ∑_{k≥1} k^{k−2} c^{k−1} e^{−kc}/k!`. On `t ∈ (0, h]` (where
  `F(t) ≥ D t/2`) substitute `t = x/n`; the integrand is dominated by `e^{12 − Dx/4}` and tends to
  `H(Dx)`, and `∫_0^∞ H(Dx) dx = ∑_k 1/(D k³)` (Gamma integrals). On `t > h` the integrand is at
  most `(1 − F(t)) ε_n` with `ε_n → 0`, and `∫ (1 − F) = E[X] < ∞`.
* **(1b)** (`Second.lean`, `Conc.lean`, `InProb.lean`). Lower tail: `κ(G_w(t))` decreases in `t`,
  so `L_n ≥ ∑_{i<M} s (κ(G_w((i+1)s)) − 1)` (a Riemann lower sum); `κ` is at least the number
  `treeN K` of tree components with at most `K` vertices, whose variance is at most
  `E treeN + K² p n²` (two disjoint vertex sets are both tree components with probability
  `P(S) P(S') (1−p)^{−m}`, `m ≤ |S||S'|`); Chebyshev at finitely many thresholds `t = x/n`, and
  `H` decreasing with `∫ H(Dx) dx = ζ(3)/D`, give `P(L_n < ζ(3)/D − δ) → 0`. Upper tail: from
  `L_n ≥ 0` and `E L_n → ζ(3)/D`, `(ε + δ) P(L_n > ζ(3)/D + ε) ≤ E L_n − (ζ(3)/D − δ)
  (1 − P(L_n < ζ(3)/D − δ))`, whose limit is `δ`, for every `δ > 0`.

## Smallest cases

`n = 0`: no tree, `mstWeight 0 w = 0`. `n = 1`: `mstWeight 1 w = 0` (`mstWeight_one`). `n = 2`:
the single edge (`mstWeight_two`). For `n = 2` and uniform weights `E[L_2] = 1/2`; the integral
formula gives `∫_0^1 (1 − t) dt = 1/2`.

## Reuse of registered entries

Only Cayley's formula is imported (from `matrix-tree`, see above). The entry
PALOMAR-2026-10-28-000021 (`jtraverso/random-graph-thresholds`) was considered: its `G(n, p)` is a
finite product of coins and its results are connectivity and Hamiltonicity thresholds, which this
proof does not use (here `G_w(t)` is obtained by thresholding the continuous weights, and the
bounds needed are on the first two moments of component counts). Mathlib supplies `IsTree`,
spanning forests (`exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic`), the product measure
`Measure.pi`, Tonelli, dominated convergence, the Gamma integral and `riemannZeta`.

## Build and checks

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`, dependency `matrix-tree` at
`aeab0f267c523dd3cac9a287b589f65a99d20d01` (same toolchain and Mathlib). Axioms of the seven
compared theorems: `propext`, `Classical.choice`, `Quot.sound`. `checks/*.lean.txt` contain the
`#print axioms` and `pp.all` comparison scripts.

## License

Apache 2.0. Author: Juan Pablo Traverso Gianini.
