/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Corollaries

/-!
# Proofs of the statements in `FriezeZeta3Challenge.lean`

The definitions `KEdge`, `treeWeight` and `mstWeight` are those of `FriezeZeta3/Spec.lean`
(a verbatim copy of the Challenge definitions). The proofs are in the library:

* `FriezeZeta3/Graph.lean`, `Identity.lean`: forests, the exchange argument and the integral
  formula `MST(w) = ∫_{t>0} (κ(G_w(t)) - 1) dt`;
* `FriezeZeta3/Comp.lean`: components counted by vertex sets, Cayley's formula for the spanning
  trees of a vertex set (from the registered entry `jtraverso/matrix-tree`);
* `FriezeZeta3/Prob.lean`: probabilities of cylinder events under the product measure, bounds on
  the expected number of components, Tonelli;
* `FriezeZeta3/Asymp.lean`, `Bounds.lean`, `Main.lean`: the limit `n p → c`, the dominating
  function, the tail, and dominated convergence (Theorem (1a));
* `FriezeZeta3/Second.lean`, `Conc.lean`, `InProb.lean`: variance of the number of small tree
  components, a Riemann lower sum and Chebyshev's inequality (Theorem (1b));
* `FriezeZeta3/Corollaries.lean`: the uniform case, `ζ(3)`, sanity checks.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Filter Topology SimpleGraph

/-- **Frieze (1985), Theorem (1a).** Edge weights i.i.d. with law `ν` on `[0, ∞)`, finite mean,
and `ν (-∞, x] / x → D > 0` as `x ↓ 0`: the minimum spanning tree weight is integrable and its
expectation tends to `ζ(3)/D = (∑_{k ≥ 1} 1/k³)/D`. -/
theorem frieze_mst (ν : Measure ℝ) [IsProbabilityMeasure ν] (hnonneg : ν (Set.Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) ν) (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) :
    (∀ n, Integrable (mstWeight n) (Measure.pi fun _ : KEdge n => ν)) ∧
      Tendsto (fun n => ∫ w, mstWeight n w ∂(Measure.pi fun _ : KEdge n => ν)) atTop
        (𝓝 ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D)) :=
  frieze_mst_main hnonneg hmean D hD hF

/-- **Frieze (1985), Theorem (1b).** Under the same hypotheses, the minimum spanning tree weight
converges in probability to `ζ(3)/D`: for every `ε > 0`, `P(|L_n - ζ(3)/D| > ε) → 0`. (The paper
assumes in addition a finite variance; it is not needed here.) -/
theorem frieze_mst_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (hnonneg : ν (Set.Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) ν) (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : KEdge n => ν)
      {w | ε < |mstWeight n w - (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D|}) atTop (𝓝 0) :=
  frieze_mst_prob_main hnonneg hmean D hD hF ε hε

/-- **Frieze (1985), uniform case.** With i.i.d. uniform `[0, 1]` edge weights, the expected
weight of the minimum spanning tree of `K_n` tends to `ζ(3) = ∑_{k ≥ 1} 1/k³`. -/
theorem frieze_uniform :
    (∀ n, Integrable (mstWeight n)
        (Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      Tendsto (fun n => ∫ w, mstWeight n w
        ∂(Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))) atTop
        (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3)) :=
  frieze_uniform_main

/-- **Frieze (1985), uniform case, convergence in probability.** With i.i.d. uniform `[0, 1]`
edge weights, `P(|L_n - ζ(3)| > ε) → 0` for every `ε > 0`. -/
theorem frieze_uniform_prob (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))
      {w | ε < |mstWeight n w - ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3|}) atTop (𝓝 0) :=
  frieze_uniform_prob_main ε hε

/-- The limit constant: `∑_{k ≥ 1} 1/k³ = ζ(3)` (Mathlib's `riemannZeta`). -/
theorem zeta_three_eq : riemannZeta 3 = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 : ℝ) : ℂ) :=
  riemannZeta_three_eq

/-- Sanity check: the minimum spanning tree of `K_1` has weight `0`. -/
theorem mstWeight_one (w : KEdge 1 → ℝ) : mstWeight 1 w = 0 :=
  mstWeight_one_eq w

/-- Sanity check: `K_2` has a single edge `e`, and its minimum spanning tree has weight `w e`. -/
theorem mstWeight_two (w : KEdge 2 → ℝ) (e : KEdge 2) : mstWeight 2 w = w e :=
  mstWeight_two_eq w e

end FriezeZeta3
