/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Frieze (1985): the expected weight of a random minimum spanning tree tends to `ζ(3)/D`

A. M. Frieze, *On the value of a random minimum spanning tree problem*, Discrete Applied
Mathematics 10 (1985) 47–56, doi:10.1016/0166-218X(85)90058-7.

Give the `N = n(n-1)/2` edges of the complete graph `K_n` (vertex set `Fin n`) i.i.d. weights
with law `ν`, a probability measure on `[0, ∞)` (`ν (Iio 0) = 0`) with finite mean, whose
distribution function `F(x) = ν (-∞, x]` satisfies `F(x)/x → D > 0` as `x ↓ 0` (that is, `F` has
right derivative `D` at `0` and `F(0) = 0`). Let `L_n` be the weight of a minimum spanning tree.

* `frieze_mst`: for every `n`, `L_n` is integrable, and `E[L_n] → ζ(3)/D`, where
  `ζ(3) = ∑_{k ≥ 1} 1/k³` (Frieze's Theorem, part (1a)).
* `frieze_mst_prob`: under the same hypotheses, `L_n → ζ(3)/D` in probability (Frieze's
  Theorem, part (1b); the paper's extra finite-variance hypothesis is not needed).
* `frieze_uniform`, `frieze_uniform_prob`: the uniform `[0, 1]` case, `E[L_n] → ζ(3)` and
  `L_n → ζ(3)` in probability.
* `zeta_three_eq`: the series `∑_{k ≥ 1} 1/k³` used above is Mathlib's `riemannZeta 3`.
* `mstWeight_one`, `mstWeight_two`: sanity checks of the definition (`K_1` has minimum spanning
  tree weight `0`; `K_2` has a single edge, whose weight is the minimum).

The weights are a function `w : KEdge n → ℝ`, where `KEdge n` is the type of edges of `K_n`
(unordered pairs `s(u, v)` of distinct vertices of `Fin n`); the random weights are distributed
according to the product measure `Measure.pi fun _ : KEdge n => ν`. A spanning tree of `K_n` is a
graph `T : SimpleGraph (Fin n)` with `T.IsTree` (connected and acyclic); its weight
`treeWeight w T` is the sum of `w e` over the edges `e` of `T`; `mstWeight n w` is the minimum of
`treeWeight w T` over all trees `T` on `Fin n`.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Filter Topology SimpleGraph

/-- The edges of the complete graph `K_n` on the vertex set `Fin n`: unordered pairs `s(u, v)` of
distinct vertices. -/
abbrev KEdge (n : ℕ) : Type := {e : Sym2 (Fin n) // ¬ e.IsDiag}

open Classical in
/-- The total weight `∑_{e ∈ E(T)} w e` of the edges of a graph `T` on `Fin n`. -/
noncomputable def treeWeight {n : ℕ} (w : KEdge n → ℝ) (T : SimpleGraph (Fin n)) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : KEdge n => (e : Sym2 (Fin n)) ∈ T.edgeSet), w e

/-- The weight of a minimum spanning tree of `K_n` with edge weights `w`: the minimum of
`treeWeight w T` over all trees `T` (Mathlib's `SimpleGraph.IsTree`: connected and acyclic) on the
vertex set `Fin n`. (For `n = 0` there is no tree and the infimum over the empty family is `0`.) -/
noncomputable def mstWeight (n : ℕ) (w : KEdge n → ℝ) : ℝ :=
  ⨅ T : {T : SimpleGraph (Fin n) // T.IsTree}, treeWeight w T.1

/-- **Frieze (1985), Theorem (1a).** Edge weights i.i.d. with law `ν` on `[0, ∞)`, finite mean,
and `ν (-∞, x] / x → D > 0` as `x ↓ 0`: the minimum spanning tree weight is integrable and its
expectation tends to `ζ(3)/D = (∑_{k ≥ 1} 1/k³)/D`. -/
theorem frieze_mst (ν : Measure ℝ) [IsProbabilityMeasure ν] (hnonneg : ν (Set.Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) ν) (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) :
    (∀ n, Integrable (mstWeight n) (Measure.pi fun _ : KEdge n => ν)) ∧
      Tendsto (fun n => ∫ w, mstWeight n w ∂(Measure.pi fun _ : KEdge n => ν)) atTop
        (𝓝 ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D)) := by
  sorry

/-- **Frieze (1985), Theorem (1b).** Under the same hypotheses, the minimum spanning tree weight
converges in probability to `ζ(3)/D`: for every `ε > 0`, `P(|L_n - ζ(3)/D| > ε) → 0`. (The paper
assumes in addition a finite variance; it is not needed here.) -/
theorem frieze_mst_prob (ν : Measure ℝ) [IsProbabilityMeasure ν] (hnonneg : ν (Set.Iio 0) = 0)
    (hmean : Integrable (fun x : ℝ => x) ν) (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : KEdge n => ν)
      {w | ε < |mstWeight n w - (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D|}) atTop (𝓝 0) := by
  sorry

/-- **Frieze (1985), uniform case.** With i.i.d. uniform `[0, 1]` edge weights, the expected
weight of the minimum spanning tree of `K_n` tends to `ζ(3) = ∑_{k ≥ 1} 1/k³`. -/
theorem frieze_uniform :
    (∀ n, Integrable (mstWeight n)
        (Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      Tendsto (fun n => ∫ w, mstWeight n w
        ∂(Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))) atTop
        (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3)) := by
  sorry

/-- **Frieze (1985), uniform case, convergence in probability.** With i.i.d. uniform `[0, 1]`
edge weights, `P(|L_n - ζ(3)| > ε) → 0` for every `ε > 0`. -/
theorem frieze_uniform_prob (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))
      {w | ε < |mstWeight n w - ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3|}) atTop (𝓝 0) := by
  sorry

/-- The limit constant: `∑_{k ≥ 1} 1/k³ = ζ(3)` (Mathlib's `riemannZeta`). -/
theorem zeta_three_eq : riemannZeta 3 = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
  sorry

/-- Sanity check: the minimum spanning tree of `K_1` has weight `0`. -/
theorem mstWeight_one (w : KEdge 1 → ℝ) : mstWeight 1 w = 0 := by
  sorry

/-- Sanity check: `K_2` has a single edge `e`, and its minimum spanning tree has weight `w e`. -/
theorem mstWeight_two (w : KEdge 2 → ℝ) (e : KEdge 2) : mstWeight 2 w = w e := by
  sorry

end FriezeZeta3
