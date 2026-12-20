/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Definitions of the statement (verbatim copy of those in `FriezeZeta3Challenge.lean`)

* `KEdge n`: the edges of the complete graph `K_n` on `Fin n` (unordered pairs of distinct
  vertices).
* `treeWeight w T`: the total weight of the edges of a graph `T` on `Fin n` under `w`.
* `mstWeight n w`: the weight of a minimum spanning tree of `K_n` with edge weights `w`, i.e. the
  minimum of `treeWeight w T` over all trees `T` on the vertex set `Fin n`.
-/

@[expose] public section

namespace FriezeZeta3

open SimpleGraph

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

end FriezeZeta3
