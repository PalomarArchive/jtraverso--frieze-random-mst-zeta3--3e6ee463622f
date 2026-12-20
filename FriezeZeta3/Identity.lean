/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Graph

/-!
# The integral formula for the weight of a minimum spanning tree

For nonnegative weights `w` on the edges of `K_n` (`n ≥ 1`),
`MST(w) = ∫_{t > 0} (κ(G_w(t)) - 1) dt`, where `G_w(t)` is the graph of the edges of weight
`≤ t` and `κ` counts connected components (`ofReal_mstWeight`).
-/

@[expose] public section

namespace FriezeZeta3

open SimpleGraph Finset MeasureTheory

open scoped ENNReal

variable {n : ℕ}

theorem exists_isTree (hn : 1 ≤ n) : ∃ T : SimpleGraph (Fin n), T.IsTree := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, -, hT⟩ := (connected_top : (completeGraph (Fin n)).Connected).exists_isTree_le
  exact ⟨T, hT⟩

/-- A minimum spanning tree exists for `n ≥ 1`. -/
theorem exists_min_tree (hn : 1 ≤ n) (w : KEdge n → ℝ) :
    ∃ T₀ : SimpleGraph (Fin n), T₀.IsTree ∧ mstWeight n w = treeWeight w T₀ ∧
      ∀ T : SimpleGraph (Fin n), T.IsTree → treeWeight w T₀ ≤ treeWeight w T := by
  obtain ⟨T₁, hT₁⟩ := exists_isTree hn
  have : Nonempty {T : SimpleGraph (Fin n) // T.IsTree} := ⟨⟨T₁, hT₁⟩⟩
  obtain ⟨⟨T₀, hT₀⟩, h⟩ :=
    exists_eq_ciInf_of_finite (f := fun T : {T : SimpleGraph (Fin n) // T.IsTree} =>
      treeWeight w T.1)
  refine ⟨T₀, hT₀, h.symm, fun T hT => ?_⟩
  rw [h]
  exact ciInf_le (Set.finite_range _).bddBelow (⟨T, hT⟩ : {T : SimpleGraph (Fin n) // T.IsTree})

theorem mstWeight_le (w : KEdge n → ℝ) {T : SimpleGraph (Fin n)} (hT : T.IsTree) :
    mstWeight n w ≤ treeWeight w T :=
  ciInf_le (Set.finite_range _).bddBelow (⟨T, hT⟩ : {T : SimpleGraph (Fin n) // T.IsTree})

theorem mstWeight_nonneg (w : KEdge n → ℝ) (hw : ∀ e, 0 ≤ w e) : 0 ≤ mstWeight n w := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty {T : SimpleGraph (Fin 0) // T.IsTree} :=
      ⟨fun T => by have := T.2.connected.nonempty; exact (not_nonempty_iff.2 inferInstance) this⟩
    simp [mstWeight]
  · obtain ⟨T₀, -, hm, -⟩ := exists_min_tree hn w
    rw [hm, treeWeight_eq]
    exact sum_nonneg fun e _ => hw e

theorem lintegral_Ioi_indicator_Iio {a : ℝ} (_ha : 0 ≤ a) :
    ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Iio a).indicator 1 t = ENNReal.ofReal a := by
  rw [lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio]
  have : Set.Iio a ∩ Set.Ioi (0 : ℝ) = Set.Ioo 0 a := by
    ext x
    simp [and_comm]
  rw [this, Real.volume_Ioo, sub_zero]

/-- **The integral formula.** For `n ≥ 1` and nonnegative weights,
`MST(w) = ∫_{t > 0} (κ(G_w(t)) - 1) dt`. -/
theorem ofReal_mstWeight (hn : 1 ≤ n) (w : KEdge n → ℝ) (hw : ∀ e, 0 ≤ w e) :
    ENNReal.ofReal (mstWeight n w) =
      ∫⁻ t in Set.Ioi (0 : ℝ), (((kappa (below w t) - 1 : ℕ)) : ℝ≥0∞) := by
  classical
  obtain ⟨T₀, hT₀, hm, hmin⟩ := exists_min_tree hn w
  rw [hm, treeWeight_eq, ENNReal.ofReal_sum_of_nonneg (fun e _ => hw e)]
  rw [show (∑ e ∈ kedges T₀, ENNReal.ofReal (w e)) =
      ∑ e ∈ kedges T₀, ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Iio (w e)).indicator 1 t from
    sum_congr rfl fun e _ => (lintegral_Ioi_indicator_Iio (hw e)).symm]
  rw [← lintegral_finsetSum _ (fun e _ => measurable_one.indicator measurableSet_Iio)]
  refine lintegral_congr fun t => ?_
  have hcount := card_inter_add_kappa w T₀ hT₀ hmin t
  have hT := card_kedges_of_isTree hT₀
  have hsplit := card_filter_add_card_filter_not (s := kedges T₀) (fun e => w e ≤ t)
  have hfil : (kedges T₀).filter (fun e => w e ≤ t) = kedges T₀ ∩ below w t := by
    ext e
    simp [mem_below]
  have hsum : ∑ e ∈ kedges T₀, (Set.Iio (w e)).indicator (1 : ℝ → ℝ≥0∞) t =
      (((kedges T₀).filter (fun e => ¬ w e ≤ t)).card : ℝ≥0∞) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun e _ => ?_
    simp only [Set.indicator_apply, Set.mem_Iio, Pi.one_apply, not_le]
    split_ifs <;> simp
  rw [hfil] at hsplit
  rw [hsum]
  congr 1
  omega

end FriezeZeta3
