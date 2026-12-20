/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Prob
public import FriezeZeta3.Asymp

/-!
# Second moment of the number of small tree components

`treeN K H = ∑_{k=1}^{K} #(treeComps H k)` counts the components of `gr H` that are trees with at
most `K` vertices. For the random graph `below w t` (each edge present with probability `p`):

* `ex_pair_sub_le`: for two vertex sets `S`, `S'` the covariance of the events "`S` (resp. `S'`)
  is a tree component" is at most `[S = S'] P(S) + |S||S'| p P(S ∧ S')`;
* `var_treeN_le`: `Var(treeN) ≤ E treeN + K² p n²`;
* `prob_treeN_le`: Chebyshev's inequality for `treeN`.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Finset

variable {n : ℕ}

/-- The number of tree components with at most `K` vertices. -/
noncomputable def treeN (K : ℕ) (H : Finset (KEdge n)) : ℝ :=
  ∑ k ∈ Icc 1 K, ((treeComps H k).card : ℝ)

/-- The indicator of the event "`S` is a component of `gr H` whose edges form a tree". -/
noncomputable def ind (H : Finset (KEdge n)) (S : Finset (Fin n)) : ℝ :=
  if H ∩ dom S ∈ treesIn S then 1 else 0

theorem ind_nonneg (H : Finset (KEdge n)) (S : Finset (Fin n)) : 0 ≤ ind H S := by
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one (H : Finset (KEdge n)) (S : Finset (Fin n)) : ind H S ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

theorem treeN_eq (K : ℕ) (H : Finset (KEdge n)) :
    treeN K H = ∑ k ∈ Icc 1 K, ∑ S ∈ Finset.univ.powersetCard k, ind H S := by
  unfold treeN
  refine sum_congr rfl fun k _ => ?_
  rw [treeComps, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun S _ => ?_
  unfold ind
  split_ifs <;> simp

theorem treeN_nonneg (K : ℕ) (H : Finset (KEdge n)) : 0 ≤ treeN K H :=
  sum_nonneg fun k _ => Nat.cast_nonneg _

theorem treeN_le (K : ℕ) (H : Finset (KEdge n)) : treeN K H ≤ n := by
  unfold treeN
  have h1 : ∑ k ∈ Icc 1 K, (treeComps H k).card ≤ ∑ k ∈ Icc 1 K, compsCard H k :=
    sum_le_sum fun k _ => card_treeComps_le H k
  have h2 := sum_compsCard_le_kappa H (Icc 1 K)
  have h3 := kappa_le H
  exact_mod_cast h1.trans (h2.trans h3)

/-! ### Two disjoint vertex sets -/

theorem disjoint_edgesIn_dom {S S' : Finset (Fin n)} (h : Disjoint S S') :
    Disjoint (edgesIn S) (dom S') := by
  rw [Finset.disjoint_left]
  intro e he he'
  have hS := mem_edgesIn.1 he
  rcases mem_union.1 he' with h1 | h1
  · obtain ⟨e, hediag⟩ := e
    induction e using Sym2.ind with
    | h u v =>
      have hu := hS u (Sym2.mem_mk_left _ _)
      have hu' := mem_edgesIn.1 h1 u (Sym2.mem_mk_left _ _)
      exact Finset.disjoint_left.1 h hu hu'
  · obtain ⟨-, -⟩ := mem_cross.1 h1
    obtain ⟨⟨v, hv, hvS'⟩, -⟩ := mem_cross.1 h1
    exact Finset.disjoint_left.1 h (hS v hv) hvS'

/-- The edges meeting both of two disjoint sets `S`, `S'` number at most `|S| |S'|`. -/
theorem card_dom_inter_le {S S' : Finset (Fin n)} (h : Disjoint S S') :
    (dom S ∩ dom S').card ≤ S.card * S'.card := by
  classical
  have hsub : (dom S ∩ dom S').image Subtype.val ⊆
      (S ×ˢ S').image (fun p : Fin n × Fin n => s(p.1, p.2)) := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    rw [mem_inter] at he
    -- `e` has an end in `S` and an end in `S'`
    have hmeet : ∀ T : Finset (Fin n), e ∈ dom T → ∃ v ∈ (e : Sym2 (Fin n)), v ∈ T := by
      intro T hT
      rcases mem_union.1 hT with h1 | h1
      · obtain ⟨e, hediag⟩ := e
        induction e using Sym2.ind with
        | h u v => exact ⟨u, Sym2.mem_mk_left _ _, mem_edgesIn.1 h1 u (Sym2.mem_mk_left _ _)⟩
      · exact (mem_cross.1 h1).1
    obtain ⟨u, hu, huS⟩ := hmeet S he.1
    obtain ⟨v, hv, hvS'⟩ := hmeet S' he.2
    have huv : u ≠ v := fun huv => Finset.disjoint_left.1 h huS (huv ▸ hvS')
    refine mem_image.2 ⟨(u, v), mem_product.2 ⟨huS, hvS'⟩, ?_⟩
    exact ((Sym2.mem_and_mem_iff huv).1 ⟨hu, hv⟩).symm
  have h1 := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective] at h1
  exact h1.trans (card_image_le.trans (card_product _ _).le)

/-- For two disjoint sets, both events at once are the event `G ∩ (dom S ∪ dom S') = A ∪ A'`. -/
theorem ind_mul_ind_eq {S S' : Finset (Fin n)} (h : Disjoint S S') (H : Finset (KEdge n)) :
    ind H S * ind H S' = ∑ A ∈ treesIn S, ∑ A' ∈ treesIn S',
      (if H ∩ (dom S ∪ dom S') = A ∪ A' then (1 : ℝ) else 0) := by
  classical
  have hS : ind H S = ∑ A ∈ treesIn S, (if H ∩ dom S = A then (1 : ℝ) else 0) := by
    unfold ind; rw [sum_ite_eq]
  have hS' : ind H S' = ∑ A' ∈ treesIn S', (if H ∩ dom S' = A' then (1 : ℝ) else 0) := by
    unfold ind; rw [sum_ite_eq]
  rw [hS, hS', sum_mul_sum]
  refine sum_congr rfl fun A hA => sum_congr rfl fun A' hA' => ?_
  have hAS := (mem_treesIn.1 hA).1
  have hAS' := (mem_treesIn.1 hA').1
  have hAD : A ⊆ dom S := hAS.trans (edgesIn_subset_dom S)
  have hAD' : A' ⊆ dom S' := hAS'.trans (edgesIn_subset_dom S')
  have hA_D' : A ∩ dom S' = ∅ :=
    disjoint_iff_inter_eq_empty.1 ((disjoint_edgesIn_dom h).mono_left hAS)
  have hA'_D : A' ∩ dom S = ∅ :=
    disjoint_iff_inter_eq_empty.1 ((disjoint_edgesIn_dom h.symm).mono_left hAS')
  have hiff : (H ∩ dom S = A ∧ H ∩ dom S' = A') ↔ H ∩ (dom S ∪ dom S') = A ∪ A' := by
    constructor
    · rintro ⟨h1, h2⟩
      rw [inter_union_distrib_left, h1, h2]
    · intro h3
      constructor
      · calc H ∩ dom S = (H ∩ (dom S ∪ dom S')) ∩ dom S := by
              rw [inter_assoc, union_inter_cancel_left]
          _ = A := by rw [h3, union_inter_distrib_right, inter_eq_left.2 hAD, hA'_D, union_empty]
      · calc H ∩ dom S' = (H ∩ (dom S ∪ dom S')) ∩ dom S' := by
              rw [inter_assoc, union_inter_cancel_right]
          _ = A' := by
              rw [h3, union_inter_distrib_right, inter_eq_left.2 hAD', hA_D', empty_union]
  by_cases h1 : H ∩ dom S = A
  · by_cases h2 : H ∩ dom S' = A'
    · rw [if_pos h1, if_pos h2, if_pos (hiff.1 ⟨h1, h2⟩), mul_one]
    · rw [if_pos h1, if_neg h2, if_neg (fun h3 => h2 (hiff.2 h3).2), mul_zero]
  · rw [if_neg h1, zero_mul, if_neg (fun h3 => h1 (hiff.2 h3).1)]

section prob

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Covariance of two tree-component events. -/
theorem ex_pair_sub_le (t : ℝ) (S S' : Finset (Fin n)) :
    ex ν n t (fun H => ind H S * ind H S') - ex ν n t (fun H => ind H S) * ex ν n t (fun H => ind H S')
      ≤ (if S = S' then ex ν n t (fun H => ind H S) else 0) +
        (S.card * S'.card : ℝ) * ν.real (Set.Iic t) * ex ν n t (fun H => ind H S * ind H S') := by
  classical
  set p := ν.real (Set.Iic t) with hp
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    rw [hp, ← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _)
  have hexnn : ∀ f : Finset (KEdge n) → ℝ, (∀ H, 0 ≤ f H) → 0 ≤ ex ν n t f :=
    fun f hf => sum_nonneg fun H _ => mul_nonneg (law_nonneg t H) (hf H)
  have hjoint_nn : 0 ≤ ex ν n t (fun H => ind H S * ind H S') :=
    hexnn _ fun H => mul_nonneg (ind_nonneg H S) (ind_nonneg H S')
  have hrest : 0 ≤ (S.card * S'.card : ℝ) * p * ex ν n t (fun H => ind H S * ind H S') := by
    positivity
  by_cases hSS : S = S'
  · subst hSS
    rw [if_pos rfl]
    have : (fun H => ind H S * ind H S) = fun H => ind H S := by
      funext H; unfold ind; split_ifs <;> norm_num
    rw [this]
    have h0 := hexnn (fun H => ind H S) (fun H => ind_nonneg H S)
    have h1 : 0 ≤ ex ν n t (fun H => ind H S) * ex ν n t (fun H => ind H S) := mul_nonneg h0 h0
    have h2 : 0 ≤ (S.card * S.card : ℝ) * p * ex ν n t (fun H => ind H S) := by positivity
    linarith
  rw [if_neg hSS, zero_add]
  by_cases hdis : Disjoint S S'
  swap
  · -- intersecting distinct sets cannot both be components
    have hzero : (fun H => ind H S * ind H S') = fun _ => 0 := by
      funext H
      unfold ind
      by_cases h1 : H ∩ dom S ∈ treesIn S
      · by_cases h2 : H ∩ dom S' ∈ treesIn S'
        · rcases (isComp_of_mem_treesIn h1).eq_or_disjoint (isComp_of_mem_treesIn h2) with h | h
          · exact absurd h hSS
          · exact absurd h hdis
        · simp [h2]
      · simp [h1]
    rw [hzero, ex_const]
    have h1 := hexnn (fun H => ind H S) (fun H => ind_nonneg H S)
    have h2 := hexnn (fun H => ind H S') (fun H => ind_nonneg H S')
    simp only [mul_zero]
    nlinarith
  -- disjoint sets
  set D := dom S
  set D' := dom S'
  set m := (D ∩ D').card
  have hm : (m : ℝ) ≤ S.card * S'.card := by exact_mod_cast card_dom_inter_le hdis
  have hjoint : ex ν n t (fun H => ind H S * ind H S') = ∑ A ∈ treesIn S, ∑ A' ∈ treesIn S',
      p ^ (A ∪ A').card * (1 - p) ^ ((D ∪ D').card - (A ∪ A').card) := by
    simp_rw [ind_mul_ind_eq hdis]
    rw [ex_sum]
    refine sum_congr rfl fun A hA => ?_
    rw [ex_sum]
    refine sum_congr rfl fun A' hA' => ?_
    exact ex_inter_eq t _ _ (union_subset_union
      ((mem_treesIn.1 hA).1.trans (edgesIn_subset_dom S))
      ((mem_treesIn.1 hA').1.trans (edgesIn_subset_dom S')))
  have hsingle : ∀ T : Finset (Fin n), ex ν n t (fun H => ind H T) = ∑ A ∈ treesIn T,
      p ^ A.card * (1 - p) ^ ((dom T).card - A.card) := by
    intro T
    have : (fun H => ind H T) = fun H => ∑ A ∈ treesIn T, (if H ∩ dom T = A then (1 : ℝ) else 0) := by
      funext H; unfold ind; rw [sum_ite_eq]
    rw [this, ex_sum]
    exact sum_congr rfl fun A hA => ex_inter_eq t _ _
      ((mem_treesIn.1 hA).1.trans (edgesIn_subset_dom T))
  rw [hjoint, hsingle S, hsingle S', sum_mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun A hA => ?_
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun A' hA' => ?_
  have hAS := (mem_treesIn.1 hA).1
  have hAS' := (mem_treesIn.1 hA').1
  have hdisjA : Disjoint A A' :=
    (disjoint_edgesIn_dom hdis).mono hAS (hAS'.trans (edgesIn_subset_dom S'))
  have hcardU : (A ∪ A').card = A.card + A'.card := card_union_of_disjoint hdisjA
  have hAD : A ⊆ D := hAS.trans (edgesIn_subset_dom S)
  have hAD' : A' ⊆ D' := hAS'.trans (edgesIn_subset_dom S')
  have hsubU : A ∪ A' ⊆ D ∪ D' := union_subset_union hAD hAD'
  have hcUD := card_le_card hsubU
  have hcA := card_le_card hAD
  have hcA' := card_le_card hAD'
  have hUI := card_union_add_card_inter D D'
  set u := (D ∪ D').card - (A ∪ A').card with hu
  have hexp : (D.card - A.card) + (D'.card - A'.card) = u + m := by omega
  rw [hcardU] at hu ⊢
  have hq0 : 0 ≤ 1 - p := by linarith
  have hbern : 1 - (1 - p) ^ m ≤ m * p := by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) m
    rw [← sub_eq_add_neg] at this
    nlinarith
  have hprod : p ^ A.card * (1 - p) ^ (D.card - A.card) *
      (p ^ A'.card * (1 - p) ^ (D'.card - A'.card)) =
      p ^ (A.card + A'.card) * (1 - p) ^ u * (1 - p) ^ m := by
    have hq : (1 - p) ^ (D.card - A.card) * (1 - p) ^ (D'.card - A'.card) =
        (1 - p) ^ u * (1 - p) ^ m := by
      rw [← pow_add, ← pow_add, hexp]
    calc p ^ A.card * (1 - p) ^ (D.card - A.card) * (p ^ A'.card * (1 - p) ^ (D'.card - A'.card))
        = p ^ A.card * p ^ A'.card *
          ((1 - p) ^ (D.card - A.card) * (1 - p) ^ (D'.card - A'.card)) := by ring
      _ = p ^ (A.card + A'.card) * ((1 - p) ^ u * (1 - p) ^ m) := by rw [hq, ← pow_add]
      _ = _ := by ring
  rw [hprod]
  have hX : 0 ≤ p ^ (A.card + A'.card) * (1 - p) ^ u := by positivity
  calc p ^ (A.card + A'.card) * (1 - p) ^ u - p ^ (A.card + A'.card) * (1 - p) ^ u * (1 - p) ^ m
      = p ^ (A.card + A'.card) * (1 - p) ^ u * (1 - (1 - p) ^ m) := by ring
    _ ≤ p ^ (A.card + A'.card) * (1 - p) ^ u * (m * p) := mul_le_mul_of_nonneg_left hbern hX
    _ ≤ p ^ (A.card + A'.card) * (1 - p) ^ u * (S.card * S'.card * p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hp0) hX
    _ = (S.card * S'.card : ℝ) * p * (p ^ (A.card + A'.card) * (1 - p) ^ u) := by ring

theorem ex_treeN (t : ℝ) (K : ℕ) :
    ex ν n t (fun H => treeN K H) = ∑ k ∈ Icc 1 K, lowT n k (ν.real (Set.Iic t)) := by
  unfold treeN
  rw [ex_sum]
  exact sum_congr rfl fun k hk => ex_treeComps t (mem_Icc.1 hk).1

/-- The vertex sets with `1 ≤ |S| ≤ K`. -/
noncomputable def idxK (n K : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun S => 1 ≤ S.card ∧ S.card ≤ K)

theorem treeN_eq_idx (K : ℕ) (H : Finset (KEdge n)) :
    treeN K H = ∑ S ∈ idxK n K, ind H S := by
  classical
  rw [treeN_eq]
  have hmaps : ∀ S ∈ idxK n K, S.card ∈ Icc 1 K := by
    intro S hS
    simp only [idxK, mem_filter, mem_univ, true_and] at hS
    exact mem_Icc.2 hS
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun k hk => ?_
  refine sum_congr ?_ fun S _ => rfl
  ext S
  simp only [idxK, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
  have := mem_Icc.1 hk
  constructor
  · intro h; exact ⟨⟨h ▸ this.1, h ▸ this.2⟩, h⟩
  · intro h; exact h.2

theorem ex_sq_sub (t : ℝ) (f : Finset (KEdge n) → ℝ) (c : ℝ) :
    ex ν n t (fun H => (f H - c) ^ 2) = ex ν n t (fun H => f H ^ 2) - 2 * c * ex ν n t f + c ^ 2 := by
  unfold ex
  have : ∀ H, law ν n t H * (f H - c) ^ 2 =
      law ν n t H * f H ^ 2 - 2 * c * (law ν n t H * f H) + c ^ 2 * law ν n t H := by
    intro H; ring
  rw [sum_congr rfl fun H _ => this H, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_law, mul_one]

/-- **Variance of the number of small tree components.** -/
theorem var_treeN_le (t : ℝ) (K : ℕ) :
    ex ν n t (fun H => treeN K H ^ 2) - ex ν n t (fun H => treeN K H) ^ 2 ≤
      ex ν n t (fun H => treeN K H) + (K : ℝ) ^ 2 * ν.real (Set.Iic t) * (n : ℝ) ^ 2 := by
  classical
  set p := ν.real (Set.Iic t)
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hsq : (fun H => treeN K H ^ 2) =
      fun H => ∑ S ∈ idxK n K, ∑ S' ∈ idxK n K, ind H S * ind H S' := by
    funext H; rw [treeN_eq_idx, sq, sum_mul_sum]
  have hex2 : ex ν n t (fun H => treeN K H ^ 2) =
      ∑ S ∈ idxK n K, ∑ S' ∈ idxK n K, ex ν n t (fun H => ind H S * ind H S') := by
    rw [hsq, ex_sum]
    exact sum_congr rfl fun S _ => ex_sum _ _ _
  have hex1 : ex ν n t (fun H => treeN K H) = ∑ S ∈ idxK n K, ex ν n t (fun H => ind H S) := by
    simp_rw [treeN_eq_idx]
    exact ex_sum _ _ _
  have hle_n2 : ex ν n t (fun H => treeN K H ^ 2) ≤ (n : ℝ) ^ 2 := by
    calc ex ν n t (fun H => treeN K H ^ 2) ≤ ex ν n t (fun _ => (n : ℝ) ^ 2) :=
          ex_mono fun H => pow_le_pow_left₀ (treeN_nonneg K H) (treeN_le K H) 2
      _ = (n : ℝ) ^ 2 := ex_const t _
  have hcard : ∀ S ∈ idxK n K, (S.card : ℝ) ≤ K := by
    intro S hS
    simp only [idxK, mem_filter, mem_univ, true_and] at hS
    exact_mod_cast hS.2
  have hjnn : ∀ S S', 0 ≤ ex ν n t (fun H => ind H S * ind H S') := fun S S' =>
    sum_nonneg fun H _ => mul_nonneg (law_nonneg t H) (mul_nonneg (ind_nonneg H S) (ind_nonneg H S'))
  have hmain : ex ν n t (fun H => treeN K H ^ 2) - ex ν n t (fun H => treeN K H) ^ 2 ≤
      ex ν n t (fun H => treeN K H) + (K : ℝ) ^ 2 * p * ex ν n t (fun H => treeN K H ^ 2) := by
    rw [hex2, hex1, sq, sum_mul_sum, ← sum_sub_distrib]
    calc ∑ S ∈ idxK n K, (∑ S' ∈ idxK n K, ex ν n t (fun H => ind H S * ind H S') -
          ∑ S' ∈ idxK n K, ex ν n t (fun H => ind H S) * ex ν n t (fun H => ind H S'))
        = ∑ S ∈ idxK n K, ∑ S' ∈ idxK n K, (ex ν n t (fun H => ind H S * ind H S') -
          ex ν n t (fun H => ind H S) * ex ν n t (fun H => ind H S')) := by
          refine sum_congr rfl fun S _ => ?_
          rw [sum_sub_distrib]
      _ ≤ ∑ S ∈ idxK n K, ∑ S' ∈ idxK n K, ((if S = S' then ex ν n t (fun H => ind H S) else 0) +
          (K : ℝ) ^ 2 * p * ex ν n t (fun H => ind H S * ind H S')) := by
          refine sum_le_sum fun S hS => sum_le_sum fun S' hS' => ?_
          refine (ex_pair_sub_le t S S').trans (add_le_add le_rfl ?_)
          refine mul_le_mul_of_nonneg_right ?_ (hjnn S S')
          refine mul_le_mul_of_nonneg_right ?_ hp0
          rw [sq]
          exact mul_le_mul (hcard S hS) (hcard S' hS') (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ∑ S ∈ idxK n K, ex ν n t (fun H => ind H S) + (K : ℝ) ^ 2 * p *
          ∑ S ∈ idxK n K, ∑ S' ∈ idxK n K, ex ν n t (fun H => ind H S * ind H S') := by
          rw [mul_sum]
          simp_rw [mul_sum]
          rw [← sum_add_distrib]
          refine sum_congr rfl fun S hS => ?_
          rw [sum_add_distrib, sum_ite_eq, if_pos hS]
  calc _ ≤ _ := hmain
    _ ≤ ex ν n t (fun H => treeN K H) + (K : ℝ) ^ 2 * p * (n : ℝ) ^ 2 := by
        gcongr

/-- **Chebyshev's inequality** for the number of small tree components. -/
theorem prob_treeN_le (t : ℝ) (K : ℕ) {r : ℝ} (hr : 0 < r) :
    (wlaw ν n).real {w | treeN K (below w t) ≤ ex ν n t (fun H => treeN K H) - r} ≤
      (ex ν n t (fun H => treeN K H) + (K : ℝ) ^ 2 * ν.real (Set.Iic t) * (n : ℝ) ^ 2) / r ^ 2 := by
  classical
  set c := ex ν n t (fun H => treeN K H)
  rw [← ex_indicator t (fun H => treeN K H ≤ c - r)]
  calc ex ν n t (fun H => if treeN K H ≤ c - r then 1 else 0)
      ≤ ex ν n t (fun H => (1 / r ^ 2) * (treeN K H - c) ^ 2) := by
        refine ex_mono fun H => ?_
        split_ifs with h
        · rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
          have : r ≤ c - treeN K H := by linarith
          nlinarith
        · positivity
    _ = (1 / r ^ 2) * (ex ν n t (fun H => treeN K H ^ 2) - c ^ 2) := by
        rw [ex_const_mul, ex_sq_sub]
        ring
    _ ≤ (1 / r ^ 2) * (c + (K : ℝ) ^ 2 * ν.real (Set.Iic t) * (n : ℝ) ^ 2) := by
        gcongr
        exact var_treeN_le t K
    _ = _ := by ring

end prob

end FriezeZeta3
