/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Comp
public import FriezeZeta3.Identity

/-!
# Expected number of components of the random graph `G_w(t)`

The weights `w` are i.i.d. with law `ν` on the edges of `K_n` (product measure `wlaw ν n`).
For a threshold `t`, the random graph `below w t` contains each edge independently with
probability `p = ν(-∞, t]`. We compute the probabilities of cylinder events, and bound the
expected number of components `Φ = E[κ(below w t)]`:

* `ex_kappa_ge`: `Φ ≥ ∑_{k=1}^{K} C(n,k) k^{k-2} p^{k-1} (1-p)^{C(k,2) + k(n-k) - (k-1)}`
  (tree components of size `k`, Cayley's formula);
* `ex_kappa_le`: `Φ ≤ ∑_{k=1}^{K} (… + C(n,k) C(C(k,2),k) p^k) + n/(K+1)`;
* `ex_kappa_sub_one_le_dom`, `ex_kappa_sub_one_le_tail`: bounds on `Φ - 1` by components of
  size `≤ n/2`.

Finally `lintegral_mstWeight`: `E[MST] = ∫_{t>0} (Φ(t) - 1) dt` (Tonelli).
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Finset

open scoped ENNReal

variable {n : ℕ}

/-- i.i.d. weights with law `ν` on the edges of `K_n`. -/
noncomputable abbrev wlaw (ν : Measure ℝ) (n : ℕ) : Measure (KEdge n → ℝ) :=
  Measure.pi fun _ : KEdge n => ν

/-! ### Measurability of `below` -/

theorem below_eq_iff {w : KEdge n → ℝ} {t : ℝ} {H : Finset (KEdge n)} :
    below w t = H ↔ ∀ e, (w e ≤ t ↔ e ∈ H) := by
  rw [Finset.ext_iff]
  simp only [mem_below]

theorem measurableSet_below_eq (t : ℝ) (H : Finset (KEdge n)) :
    MeasurableSet {w : KEdge n → ℝ | below w t = H} := by
  have : {w : KEdge n → ℝ | below w t = H} = ⋂ e, {w : KEdge n → ℝ | (w e ≤ t ↔ e ∈ H)} := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_iInter, below_eq_iff]
  rw [this]
  refine MeasurableSet.iInter fun e => ?_
  by_cases he : e ∈ H
  · simp only [he, iff_true]
    exact measurableSet_le (measurable_pi_apply e) measurable_const
  · simp only [he, iff_false]
    exact (measurableSet_le (measurable_pi_apply e) measurable_const).compl

theorem measurableSet_below_eq_prod (H : Finset (KEdge n)) :
    MeasurableSet {p : (KEdge n → ℝ) × ℝ | below p.1 p.2 = H} := by
  have : {p : (KEdge n → ℝ) × ℝ | below p.1 p.2 = H} =
      ⋂ e, {p : (KEdge n → ℝ) × ℝ | (p.1 e ≤ p.2 ↔ e ∈ H)} := by
    ext p
    simp only [Set.mem_setOf_eq, Set.mem_iInter, below_eq_iff]
  rw [this]
  refine MeasurableSet.iInter fun e => ?_
  have hm : MeasurableSet {p : (KEdge n → ℝ) × ℝ | p.1 e ≤ p.2} :=
    measurableSet_le ((measurable_pi_apply e).comp measurable_fst) measurable_snd
  by_cases he : e ∈ H
  · simp only [he, iff_true]; exact hm
  · simp only [he, iff_false]; exact hm.compl

/-- A function of a `Finset (KEdge n)`-valued map with measurable fibres, as a finite sum of
indicators. -/
theorem comp_eq_sum_indicator {X M : Type*} [AddCommMonoid M] (Φ : X → Finset (KEdge n))
    (g : Finset (KEdge n) → M) (x : X) :
    g (Φ x) = ∑ H, (Φ ⁻¹' {H}).indicator (fun _ => g H) x := by
  classical
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
  rw [sum_ite_eq]
  simp

theorem measurable_comp_fibres {X : Type*} [MeasurableSpace X] (Φ : X → Finset (KEdge n))
    (hΦ : ∀ H, MeasurableSet (Φ ⁻¹' {H})) (g : Finset (KEdge n) → ℝ≥0∞) :
    Measurable fun x => g (Φ x) := by
  have : (fun x => g (Φ x)) = fun x => ∑ H, (Φ ⁻¹' {H}).indicator (fun _ => g H) x := by
    funext x; exact comp_eq_sum_indicator Φ g x
  rw [this]
  exact Finset.measurable_sum _ fun H _ => measurable_const.indicator (hΦ H)

theorem lintegral_comp_fibres {X : Type*} [MeasurableSpace X] (m : Measure X)
    (Φ : X → Finset (KEdge n)) (hΦ : ∀ H, MeasurableSet (Φ ⁻¹' {H}))
    (g : Finset (KEdge n) → ℝ≥0∞) :
    ∫⁻ x, g (Φ x) ∂m = ∑ H, g H * m (Φ ⁻¹' {H}) := by
  have : (fun x => g (Φ x)) = fun x => ∑ H, (Φ ⁻¹' {H}).indicator (fun _ => g H) x := by
    funext x; exact comp_eq_sum_indicator Φ g x
  rw [this, lintegral_finsetSum _ fun H _ => measurable_const.indicator (hΦ H)]
  refine sum_congr rfl fun H _ => ?_
  rw [lintegral_indicator_const (hΦ H)]

/-! ### The law of `below w t` -/

section law

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `P(below w t = H)`. -/
noncomputable def law (n : ℕ) (t : ℝ) (H : Finset (KEdge n)) : ℝ :=
  (wlaw ν n).real {w | below w t = H}

/-- Expectation of a function of `below w t`. -/
noncomputable def ex (n : ℕ) (t : ℝ) (f : Finset (KEdge n) → ℝ) : ℝ :=
  ∑ H, law ν n t H * f H

variable {ν}

theorem law_nonneg (t : ℝ) (H : Finset (KEdge n)) : 0 ≤ law ν n t H := measureReal_nonneg

theorem ex_mono {t : ℝ} {f g : Finset (KEdge n) → ℝ} (h : ∀ H, f H ≤ g H) :
    ex ν n t f ≤ ex ν n t g :=
  sum_le_sum fun H _ => mul_le_mul_of_nonneg_left (h H) (law_nonneg t H)

theorem ex_add (t : ℝ) (f g : Finset (KEdge n) → ℝ) :
    ex ν n t (fun H => f H + g H) = ex ν n t f + ex ν n t g := by
  simp only [ex, mul_add, sum_add_distrib]

theorem ex_sub (t : ℝ) (f g : Finset (KEdge n) → ℝ) :
    ex ν n t (fun H => f H - g H) = ex ν n t f - ex ν n t g := by
  simp only [ex, mul_sub, sum_sub_distrib]

theorem ex_sum {ι : Type*} (s : Finset ι) (t : ℝ) (f : ι → Finset (KEdge n) → ℝ) :
    ex ν n t (fun H => ∑ i ∈ s, f i H) = ∑ i ∈ s, ex ν n t (f i) := by
  simp only [ex, mul_sum]
  exact sum_comm

theorem ex_const_mul (t : ℝ) (c : ℝ) (f : Finset (KEdge n) → ℝ) :
    ex ν n t (fun H => c * f H) = c * ex ν n t f := by
  simp only [ex, mul_sum]
  exact sum_congr rfl fun H _ => by ring

theorem lintegral_below (t : ℝ) (g : Finset (KEdge n) → ℝ≥0∞) :
    ∫⁻ w, g (below w t) ∂(wlaw ν n) = ∑ H, g H * (wlaw ν n) {w | below w t = H} :=
  lintegral_comp_fibres _ (fun w => below w t) (fun H => measurableSet_below_eq t H) g

theorem sum_law (t : ℝ) : ∑ H, law ν n t H = 1 := by
  have h := lintegral_below (ν := ν) (n := n) t (fun _ => 1)
  simp only [lintegral_const, measure_univ, one_mul] at h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun H _ => measure_ne_top _ _)] at h'
  simpa [law, Measure.real] using h'.symm

theorem ex_const (t : ℝ) (c : ℝ) : ex ν n t (fun _ => c) = c := by
  rw [ex, ← sum_mul, sum_law, one_mul]

/-- `E[1_{P(below w t)}] = P(P(below w t))`. -/
theorem ex_indicator (t : ℝ) (P : Finset (KEdge n) → Prop) [DecidablePred P] :
    ex ν n t (fun H => if P H then 1 else 0) = (wlaw ν n).real {w | P (below w t)} := by
  have hset : {w : KEdge n → ℝ | P (below w t)} =
      ⋃ H ∈ Finset.univ.filter P, {w | below w t = H} := by
    ext w
    simp
  rw [hset, measureReal_biUnion_finset]
  · rw [sum_filter, ex]
    refine sum_congr rfl fun H _ => ?_
    split_ifs <;> simp [law]
  · intro H _ H' _ hne
    exact Set.disjoint_left.2 fun w h h' => hne (h.symm.trans h')
  · intro H _
    exact measurableSet_below_eq t H

/-! ### Cylinder events -/

/-- `P(B ⊆ G_w(t), G_w(t) ∩ C = ∅) = p^|B| (1-p)^|C|` for disjoint `B`, `C`. -/
theorem prob_cyl (t : ℝ) (B C : Finset (KEdge n)) (hBC : Disjoint B C) :
    (wlaw ν n).real {w | B ⊆ below w t ∧ Disjoint (below w t) C} =
      ν.real (Set.Iic t) ^ B.card * (1 - ν.real (Set.Iic t)) ^ C.card := by
  classical
  have hset : {w : KEdge n → ℝ | B ⊆ below w t ∧ Disjoint (below w t) C} =
      Set.pi Set.univ (fun e => if e ∈ B then Set.Iic t else if e ∈ C then Set.Ioi t
        else Set.univ) := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · rintro ⟨hB, hC⟩ e
      by_cases heB : e ∈ B
      · rw [if_pos heB]; exact mem_below.1 (hB heB)
      · rw [if_neg heB]
        by_cases heC : e ∈ C
        · rw [if_pos heC, Set.mem_Ioi]
          by_contra hle
          exact Finset.disjoint_left.1 hC (mem_below.2 (not_lt.1 hle)) heC
        · rw [if_neg heC]; exact Set.mem_univ _
    · intro h
      refine ⟨fun e heB => mem_below.2 ?_, Finset.disjoint_left.2 fun e he heC => ?_⟩
      · have := h e
        rwa [if_pos heB] at this
      · have := h e
        rw [if_neg (Finset.disjoint_right.1 hBC heC), if_pos heC, Set.mem_Ioi] at this
        exact absurd (mem_below.1 he) (not_le.2 this)
  have hIoi : ν.real (Set.Ioi t) = 1 - ν.real (Set.Iic t) := by
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [hset, measureReal_def, Measure.pi_pi]
  have hprod : ∀ e : KEdge n, ν (if e ∈ B then Set.Iic t else if e ∈ C then Set.Ioi t
      else Set.univ) = (if e ∈ B then ν (Set.Iic t) else 1) *
        (if e ∈ C then ν (Set.Ioi t) else 1) := by
    intro e
    by_cases heB : e ∈ B
    · rw [if_pos heB, if_pos heB, if_neg (Finset.disjoint_left.1 hBC heB), mul_one]
    · rw [if_neg heB, if_neg heB, one_mul]
      split_ifs <;> simp
  simp only [hprod, prod_mul_distrib, prod_ite_mem_eq, prod_const, ENNReal.toReal_mul,
    ENNReal.toReal_pow]
  rw [← hIoi]
  rfl

/-- `E[1_{B ⊆ G, G ∩ C = ∅}] = p^|B| (1-p)^|C|`. -/
theorem ex_cyl (t : ℝ) (B C : Finset (KEdge n)) (hBC : Disjoint B C) :
    ex ν n t (fun H => if B ⊆ H ∧ Disjoint H C then 1 else 0) =
      ν.real (Set.Iic t) ^ B.card * (1 - ν.real (Set.Iic t)) ^ C.card := by
  rw [ex_indicator, prob_cyl t B C hBC]

/-- For `A ⊆ D`: `E[1_{G ∩ D = A}] = p^|A| (1-p)^(|D| - |A|)`. -/
theorem ex_inter_eq (t : ℝ) (A D : Finset (KEdge n)) (hAD : A ⊆ D) :
    ex ν n t (fun H => if H ∩ D = A then 1 else 0) =
      ν.real (Set.Iic t) ^ A.card * (1 - ν.real (Set.Iic t)) ^ (D.card - A.card) := by
  have hiff : ∀ H : Finset (KEdge n), H ∩ D = A ↔ A ⊆ H ∧ Disjoint H (D \ A) := by
    intro H
    constructor
    · rintro rfl
      refine ⟨inter_subset_left, Finset.disjoint_left.2 fun e he hDA => ?_⟩
      rw [mem_sdiff, mem_inter] at hDA
      exact hDA.2 ⟨he, hDA.1⟩
    · rintro ⟨hAH, hdis⟩
      ext e
      rw [mem_inter]
      constructor
      · rintro ⟨heH, heD⟩
        by_contra heA
        exact Finset.disjoint_left.1 hdis heH (mem_sdiff.2 ⟨heD, heA⟩)
      · intro heA
        exact ⟨hAH heA, hAD heA⟩
  have : (fun H : Finset (KEdge n) => if H ∩ D = A then (1 : ℝ) else 0) =
      fun H => if A ⊆ H ∧ Disjoint H (D \ A) then 1 else 0 := by
    funext H
    simp only [hiff H]
  rw [this, ex_cyl t A (D \ A) disjoint_sdiff, card_sdiff_of_subset hAD]

/-! ### Bounds on the expected number of components -/

/-- The expected number of tree components of size `k ≥ 1` (Cayley's formula). -/
theorem ex_treeComps (t : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ex ν n t (fun H => ((treeComps H k).card : ℝ)) =
      (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * ν.real (Set.Iic t) ^ (k - 1) *
        (1 - ν.real (Set.Iic t)) ^ (k.choose 2 + k * (n - k) - (k - 1)) := by
  classical
  set p := ν.real (Set.Iic t)
  have h1 : ∀ H : Finset (KEdge n), ((treeComps H k).card : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, ∑ A ∈ treesIn S,
        (if H ∩ dom S = A then (1 : ℝ) else 0) := by
    intro H
    rw [treeComps, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [sum_ite_eq]
    split_ifs <;> simp
  simp_rw [h1]
  rw [ex_sum]
  have h2 : ∀ S ∈ Finset.univ.powersetCard k, ex ν n t (fun H => ∑ A ∈ treesIn S,
      (if H ∩ dom S = A then (1 : ℝ) else 0)) =
      (k : ℝ) ^ (k - 2) * p ^ (k - 1) * (1 - p) ^ (k.choose 2 + k * (n - k) - (k - 1)) := by
    intro S hS
    rw [mem_powersetCard] at hS
    rw [ex_sum]
    have h3 : ∀ A ∈ treesIn S, ex ν n t (fun H => if H ∩ dom S = A then (1 : ℝ) else 0) =
        p ^ (k - 1) * (1 - p) ^ (k.choose 2 + k * (n - k) - (k - 1)) := by
      intro A hA
      have hAc := card_of_mem_treesIn hA
      rw [ex_inter_eq t A (dom S) ((mem_treesIn.1 hA).1.trans (edgesIn_subset_dom S)),
        card_dom, hS.2]
      have : A.card = k - 1 := by omega
      rw [this]
    rw [sum_congr rfl h3, sum_const, card_treesIn (by omega), hS.2, nsmul_eq_mul]
    push_cast
    ring
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The expected number of `k`-sets `S` with `k` edges of `G` inside `S`. -/
theorem ex_dense (t : ℝ) (k : ℕ) :
    ex ν n t (fun H => ((∑ S ∈ Finset.univ.powersetCard k,
      (((edgesIn S).powersetCard k).filter (fun B => B ⊆ H)).card : ℕ) : ℝ)) =
      (n.choose k : ℝ) * ((k.choose 2).choose k : ℝ) * ν.real (Set.Iic t) ^ k := by
  classical
  have h1 : ∀ H : Finset (KEdge n), ((∑ S ∈ Finset.univ.powersetCard k,
      (((edgesIn S).powersetCard k).filter (fun B => B ⊆ H)).card : ℕ) : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, ∑ B ∈ (edgesIn S).powersetCard k,
        (if B ⊆ H ∧ Disjoint H ∅ then (1 : ℝ) else 0) := by
    intro H
    rw [Nat.cast_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun B _ => ?_
    simp
  simp_rw [h1]
  rw [ex_sum]
  have h2 : ∀ S ∈ Finset.univ.powersetCard k, ex ν n t (fun H =>
      ∑ B ∈ (edgesIn S).powersetCard k, (if B ⊆ H ∧ Disjoint H ∅ then (1 : ℝ) else 0)) =
      ((k.choose 2).choose k : ℝ) * ν.real (Set.Iic t) ^ k := by
    intro S hS
    rw [mem_powersetCard] at hS
    rw [ex_sum]
    have h3 : ∀ B ∈ (edgesIn S).powersetCard k,
        ex ν n t (fun H => if B ⊆ H ∧ Disjoint H ∅ then (1 : ℝ) else 0) =
          ν.real (Set.Iic t) ^ k := by
      intro B hB
      rw [ex_cyl t B ∅ (disjoint_empty_right B), (mem_powersetCard.1 hB).2, card_empty,
        pow_zero, mul_one]
    rw [sum_congr rfl h3, sum_const, card_powersetCard, card_edgesIn, hS.2, nsmul_eq_mul]
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The expected number of `k`-sets `S` with `k - 1` edges of `G` inside `S` and no edge of `G`
leaving `S`. -/
theorem ex_domTerm (t : ℝ) (k : ℕ) (hkn : k ≤ n) :
    ex ν n t (fun H => ((∑ S ∈ Finset.univ.powersetCard k,
      (((edgesIn S).powersetCard (k - 1)).filter
        (fun B => B ⊆ H ∧ Disjoint H (cross S))).card : ℕ) : ℝ)) =
      (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) * ν.real (Set.Iic t) ^ (k - 1) *
        (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
  classical
  have h1 : ∀ H : Finset (KEdge n), ((∑ S ∈ Finset.univ.powersetCard k,
      (((edgesIn S).powersetCard (k - 1)).filter
        (fun B => B ⊆ H ∧ Disjoint H (cross S))).card : ℕ) : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k, ∑ B ∈ (edgesIn S).powersetCard (k - 1),
        (if B ⊆ H ∧ Disjoint H (cross S) then (1 : ℝ) else 0) := by
    intro H
    rw [Nat.cast_sum]
    refine sum_congr rfl fun S _ => ?_
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun B _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  rw [ex_sum]
  have h2 : ∀ S ∈ Finset.univ.powersetCard k, ex ν n t (fun H =>
      ∑ B ∈ (edgesIn S).powersetCard (k - 1),
        (if B ⊆ H ∧ Disjoint H (cross S) then (1 : ℝ) else 0)) =
      ((k.choose 2).choose (k - 1) : ℝ) * ν.real (Set.Iic t) ^ (k - 1) *
        (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
    intro S hS
    rw [mem_powersetCard] at hS
    rw [ex_sum]
    have h3 : ∀ B ∈ (edgesIn S).powersetCard (k - 1),
        ex ν n t (fun H => if B ⊆ H ∧ Disjoint H (cross S) then (1 : ℝ) else 0) =
          ν.real (Set.Iic t) ^ (k - 1) * (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
      intro B hB
      have hB' := mem_powersetCard.1 hB
      rw [ex_cyl t B (cross S) (Finset.disjoint_of_subset_left hB'.1
        (disjoint_edgesIn_cross S)), hB'.2, card_cross, hS.2]
    rw [sum_congr rfl h3, sum_const, card_powersetCard, card_edgesIn, hS.2, nsmul_eq_mul]
    ring
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The expected number of `k`-sets with no edge of `G` leaving them. -/
theorem ex_isolated (t : ℝ) (k : ℕ) :
    ex ν n t (fun H => ((((Finset.univ.powersetCard k).filter
      (fun S => Disjoint H (cross S))).card : ℕ) : ℝ)) =
      (n.choose k : ℝ) * (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
  classical
  have h1 : ∀ H : Finset (KEdge n), ((((Finset.univ.powersetCard k).filter
      (fun S => Disjoint H (cross S))).card : ℕ) : ℝ) =
      ∑ S ∈ Finset.univ.powersetCard k,
        (if ∅ ⊆ H ∧ Disjoint H (cross S) then (1 : ℝ) else 0) := by
    intro H
    rw [card_filter, Nat.cast_sum]
    refine sum_congr rfl fun S _ => ?_
    simp
  simp_rw [h1]
  rw [ex_sum]
  have h2 : ∀ S ∈ Finset.univ.powersetCard k,
      ex ν n t (fun H => if ∅ ⊆ H ∧ Disjoint H (cross S) then (1 : ℝ) else 0) =
        (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
    intro S hS
    rw [ex_cyl t ∅ (cross S) (disjoint_empty_left _), card_empty, pow_zero, one_mul,
      card_cross, (mem_powersetCard.1 hS).2]
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The expected number of components. -/
noncomputable def Phi (ν : Measure ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ex ν n t (fun H => (kappa H : ℝ))

theorem sum_compsCard_le_kappa (H : Finset (KEdge n)) (s : Finset ℕ) :
    ∑ k ∈ s, compsCard H k ≤ kappa H := by
  classical
  rw [kappa_eq_card_comps]
  have hmaps : ∀ S ∈ (comps H).filter (fun S => S.card ∈ s), S.card ∈ s :=
    fun S hS => (mem_filter.1 hS).2
  have h := card_eq_sum_card_fiberwise (f := Finset.card) (t := s)
    (s := (comps H).filter (fun S => S.card ∈ s)) (fun S hS => mem_coe.2 (hmaps S hS))
  have h2 : ∀ k ∈ s, ((comps H).filter (fun S => S.card ∈ s)).filter (fun S => S.card = k) =
      (comps H).filter (fun S => S.card = k) := by
    intro k hk
    ext S
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ hk⟩, h3⟩
  rw [sum_congr rfl fun k hk => by rw [compsCard, ← h2 k hk]]
  rw [← h]
  exact card_le_card (filter_subset _ _)

theorem ex_kappa_ge (t : ℝ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * ν.real (Set.Iic t) ^ (k - 1) *
      (1 - ν.real (Set.Iic t)) ^ (k.choose 2 + k * (n - k) - (k - 1)) ≤ Phi ν n t := by
  calc _ = ∑ k ∈ Icc 1 K, ex ν n t (fun H => ((treeComps H k).card : ℝ)) :=
        sum_congr rfl fun k hk => (ex_treeComps t (mem_Icc.1 hk).1).symm
    _ ≤ ∑ k ∈ Icc 1 K, ex ν n t (fun H => (compsCard H k : ℝ)) :=
        sum_le_sum fun k _ => ex_mono fun H => by exact_mod_cast card_treeComps_le H k
    _ = ex ν n t (fun H => ∑ k ∈ Icc 1 K, (compsCard H k : ℝ)) := (ex_sum _ t _).symm
    _ ≤ Phi ν n t := ex_mono fun H => by exact_mod_cast sum_compsCard_le_kappa H _

theorem ex_kappa_le (t : ℝ) (K : ℕ) :
    Phi ν n t ≤ ∑ k ∈ Icc 1 K, ((n.choose k : ℝ) * (k : ℝ) ^ (k - 2) *
      ν.real (Set.Iic t) ^ (k - 1) *
        (1 - ν.real (Set.Iic t)) ^ (k.choose 2 + k * (n - k) - (k - 1)) +
      (n.choose k : ℝ) * ((k.choose 2).choose k : ℝ) * ν.real (Set.Iic t) ^ k) +
      (n : ℝ) / (K + 1) := by
  classical
  -- pointwise: κ ≤ ∑_{k ≤ K} (tree comps + dense sets) + #(big components)
  have hpt : ∀ H : Finset (KEdge n), (kappa H : ℝ) ≤ ∑ k ∈ Icc 1 K,
      (((treeComps H k).card : ℝ) + ((∑ S ∈ Finset.univ.powersetCard k,
        (((edgesIn S).powersetCard k).filter (fun B => B ⊆ H)).card : ℕ) : ℝ)) +
      (n : ℝ) / (K + 1) := by
    intro H
    have hsplit := sum_filter_add_sum_filter_not (range (n + 1)) (fun k : ℕ => K < k)
      (fun k : ℕ => compsCard H k)
    have hbig := sum_compsCard_gt_le H K
    have hsmall : ∑ k ∈ (range (n + 1)).filter (fun k => ¬ K < k), compsCard H k ≤
        ∑ k ∈ Icc 1 K, compsCard H k := by
      have hsub : (range (n + 1)).filter (fun k => ¬ K < k) ⊆ insert 0 (Icc 1 K) := by
        intro k hk
        simp only [mem_filter, mem_range, not_lt] at hk
        simp only [mem_insert, mem_Icc]
        omega
      refine (sum_le_sum_of_subset hsub).trans ?_
      rw [sum_insert (by simp), compsCard_zero, zero_add]
    have hk : (kappa H : ℝ) ≤ ∑ k ∈ Icc 1 K, (compsCard H k : ℝ) + (n : ℝ) / (K + 1) := by
      rw [kappa_eq_sum_compsCard, ← hsplit]
      push_cast
      have h1 : (∑ k ∈ (range (n + 1)).filter (fun k => K < k), (compsCard H k : ℝ)) ≤
          (n : ℝ) / (K + 1) := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact_mod_cast hbig
      have h2 : (∑ k ∈ (range (n + 1)).filter (fun k => ¬ K < k), (compsCard H k : ℝ)) ≤
          ∑ k ∈ Icc 1 K, (compsCard H k : ℝ) := by exact_mod_cast hsmall
      linarith
    refine hk.trans (add_le_add (sum_le_sum fun k _ => ?_) le_rfl)
    exact_mod_cast compsCard_le H k
  calc Phi ν n t ≤ ex ν n t (fun H => ∑ k ∈ Icc 1 K,
      (((treeComps H k).card : ℝ) + ((∑ S ∈ Finset.univ.powersetCard k,
        (((edgesIn S).powersetCard k).filter (fun B => B ⊆ H)).card : ℕ) : ℝ)) +
      (n : ℝ) / (K + 1)) := ex_mono hpt
    _ = _ := by
      rw [ex_add, ex_const, ex_sum]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      rw [ex_add, ex_treeComps t (mem_Icc.1 hk).1, ex_dense]

theorem ex_kappa_sub_one_le_dom (t : ℝ) :
    Phi ν n t - 1 ≤ ∑ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
      ν.real (Set.Iic t) ^ (k - 1) * (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
  classical
  have hpt : ∀ H : Finset (KEdge n), (kappa H : ℝ) - 1 ≤ ∑ k ∈ Icc 1 (n / 2),
      ((∑ S ∈ Finset.univ.powersetCard k, (((edgesIn S).powersetCard (k - 1)).filter
        (fun B => B ⊆ H ∧ Disjoint H (cross S))).card : ℕ) : ℝ) := by
    intro H
    have h1 := kappa_sub_one_le H
    have h2 : ∑ k ∈ Icc 1 (n / 2), compsCard H k ≤ ∑ k ∈ Icc 1 (n / 2),
        ∑ S ∈ Finset.univ.powersetCard k, (((edgesIn S).powersetCard (k - 1)).filter
          (fun B => B ⊆ H ∧ Disjoint H (cross S))).card :=
      sum_le_sum fun k _ => compsCard_le_dom H k
    have h3 : (kappa H : ℝ) - 1 ≤ ((kappa H - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (kappa H) with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    refine h3.trans ?_
    rw [← Nat.cast_sum]
    exact_mod_cast h1.trans h2
  calc Phi ν n t - 1 = ex ν n t (fun H => (kappa H : ℝ) - 1) := by
        rw [ex_sub, ex_const]; rfl
    _ ≤ _ := ex_mono hpt
    _ = _ := by
      rw [ex_sum]
      refine sum_congr rfl fun k hk => ?_
      exact ex_domTerm t k (by have := (mem_Icc.1 hk).2; omega)

theorem ex_kappa_sub_one_le_tail (t : ℝ) :
    Phi ν n t - 1 ≤ ∑ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) *
      (1 - ν.real (Set.Iic t)) ^ (k * (n - k)) := by
  classical
  have hpt : ∀ H : Finset (KEdge n), (kappa H : ℝ) - 1 ≤ ∑ k ∈ Icc 1 (n / 2),
      ((((Finset.univ.powersetCard k).filter (fun S => Disjoint H (cross S))).card : ℕ) : ℝ) := by
    intro H
    have h1 := kappa_sub_one_le H
    have h2 : ∑ k ∈ Icc 1 (n / 2), compsCard H k ≤ ∑ k ∈ Icc 1 (n / 2),
        ((Finset.univ.powersetCard k).filter (fun S => Disjoint H (cross S))).card :=
      sum_le_sum fun k _ => compsCard_le_isolated H k
    have h3 : (kappa H : ℝ) - 1 ≤ ((kappa H - 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos (kappa H) with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub h]; simp
    refine h3.trans ?_
    rw [← Nat.cast_sum]
    exact_mod_cast h1.trans h2
  calc Phi ν n t - 1 = ex ν n t (fun H => (kappa H : ℝ) - 1) := by
        rw [ex_sub, ex_const]; rfl
    _ ≤ _ := ex_mono hpt
    _ = _ := by
      rw [ex_sum]
      exact sum_congr rfl fun k _ => ex_isolated t k

theorem kappa_le (H : Finset (KEdge n)) : kappa H ≤ n := by
  rw [kappa_eq_sum_compsCard]
  refine le_trans (sum_le_sum fun k hk => ?_) (sum_mul_compsCard_le H)
  · exact (le_refl (compsCard H k)).trans (by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [compsCard_zero]
      · exact Nat.le_mul_of_pos_left _ hk)

theorem one_le_kappa (hn : 1 ≤ n) (H : Finset (KEdge n)) : 1 ≤ kappa H := by
  rw [kappa]
  have : Nonempty (gr H).ConnectedComponent := ⟨(gr H).connectedComponentMk ⟨0, hn⟩⟩
  exact Nat.card_pos

theorem Phi_le (t : ℝ) : Phi ν n t ≤ n := by
  calc Phi ν n t ≤ ex ν n t (fun _ => (n : ℝ)) :=
        ex_mono fun H => by exact_mod_cast kappa_le H
    _ = n := ex_const t _

/-! ### Expected weight of the minimum spanning tree -/

theorem lintegral_kappa (hn : 1 ≤ n) (t : ℝ) :
    ∫⁻ w, (((kappa (below w t) - 1 : ℕ)) : ℝ≥0∞) ∂(wlaw ν n) =
      ENNReal.ofReal (Phi ν n t - 1) := by
  rw [lintegral_below t (fun H => (((kappa H - 1 : ℕ)) : ℝ≥0∞))]
  have : Phi ν n t - 1 = ∑ H, law ν n t H * ((kappa H : ℝ) - 1) := by
    simp only [mul_sub, mul_one, sum_sub_distrib, sum_law (ν := ν) (n := n) t]
    rfl
  rw [this, ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun H _ => ?_
    rw [ENNReal.ofReal_mul (law_nonneg t H), mul_comm, law, ofReal_measureReal]
    congr 1
    have := one_le_kappa hn H
    rw [show ((kappa H : ℝ) - 1) = ((kappa H - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub this, Nat.cast_one], ENNReal.ofReal_natCast]
  · intro H _
    have := one_le_kappa hn H
    exact mul_nonneg (law_nonneg t H) (by
      rw [sub_nonneg]; exact_mod_cast this)

/-- **Expected weight of the minimum spanning tree** (Tonelli):
`E[MST] = ∫_{t>0} (E κ(G_w(t)) - 1) dt`, for weights with law `ν` on `[0, ∞)`. -/
theorem lintegral_mstWeight (hn : 1 ≤ n) (hν : ν (Set.Iio 0) = 0) :
    ∫⁻ w, ENNReal.ofReal (mstWeight n w) ∂(wlaw ν n) =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Phi ν n t - 1) := by
  have hae : ∀ᵐ w ∂(wlaw ν n), ∀ e, 0 ≤ w e := by
    rw [ae_all_iff]
    intro e
    have : (wlaw ν n) ((fun w : KEdge n → ℝ => w e) ⁻¹' Set.Iio 0) = 0 :=
      Measure.pi_eval_preimage_null _ hν
    rw [ae_iff]
    exact measure_mono_null (fun w hw => by simpa [not_le] using hw) this
  rw [lintegral_congr_ae (hae.mono fun w hw => ofReal_mstWeight hn w hw)]
  have hmeas : Measurable (Function.uncurry fun (w : KEdge n → ℝ) (t : ℝ) =>
      (((kappa (below w t) - 1 : ℕ)) : ℝ≥0∞)) :=
    measurable_comp_fibres (fun p : (KEdge n → ℝ) × ℝ => below p.1 p.2)
      (fun H => measurableSet_below_eq_prod H) (fun H => (((kappa H - 1 : ℕ)) : ℝ≥0∞))
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  exact lintegral_congr fun t => lintegral_kappa hn t

end law

end FriezeZeta3
