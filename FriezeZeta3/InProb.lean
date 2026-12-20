/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Conc

/-!
# Frieze's Theorem (1b): `L_n → ζ(3)/D` in probability

* `lower_tail`: `P(L_n < ζ(3)/D - δ) → 0`;
* `upper_tail`: `P(L_n > ζ(3)/D + ε) → 0`, from `E L_n → ζ(3)/D` and `L_n ≥ 0`;
* `frieze_mst_prob_main`: `P(|L_n - ζ(3)/D| > ε) → 0`.

Only the hypotheses of part (1a) are used (finite mean, `F'(0) = D > 0`); the finite variance
assumed in the paper for (1b) is not needed in this proof.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Filter Topology Finset

open scoped ENNReal

variable {n : ℕ}

theorem treeN_le_kappa (K : ℕ) (H : Finset (KEdge n)) : treeN K H ≤ kappa H := by
  unfold treeN
  have h1 : ∑ k ∈ Icc 1 K, (treeComps H k).card ≤ ∑ k ∈ Icc 1 K, compsCard H k :=
    sum_le_sum fun k _ => card_treeComps_le H k
  exact_mod_cast h1.trans (sum_compsCard_le_kappa H (Icc 1 K))

section prob

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem ex_treeN_le (t : ℝ) (K : ℕ) : ex ν n t (fun H => treeN K H) ≤ n := by
  calc ex ν n t (fun H => treeN K H) ≤ ex ν n t (fun _ => (n : ℝ)) := ex_mono fun H => treeN_le K H
    _ = n := ex_const t _

theorem tendsto_partial_Hsum {c : ℝ} (hs : Summable (fun k => hterm (k + 1) c)) :
    Tendsto (fun K => ∑ k ∈ Icc 1 K, hterm k c) atTop (𝓝 (Hsum c)) := by
  simp only [sum_Icc_one_eq (fun k => hterm k c)]
  exact hs.hasSum.tendsto_sum_nat

/-- **Lower tail.** `P(L_n < ζ(3)/D - δ) → 0`. -/
theorem lower_tail (hnonneg : ν (Set.Iio 0) = 0) (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (wlaw ν n).real
      {w | mstWeight n w < (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D - δ}) atTop (𝓝 0) := by
  set a := (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D with ha
  set σ := δ / 8 with hσdef
  have hσ : 0 < σ := by positivity
  obtain ⟨M, hM⟩ := exists_riemann (ν := ν) D hD hF hσ
  -- grid points `x i = (i+1) σ`
  set x : ℕ → ℝ := fun i => (i + 1) * σ with hx
  have hxpos : ∀ i, 0 < x i := fun i => by positivity
  -- choose `K`
  have hKlim : Tendsto (fun K => ∑ i ∈ range M, σ * ∑ k ∈ Icc 1 K, hterm k (D * x i)) atTop
      (𝓝 (∑ i ∈ range M, σ * Hsum (D * x i))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_partial_Hsum
      (tendsto_Phi_scaled (ν := ν) D hF (x i) (hxpos i)).1).const_mul σ
  obtain ⟨K, hK⟩ := (hKlim.eventually (lt_mem_nhds (show a - 3 * σ <
    ∑ i ∈ range M, σ * Hsum (D * x i) by linarith))).exists
  set η := σ / (M * σ + 1) with hηdef
  have hη : 0 < η := by positivity
  have hMη : (M : ℝ) * σ * η ≤ σ := by
    rw [hηdef, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [hσ]
  -- expected counts at the thresholds `x i / n`
  set c : ℕ → ℕ → ℝ := fun i n => ex ν n (x i / n) (fun H => treeN K H) with hcdef
  have hclim : ∀ i, Tendsto (fun n : ℕ => c i n / n) atTop
      (𝓝 (∑ k ∈ Icc 1 K, hterm k (D * x i))) := by
    intro i
    have hpc := (tendsto_Phi_scaled (ν := ν) D hF (x i) (hxpos i)).2.2
    have := tendsto_finsetSum (Icc 1 K) fun k hk =>
      tendsto_lowT (p := fun n : ℕ => ν.real (Set.Iic (x i / n)))
        (fun n => measureReal_nonneg) hpc (mem_Icc.1 hk).1
    refine this.congr fun n => ?_
    simp only [hcdef, ex_treeN, sum_div]
  have hsumlim : Tendsto (fun n : ℕ => σ * ∑ i ∈ range M, c i n / n) atTop
      (𝓝 (σ * ∑ i ∈ range M, ∑ k ∈ Icc 1 K, hterm k (D * x i))) :=
    (tendsto_finsetSum _ fun i _ => hclim i).const_mul σ
  have hKlt : a - 3 * σ < σ * ∑ i ∈ range M, ∑ k ∈ Icc 1 K, hterm k (D * x i) := by
    rw [mul_sum]; exact hK
  -- Chebyshev bounds
  set B : ℕ → ℕ → ℝ := fun i n =>
    (c i n + (K : ℝ) ^ 2 * ν.real (Set.Iic (x i / n)) * (n : ℝ) ^ 2) / (η * n) ^ 2 with hB
  have hBlim : ∀ i, Tendsto (fun n => B i n) atTop (𝓝 0) := by
    intro i
    have hpc := (tendsto_Phi_scaled (ν := ν) D hF (x i) (hxpos i)).2.2
    have h0 : Tendsto (fun n : ℕ => 1 / (η ^ 2 * n)) atTop (𝓝 0) := by
      have := tendsto_const_div_atTop_nhds_zero_nat (1 / η ^ 2)
      refine this.congr fun n => ?_
      field_simp
    have h1 := ((hclim i).add ((tendsto_const_nhds (x := (K : ℝ) ^ 2)).mul hpc)).mul h0
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    simp only [hB]
    field_simp
  have hBsum : Tendsto (fun n => ∑ i ∈ range M, B i n) atTop (𝓝 0) := by
    have := tendsto_finsetSum (range M) fun i _ => hBlim i
    simpa using this
  -- eventually, the event `L_n < a - δ` is covered by the bad events
  have hnull : ∀ n, (wlaw ν n) {w | ¬ ∀ e, 0 ≤ w e} = 0 := fun n =>
    ae_iff.1 (ae_nonneg_weights (n := n) hnonneg)
  refine squeeze_zero' (Eventually.of_forall fun n => measureReal_nonneg) ?_ hBsum
  filter_upwards [eventually_ge_atTop 1, hsumlim.eventually (lt_mem_nhds (show a - 4 * σ <
      σ * ∑ i ∈ range M, ∑ k ∈ Icc 1 K, hterm k (D * x i) by linarith)),
    (tendsto_const_div_atTop_nhds_zero_nat ((M : ℝ) * σ)).eventually (gt_mem_nhds hσ)]
    with n hn hcn hMn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsub : {w | mstWeight n w < a - δ} ⊆
      {w : KEdge n → ℝ | ¬ ∀ e, 0 ≤ w e} ∪ ⋃ i ∈ range M,
        {w | treeN K (below w (x i / n)) ≤ c i n - η * n} := by
    intro w hw
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists,
      not_le] at hcon
    obtain ⟨hw0, hgood⟩ := hcon
    have hR := mst_ge_riemann hn w (not_not.1 hw0) (σ / n) (by positivity) M
    have hstep : ∀ i ∈ range M, σ / n * (c i n - η * n - 1) ≤
        σ / n * ((kappa (below w ((i + 1) * (σ / n))) : ℝ) - 1) := by
      intro i hi
      have h1 := (hgood i hi).le
      have h2 := treeN_le_kappa K (below w (x i / n))
      have h3 : x i / n = (i + 1) * (σ / n) := by simp only [hx]; ring
      rw [h3] at h1 h2
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    have hsum := (sum_le_sum hstep).trans hR
    have hcalc : ∑ i ∈ range M, σ / n * (c i n - η * n - 1) =
        σ * ∑ i ∈ range M, c i n / n - M * σ * η - M * σ / n := by
      have hn0 : (n : ℝ) ≠ 0 := hn'.ne'
      rw [sum_congr rfl fun i _ => (show σ / n * (c i n - η * n - 1) =
        σ * (c i n / n) - σ * η - σ / n by field_simp)]
      rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul,
        nsmul_eq_mul, mul_sum]
      ring
    rw [hcalc] at hsum
    simp only [Set.mem_ofPred_eq] at hw
    have : a - 6 * σ < mstWeight n w := by linarith
    have h6 : a - δ ≤ a - 6 * σ := by rw [hσdef]; linarith
    linarith
  calc (wlaw ν n).real {w | mstWeight n w < a - δ}
      ≤ (wlaw ν n).real ({w : KEdge n → ℝ | ¬ ∀ e, 0 ≤ w e} ∪ ⋃ i ∈ range M,
          {w | treeN K (below w (x i / n)) ≤ c i n - η * n}) := measureReal_mono hsub
    _ ≤ (wlaw ν n).real {w : KEdge n → ℝ | ¬ ∀ e, 0 ≤ w e} + (wlaw ν n).real (⋃ i ∈ range M,
          {w | treeN K (below w (x i / n)) ≤ c i n - η * n}) := measureReal_union_le _ _
    _ ≤ 0 + ∑ i ∈ range M, (wlaw ν n).real
          {w | treeN K (below w (x i / n)) ≤ c i n - η * n} := by
        refine add_le_add (le_of_eq ?_) (measureReal_biUnion_finset_le _ _)
        rw [measureReal_def, hnull n, ENNReal.toReal_zero]
    _ ≤ ∑ i ∈ range M, B i n := by
        rw [zero_add]
        refine sum_le_sum fun i _ => ?_
        exact prob_treeN_le (x i / n) K (by positivity)

/-- **Upper tail**, from the convergence of the expectation. -/
theorem upper_tail (hnonneg : ν (Set.Iio 0) = 0) (hmean : Integrable (fun x : ℝ => x) ν)
    (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (wlaw ν n).real
      {w | (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D + ε < mstWeight n w}) atTop (𝓝 0) := by
  set a := (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D with ha
  obtain ⟨hint, hexp⟩ := frieze_mst_main hnonneg hmean D hD hF
  have hnn : ∀ n, 0 ≤ᵐ[wlaw ν n] mstWeight n :=
    fun n => (ae_nonneg_weights hnonneg).mono fun w hw => mstWeight_nonneg w hw
  -- `(ε + δ) P(L > a + ε) ≤ E L - (a - δ) (1 - P(L < a - δ))`
  have hkey : ∀ δ : ℝ, 0 < δ → ∀ n, (ε + δ) * (wlaw ν n).real {w | a + ε < mstWeight n w} ≤
      ∫ w, mstWeight n w ∂(wlaw ν n) - (a - δ) * (1 - (wlaw ν n).real {w | mstWeight n w < a - δ}) := by
    intro δ hδ n
    have hm1 : MeasurableSet {w : KEdge n → ℝ | a - δ ≤ mstWeight n w} :=
      measurableSet_le measurable_const (measurable_mstWeight n)
    have hm2 : MeasurableSet {w : KEdge n → ℝ | a + ε < mstWeight n w} :=
      measurableSet_lt measurable_const (measurable_mstWeight n)
    have hpt : (fun w => {w | a - δ ≤ mstWeight n w}.indicator (fun _ => a - δ) w +
        {w | a + ε < mstWeight n w}.indicator (fun _ => ε + δ) w) ≤ᵐ[wlaw ν n] mstWeight n := by
      filter_upwards [hnn n] with w hw
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      have hw' : 0 ≤ mstWeight n w := hw
      split_ifs with h1 h2 h2 <;> linarith
    have hI := integral_mono_ae (((integrable_const _).indicator hm1).add
      ((integrable_const _).indicator hm2)) (hint n) hpt
    rw [integral_add ((integrable_const _).indicator hm1) ((integrable_const _).indicator hm2),
      integral_indicator_const _ hm1, integral_indicator_const _ hm2, smul_eq_mul,
      smul_eq_mul] at hI
    have hcompl : (wlaw ν n).real {w | a - δ ≤ mstWeight n w} =
        1 - (wlaw ν n).real {w | mstWeight n w < a - δ} := by
      have : {w : KEdge n → ℝ | a - δ ≤ mstWeight n w} =
          {w : KEdge n → ℝ | mstWeight n w < a - δ}ᶜ := by
        ext w; simp
      rw [this, probReal_compl_eq_one_sub (measurableSet_lt (measurable_mstWeight n)
        measurable_const)]
    rw [hcompl] at hI
    have : (wlaw ν n).real {w | a + ε < mstWeight n w} * (ε + δ) =
        (ε + δ) * (wlaw ν n).real {w | a + ε < mstWeight n w} := mul_comm _ _
    linarith
  rw [tendsto_order]
  refine ⟨fun b hb => Eventually.of_forall fun n => lt_of_lt_of_le hb measureReal_nonneg,
    fun b hb => ?_⟩
  set δ := b * ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hlow := lower_tail (ν := ν) hnonneg D hD hF hδ
  have hR : Tendsto (fun n => (∫ w, mstWeight n w ∂(wlaw ν n) -
      (a - δ) * (1 - (wlaw ν n).real {w | mstWeight n w < a - δ})) / (ε + δ)) atTop
      (𝓝 ((a - (a - δ) * (1 - 0)) / (ε + δ))) :=
    (hexp.sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hlow))).div_const _
  have hlt : (a - (a - δ) * (1 - 0)) / (ε + δ) < b := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  filter_upwards [hR.eventually (gt_mem_nhds hlt)] with n hn
  refine lt_of_le_of_lt ?_ hn
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact hkey δ hδ n

/-- **Frieze's Theorem (1b).** `L_n → ζ(3)/D` in probability. -/
theorem frieze_mst_prob_main (hnonneg : ν (Set.Iio 0) = 0) (hmean : Integrable (fun x : ℝ => x) ν)
    (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : KEdge n => ν)
      {w | ε < |mstWeight n w - (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D|}) atTop (𝓝 0) := by
  set a := (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D with ha
  have hreal : Tendsto (fun n => (wlaw ν n).real {w | ε < |mstWeight n w - a|}) atTop (𝓝 0) := by
    have h := (lower_tail (ν := ν) hnonneg D hD hF hε).add (upper_tail hnonneg hmean D hD hF hε)
    rw [add_zero] at h
    refine squeeze_zero (fun n => measureReal_nonneg) (fun n => ?_) h
    refine (measureReal_mono fun w hw => ?_).trans (measureReal_union_le _ _)
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hw ⊢
    rcases lt_abs.1 hw with h1 | h1
    · right; linarith
    · left; linarith
  have := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at this
  refine this.congr fun n => ?_
  exact ofReal_measureReal

end prob

end FriezeZeta3
