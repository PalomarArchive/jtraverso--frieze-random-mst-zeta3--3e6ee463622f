/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Prob
public import FriezeZeta3.Bounds

/-!
# Frieze's theorem: `E[MST] → ζ(3)/D`

A. M. Frieze, *On the value of a random minimum spanning tree problem*, Discrete Appl. Math. 10
(1985) 47–56, Theorem (1a).

If the edges of `K_n` get i.i.d. nonnegative weights with law `ν`, finite mean and
`ν(-∞, x] / x → D > 0` as `x ↓ 0`, then the expected weight of the minimum spanning tree tends to
`ζ(3)/D` (`frieze_mst`).

Proof: `E[MST] = ∫_{t>0} (E κ(G_w(t)) - 1) dt` (`lintegral_mstWeight`); split at a small `h`. On
`(0, h]`, substitute `t = x/n` and apply dominated convergence (`tendsto_Phi`, `dom_bound`), with
limit `∫_0^∞ H(Dx) dx = ζ(3)/D` (`lintegral_Hsum`). On `(h, ∞)` the integrand is at most
`(1 - F(t)) ε_n` with `ε_n → 0` (`tail_le`, `tendsto_eps`), and `∫ (1 - F) = E[X] < ∞`.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Filter Topology Finset

open scoped ENNReal

variable {n : ℕ}

theorem measurable_mstWeight (n : ℕ) : Measurable (mstWeight n) := by
  unfold mstWeight
  refine Measurable.iInf fun T => ?_
  rw [show (fun w : KEdge n → ℝ => treeWeight w T.1) = fun w => ∑ e ∈ kedges T.1, w e from rfl]
  exact Finset.measurable_sum _ fun e _ => measurable_pi_apply e

theorem mstWeight_zero (w : KEdge 0 → ℝ) : mstWeight 0 w = 0 := by
  have : IsEmpty {T : SimpleGraph (Fin 0) // T.IsTree} :=
    ⟨fun T => by have := T.2.connected.nonempty; exact (not_nonempty_iff.2 inferInstance) this⟩
  simp [mstWeight]

section main

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem ae_nonneg_weights (hν : ν (Set.Iio 0) = 0) : ∀ᵐ w ∂(wlaw ν n), ∀ e, 0 ≤ w e := by
  rw [ae_all_iff]
  intro e
  have : (wlaw ν n) ((fun w : KEdge n → ℝ => w e) ⁻¹' Set.Iio 0) = 0 :=
    Measure.pi_eval_preimage_null _ hν
  rw [ae_iff]
  exact measure_mono_null (fun w hw => by simpa [not_le] using hw) this

theorem cdf_nonneg (t : ℝ) : 0 ≤ ν.real (Set.Iic t) := measureReal_nonneg

theorem cdf_le_one (t : ℝ) : ν.real (Set.Iic t) ≤ 1 := by
  rw [← probReal_univ (μ := ν)]
  exact measureReal_mono (Set.subset_univ _)

theorem cdf_mono {s t : ℝ} (h : s ≤ t) : ν.real (Set.Iic s) ≤ ν.real (Set.Iic t) :=
  measureReal_mono (Set.Iic_subset_Iic.2 h)

theorem measurable_ofReal_Phi (hn : 1 ≤ n) :
    Measurable fun t => ENNReal.ofReal (Phi ν n t - 1) := by
  have hmeas : Measurable (fun p : (KEdge n → ℝ) × ℝ =>
      (((kappa (below p.1 p.2) - 1 : ℕ)) : ℝ≥0∞)) :=
    measurable_comp_fibres (fun p : (KEdge n → ℝ) × ℝ => below p.1 p.2)
      (fun H => measurableSet_below_eq_prod H) (fun H => (((kappa H - 1 : ℕ)) : ℝ≥0∞))
  have h := hmeas.lintegral_prod_left' (μ := wlaw ν n)
  have heq : (fun t => ENNReal.ofReal (Phi ν n t - 1)) =
      fun t => ∫⁻ w, (((kappa (below w t) - 1 : ℕ)) : ℝ≥0∞) ∂(wlaw ν n) :=
    funext fun t => (lintegral_kappa hn t).symm
  rw [heq]
  exact h

/-- Change of variables `t = x / n`. -/
theorem lintegral_Ioc_eq (hn : 1 ≤ n) (h : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t in Set.Ioc 0 h, f t =
      ∫⁻ x, (Set.Ioc 0 h).indicator f (x / n) * ENNReal.ofReal (1 / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg : Measurable ((Set.Ioc 0 h).indicator f) := hf.indicator measurableSet_Ioc
  rw [← lintegral_indicator measurableSet_Ioc, lintegral_mul_const' _
    (fun x => (Set.Ioc 0 h).indicator f (x / n)) ENNReal.ofReal_ne_top]
  have hmap : Measure.map (fun x : ℝ => (1 / (n : ℝ)) * x) volume =
      ENNReal.ofReal |(1 / (n : ℝ))⁻¹| • volume := Real.map_volume_mul_left (by positivity)
  have h2 : ∫⁻ x, (Set.Ioc 0 h).indicator f (x / n) =
      ∫⁻ t, (Set.Ioc 0 h).indicator f t ∂(Measure.map (fun x : ℝ => (1 / (n : ℝ)) * x) volume) := by
    rw [lintegral_map hg (measurable_const_mul _)]
    congr 1
    funext x
    congr 1
    ring
  rw [h2, hmap, lintegral_smul_measure]
  rw [one_div, inv_inv, abs_of_pos hn', mul_comm, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hn'.ne', ENNReal.ofReal_one, one_mul]

/-- **Frieze's theorem (1985), (1a).** -/
theorem frieze_mst_main (hnonneg : ν (Set.Iio 0) = 0) (hmean : Integrable (fun x : ℝ => x) ν)
    (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) :
    (∀ n, Integrable (mstWeight n) (Measure.pi fun _ : KEdge n => ν)) ∧
      Tendsto (fun n => ∫ w, mstWeight n w ∂(Measure.pi fun _ : KEdge n => ν)) atTop
        (𝓝 ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D)) := by
  set F : ℝ → ℝ := fun t => ν.real (Set.Iic t) with hFdef
  set Z := (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D with hZ
  -- the region where `F t ≥ D t / 2`
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hF.eventually (lt_mem_nhds (half_lt_self hD)))
  set h := min (ε / 2) (1 / D) with hh
  have hε' : (0 : ℝ) < ε := hε
  have hh0 : 0 < h := lt_min (by linarith) (by positivity)
  have hhε : h < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hhD : h ≤ 1 / D := min_le_right _ _
  have hlowF : ∀ t, 0 < t → t ≤ h → D / 2 * t ≤ F t := by
    intro t ht0 hth
    have := hεsub ⟨ht0, lt_of_le_of_lt hth hhε⟩
    simp only [Set.mem_ofPred_eq] at this
    rw [lt_div_iff₀ ht0] at this
    exact this.le
  set q₀ := 1 - D * h / 2 with hq₀
  have hq₀1 : q₀ < 1 := by have := mul_pos hD hh0; linarith
  have hq₀2 : 1 / 2 ≤ q₀ := by
    have : D * h ≤ 1 := by
      calc D * h ≤ D * (1 / D) := mul_le_mul_of_nonneg_left hhD hD.le
        _ = 1 := by field_simp
    linarith
  -- the finite mean
  have hM : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - F t) ≠ ∞ := by
    have hlc := lintegral_eq_lintegral_meas_lt ν (f := fun x : ℝ => x)
      (by
        rw [EventuallyLE, ae_iff]
        refine measure_mono_null (fun a ha => ?_) hnonneg
        simpa [not_le] using ha) aemeasurable_id
    have heq : ∀ t, ENNReal.ofReal (1 - F t) = ν {a : ℝ | t < a} := by
      intro t
      rw [show {a : ℝ | t < a} = Set.Ioi t from rfl, ← Set.compl_Iic,
        prob_compl_eq_one_sub measurableSet_Iic, hFdef]
      simp only
      rw [ENNReal.ofReal_sub _ (measureReal_nonneg), ENNReal.ofReal_one, ofReal_measureReal]
    simp_rw [heq]
    rw [← hlc]
    exact hmean.lintegral_lt_top.ne
  -- pointwise limit and summability
  have hpt : ∀ x : ℝ, 0 < x → Summable (fun k => hterm (k + 1) (D * x)) ∧
      Tendsto (fun n : ℕ => (Phi ν n (x / n) - 1) / n) atTop (𝓝 (Hsum (D * x))) := by
    intro x hx
    refine tendsto_Phi (fun n => Phi ν n (x / n)) (fun n => F (x / n)) (D * x)
      (fun n => cdf_nonneg _) ?_ (fun n K => ex_kappa_ge _ K) (fun n K => ex_kappa_le _ K)
      (fun n => Phi_le _)
    have h1 : Tendsto (fun n : ℕ => x / n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat x, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      exact div_pos hx this
    have h2 := (hF.comp h1).const_mul x
    rw [mul_comm x D] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    simp only [Function.comp, hFdef]
    field_simp
  -- dominated convergence on `(0, h]`
  set G : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    (Set.Ioc 0 h).indicator (fun t => ENNReal.ofReal (Phi ν n t - 1)) (x / n) *
      ENNReal.ofReal (1 / n) with hG
  set bound : ℝ → ℝ≥0∞ := (Set.Ioi 0).indicator fun x => ENNReal.ofReal (Real.exp (12 - D * x / 4))
    with hbound
  have hbound_fin : ∫⁻ x, bound x ≠ ∞ := by
    rw [hbound, lintegral_indicator measurableSet_Ioi]
    have hint : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp 12 * Real.exp (-(D / 4) * x))
        (Set.Ioi 0) := (exp_neg_integrableOn_Ioi 0 (by positivity)).const_mul _
    have := hint.lintegral_lt_top
    refine ne_of_lt (lt_of_le_of_lt (le_of_eq ?_) this)
    refine lintegral_congr fun x => ?_
    rw [← Real.exp_add]
    congr 2
    ring
  have hG_le : ∀ n, ∀ x, G n x ≤ bound x := by
    intro n x
    simp only [hG, hbound]
    by_cases hx : x / n ∈ Set.Ioc 0 h
    · rw [Set.indicator_of_mem hx]
      have hn : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp at hx
        · exact hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have hx0 : 0 < x := by
        have := hx.1
        rwa [div_pos_iff_of_pos_right hn'] at this
      rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx0)]
      rw [← ENNReal.ofReal_mul' (by positivity), ← div_eq_mul_one_div]
      refine ENNReal.ofReal_le_ofReal ?_
      refine dom_bound hn (cdf_nonneg _) (cdf_le_one _) ?_ (Phi_le _)
        (ex_kappa_sub_one_le_dom _)
      have := hlowF (x / n) hx.1 hx.2
      have h3 : (n : ℝ) * (D / 2 * (x / n)) = D * x / 2 := by field_simp
      calc D * x / 2 = (n : ℝ) * (D / 2 * (x / n)) := h3.symm
        _ ≤ n * ν.real (Set.Iic (x / n)) := mul_le_mul_of_nonneg_left this hn'.le
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact zero_le
  have hG_meas : ∀ n, Measurable (G n) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hG, Nat.cast_zero, div_zero, ENNReal.ofReal_zero, mul_zero]
      exact measurable_const
    · exact (((measurable_ofReal_Phi hn).indicator measurableSet_Ioc).comp
        (measurable_id.div_const _)).mul measurable_const
  have hG_lim : ∀ x, Tendsto (fun n => G n x) atTop
      (𝓝 ((Set.Ioi 0).indicator (fun x => ENNReal.ofReal (Hsum (D * x))) x)) := by
    intro x
    by_cases hx : 0 < x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ioi (0 : ℝ) from hx)]
      refine (ENNReal.tendsto_ofReal (hpt x hx).2).congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (x / h)
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hn1 : 1 ≤ n := le_of_max_le_right hn
      have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
      have hxn : x / n ∈ Set.Ioc 0 h := by
        refine ⟨div_pos hx hn', ?_⟩
        rw [div_le_iff₀ hn']
        have : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
        rw [div_le_iff₀ hh0] at hN
        nlinarith
      simp only [hG]
      rw [Set.indicator_of_mem hxn, ← ENNReal.ofReal_mul' (by positivity), ← div_eq_mul_one_div]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ioi (0 : ℝ) from hx)]
      refine tendsto_const_nhds.congr fun n => ?_
      simp only [hG]
      rw [Set.indicator_of_notMem, zero_mul]
      intro hmem
      have h1 := hmem.1
      have : x / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) (Nat.cast_nonneg n)
      linarith
  have hA : Tendsto (fun n => ∫⁻ x, G n x) atTop (𝓝 (ENNReal.ofReal Z)) := by
    have := tendsto_lintegral_of_dominated_convergence bound hG_meas
      (fun n => Eventually.of_forall (hG_le n)) hbound_fin (Eventually.of_forall hG_lim)
    rwa [lintegral_indicator measurableSet_Ioi, lintegral_Hsum hD (fun x hx => (hpt x hx).1)]
      at this
  -- the tail `(h, ∞)`
  set M := ∫⁻ t in Set.Ioi h, ENNReal.ofReal (1 - F t) with hMdef
  have hMfin : M ≠ ∞ := by
    refine ne_top_of_le_ne_top hM ?_
    exact lintegral_mono_set (Set.Ioi_subset_Ioi hh0.le)
  have hB_le : ∀ n, ∫⁻ t in Set.Ioi h, ENNReal.ofReal (Phi ν n t - 1) ≤
      ENNReal.ofReal (eps n q₀) * M := by
    intro n
    rw [hMdef, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have hFt : D * h / 2 ≤ F t := by
      have := hlowF h hh0 le_rfl
      calc D * h / 2 = D / 2 * h := by ring
        _ ≤ F h := this
        _ ≤ F t := cdf_mono (le_of_lt ht)
    rw [← ENNReal.ofReal_mul (eps_nonneg n (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := ex_kappa_sub_one_le_tail (ν := ν) (n := n) t
    have h2 := tail_le n (q := 1 - F t) (q₀ := q₀) (by linarith [cdf_le_one (ν := ν) t])
      (by rw [hq₀]; linarith)
    calc Phi ν n t - 1 ≤ (1 - F t) * eps n q₀ := h1.trans h2
      _ = eps n q₀ * (1 - F t) := mul_comm _ _
  have hB : Tendsto (fun n => ∫⁻ t in Set.Ioi h, ENNReal.ofReal (Phi ν n t - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ENNReal.ofReal (eps n q₀) * M) atTop (𝓝 (0 * M)) := by
      refine ENNReal.Tendsto.mul_const ?_ (Or.inr hMfin)
      have := ENNReal.tendsto_ofReal (tendsto_eps hq₀2 hq₀1)
      rwa [ENNReal.ofReal_zero] at this
    rw [zero_mul] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => zero_le) hB_le
  -- the expected weight
  have hE : ∀ n, 1 ≤ n → ∫⁻ w, ENNReal.ofReal (mstWeight n w) ∂(wlaw ν n) =
      (∫⁻ x, G n x) + ∫⁻ t in Set.Ioi h, ENNReal.ofReal (Phi ν n t - 1) := by
    intro n hn
    rw [lintegral_mstWeight hn hnonneg, ← Set.Ioc_union_Ioi_eq_Ioi hh0.le,
      lintegral_union measurableSet_Ioi (Set.disjoint_left.2 fun x hx hx' =>
        absurd hx.2 (not_le.2 hx'))]
    rw [lintegral_Ioc_eq hn h _ (measurable_ofReal_Phi hn)]
  have hEfin : ∀ n, ∫⁻ w, ENNReal.ofReal (mstWeight n w) ∂(wlaw ν n) ≠ ∞ := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [mstWeight_zero]
    · rw [hE n hn]
      refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
      · exact ne_top_of_le_ne_top hbound_fin (lintegral_mono (hG_le n))
      · exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMfin) (hB_le n)
  have hnn : ∀ n, 0 ≤ᵐ[wlaw ν n] mstWeight n :=
    fun n => (ae_nonneg_weights hnonneg).mono fun w hw => mstWeight_nonneg w hw
  refine ⟨fun n => ?_, ?_⟩
  · refine ⟨(measurable_mstWeight n).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (hnn n)]
    exact lt_of_le_of_ne le_top (hEfin n)
  · have hlim : Tendsto (fun n => ∫⁻ w, ENNReal.ofReal (mstWeight n w) ∂(wlaw ν n)) atTop
        (𝓝 (ENNReal.ofReal Z + 0)) := by
      refine (hA.add hB).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (hE n hn).symm
    rw [add_zero] at hlim
    have := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hlim
    have hZ0 : 0 ≤ Z := by
      rw [hZ]
      refine div_nonneg (tsum_nonneg fun k => by positivity) hD.le
    rw [ENNReal.toReal_ofReal hZ0] at this
    refine this.congr fun n => ?_
    simp only [Function.comp]
    rw [integral_eq_lintegral_of_nonneg_ae (hnn n)
      (measurable_mstWeight n).aestronglyMeasurable]

end main

end FriezeZeta3
