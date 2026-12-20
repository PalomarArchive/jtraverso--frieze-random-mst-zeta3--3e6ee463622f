/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.InProb

/-!
# Corollaries and sanity checks

* `frieze_uniform_main`, `frieze_uniform_prob_main`: the uniform `[0, 1]` case, `E[MST] → ζ(3)`
  and `MST → ζ(3)` in probability.
* `riemannZeta_three_eq`: `∑ 1/k³` is Mathlib's `riemannZeta 3`.
* `mstWeight_one_eq`, `mstWeight_two_eq`: `K_1` and `K_2`.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Filter Topology Finset

theorem isEmpty_kedge_one : IsEmpty (KEdge 1) := by
  refine ⟨fun ⟨e, he⟩ => he ?_⟩
  induction e using Sym2.ind with
  | h a b => exact Sym2.mk_isDiag_iff.2 (Subsingleton.elim a b)

theorem mstWeight_one_eq (w : KEdge 1 → ℝ) : mstWeight 1 w = 0 := by
  obtain ⟨T₀, -, hm, -⟩ := exists_min_tree le_rfl w
  have : IsEmpty (KEdge 1) := isEmpty_kedge_one
  rw [hm, treeWeight_eq, Finset.eq_empty_of_isEmpty (kedges T₀), sum_empty]

theorem subsingleton_kedge_two : Subsingleton (KEdge 2) := by
  constructor
  rintro ⟨e, he⟩ ⟨e', he'⟩
  have : ∀ e e' : Sym2 (Fin 2), ¬ e.IsDiag → ¬ e'.IsDiag → e = e' := by decide
  exact Subtype.ext (this e e' he he')

theorem mstWeight_two_eq (w : KEdge 2 → ℝ) (e : KEdge 2) : mstWeight 2 w = w e := by
  obtain ⟨T₀, hT₀, hm, -⟩ := exists_min_tree (by norm_num) w
  have : Subsingleton (KEdge 2) := subsingleton_kedge_two
  have hc := card_kedges_of_isTree hT₀
  have huniv : kedges T₀ = {e} := by
    refine (eq_singleton_iff_unique_mem.2 ⟨?_, fun e' _ => Subsingleton.elim e' e⟩)
    obtain ⟨e', he'⟩ := card_pos.1 (show 0 < (kedges T₀).card by omega)
    exact Subsingleton.elim e' e ▸ he'
  rw [hm, treeWeight_eq, huniv, sum_singleton]

theorem riemannZeta_three_eq :
    riemannZeta 3 = ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3 : ℝ) : ℂ) := by
  have h := zeta_nat_eq_tsum_of_gt_one (k := 3) (by norm_num)
  push_cast at h
  rw [h]
  have hs : Summable (fun k : ℕ => 1 / (k : ℝ) ^ 3) :=
    Real.summable_one_div_nat_pow.2 (by norm_num)
  have h1 : (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) = ∑' k : ℕ, 1 / (k : ℝ) ^ 3 := by
    rw [hs.tsum_eq_zero_add]
    simp
  rw [h1, Complex.ofReal_tsum]
  push_cast
  rfl

theorem uniform_isProbabilityMeasure :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Icc]⟩

theorem uniform_nonneg : volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Iio 0) = 0 := by
  rw [Measure.restrict_apply measurableSet_Iio]
  refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := volume))
  exact absurd hx.2.1 (not_le.2 hx.1)

theorem uniform_mean : Integrable (fun x : ℝ => x) (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  continuous_id.integrableOn_Icc

theorem uniform_cdf : Tendsto (fun x : ℝ => (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Set.Iic x) / x)
      (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with x hx
    rw [measureReal_def, Measure.restrict_apply measurableSet_Iic]
    have : Set.Iic x ∩ Set.Icc 0 1 = Set.Icc 0 x := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [hx.2]⟩
    rw [this, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1.le, div_self hx.1.ne']

/-- **Frieze's theorem, uniform case**: `E[MST] → ζ(3)` for i.i.d. uniform `[0, 1]` weights. -/
theorem frieze_uniform_main :
    (∀ n, Integrable (mstWeight n)
        (Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      Tendsto (fun n => ∫ w, mstWeight n w
        ∂(Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))) atTop
        (𝓝 (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3)) := by
  have := uniform_isProbabilityMeasure
  have := frieze_mst_main uniform_nonneg uniform_mean 1 one_pos uniform_cdf
  simpa using this

/-- **Frieze's theorem (1b), uniform case**: `MST → ζ(3)` in probability. -/
theorem frieze_uniform_prob_main (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (Measure.pi fun _ : KEdge n => volume.restrict (Set.Icc (0 : ℝ) 1))
      {w | ε < |mstWeight n w - ∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3|}) atTop (𝓝 0) := by
  have := uniform_isProbabilityMeasure
  have := frieze_mst_prob_main uniform_nonneg uniform_mean 1 one_pos uniform_cdf ε hε
  simpa using this

end FriezeZeta3
