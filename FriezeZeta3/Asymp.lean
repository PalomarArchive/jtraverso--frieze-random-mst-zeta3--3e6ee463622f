/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Asymptotics of the number of components of `G(n, p)` with `n p → c`

* `tendsto_Phi`: if `Φ n` is squeezed between the expected number of tree components of size
  `≤ K` and that number plus the expected number of dense small sets plus `n / (K + 1)` (for every
  `K`), and `n p n → c`, then `(Φ n - 1) / n → H(c) = ∑_{k ≥ 1} k^(k-2) c^(k-1) e^(-kc) / k!`.
* `lintegral_Hsum`: `∫_0^∞ H(D x) dx = ζ(3) / D`.
-/

@[expose] public section

namespace FriezeZeta3

open Filter Topology Finset Real MeasureTheory

open scoped ENNReal

/-- Expected number of tree components of size `k` in `G(n, p)`:
`C(n,k) k^(k-2) p^(k-1) (1-p)^(C(k,2) + k(n-k) - (k-1))`. -/
noncomputable def lowT (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * (k : ℝ) ^ (k - 2) * p ^ (k - 1) *
    (1 - p) ^ (k.choose 2 + k * (n - k) - (k - 1))

/-- Expected number of `k`-sets spanning at least `k` edges (union bound). -/
noncomputable def denseT (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * ((k.choose 2).choose k : ℝ) * p ^ k

/-- The limit density of tree components of size `k`: `k^(k-2) c^(k-1) e^(-kc) / k!`. -/
noncomputable def hterm (k : ℕ) (c : ℝ) : ℝ :=
  (k : ℝ) ^ (k - 2) * c ^ (k - 1) * Real.exp (-(k * c)) / (k.factorial : ℝ)

/-- `H(c) = ∑_{k ≥ 1} k^(k-2) c^(k-1) e^(-kc) / k!`. -/
noncomputable def Hsum (c : ℝ) : ℝ := ∑' k : ℕ, hterm (k + 1) c

theorem hterm_nonneg (k : ℕ) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ hterm k c := by
  unfold hterm; positivity

theorem sum_Icc_one_eq (g : ℕ → ℝ) (K : ℕ) :
    ∑ k ∈ Icc 1 K, g k = ∑ i ∈ range K, g (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp [add_comm]

/-! ### Elementary limits -/

theorem tendsto_choose_div_pow (k : ℕ) :
    Tendsto (fun n : ℕ => (n.choose k : ℝ) / (n : ℝ) ^ k) atTop (𝓝 (1 / k.factorial)) := by
  have h1 : ∀ᶠ n : ℕ in atTop, (1 / (k.factorial : ℝ)) * ∏ i ∈ range k, (1 - (i : ℝ) / n) =
      (n.choose k : ℝ) / (n : ℝ) ^ k := by
    filter_upwards [eventually_ge_atTop (k + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      positivity
    have hd : (n.descFactorial k : ℝ) = (k.factorial : ℝ) * n.choose k := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n k
    have hp : (n.descFactorial k : ℝ) = ∏ i ∈ range k, ((n : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine prod_congr rfl fun i hi => ?_
      rw [Nat.cast_sub (by have := mem_range.1 hi; omega)]
    rw [show ∏ i ∈ range k, (1 - (i : ℝ) / n) = ∏ i ∈ range k, (((n : ℝ) - i) / n) from
      prod_congr rfl fun i _ => by field_simp, prod_div_distrib, prod_const, card_range, ← hp, hd]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have h2 : Tendsto (fun n : ℕ => ∏ i ∈ range k, (1 - (i : ℝ) / n)) atTop
      (𝓝 (∏ i ∈ range k, (1 - (0 : ℝ)))) :=
    tendsto_finsetProd _ fun i _ =>
      tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ))
  simp only [sub_zero, prod_const_one] at h2
  have := (tendsto_const_nhds (x := (1 / (k.factorial : ℝ)))).mul h2
  rw [mul_one] at this
  exact this.congr' h1

theorem tendsto_p_zero {p : ℕ → ℝ} {c : ℝ} (hc : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) :
    Tendsto p atTop (𝓝 0) := by
  have h := hc.mul (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  field_simp

/-- `(1 - p n) ^ m n → e^(-k c)` when `n p n → c` and `k n - a ≤ m n ≤ k n`. -/
theorem tendsto_one_sub_pow {p : ℕ → ℝ} {c : ℝ} (hp : ∀ n, 0 ≤ p n)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (k a : ℕ) (m : ℕ → ℕ)
    (hm : ∀ᶠ n in atTop, m n ≤ k * n ∧ k * n ≤ m n + a) :
    Tendsto (fun n => (1 - p n) ^ m n) atTop (𝓝 (Real.exp (-(k * c)))) := by
  have hp0 := tendsto_p_zero hc
  have hsmall : ∀ᶠ n in atTop, p n < 1 / 2 := hp0.eventually (gt_mem_nhds (by norm_num))
  -- upper bound
  have hup : Tendsto (fun n : ℕ => Real.exp (-(k * ((n : ℝ) * p n) - a * p n))) atTop
      (𝓝 (Real.exp (-(k * c)))) := by
    have : Tendsto (fun n : ℕ => -(k * ((n : ℝ) * p n) - a * p n)) atTop
        (𝓝 (-(k * c - a * 0))) := by
      exact ((tendsto_const_nhds.mul hc).sub (tendsto_const_nhds.mul hp0)).neg
    rw [mul_zero, sub_zero] at this
    exact (Real.continuous_exp.tendsto _).comp this
  -- lower bound
  have hlow : Tendsto (fun n : ℕ => Real.exp (-(k * ((n : ℝ) * p n) / (1 - p n)))) atTop
      (𝓝 (Real.exp (-(k * c)))) := by
    have : Tendsto (fun n : ℕ => -(k * ((n : ℝ) * p n) / (1 - p n))) atTop
        (𝓝 (-(k * c / (1 - 0)))) := by
      exact ((tendsto_const_nhds.mul hc).div (tendsto_const_nhds.sub hp0) (by norm_num)).neg
    rw [sub_zero, div_one] at this
    exact (Real.continuous_exp.tendsto _).comp this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hm, hsmall] with n hmn hpn
    have hp1 : 0 < 1 - p n := by linarith
    have h1 : Real.exp (-(p n / (1 - p n))) ≤ 1 - p n := by
      have := Real.add_one_le_exp (p n / (1 - p n))
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos _) hp1]
      calc (1 - p n)⁻¹ = p n / (1 - p n) + 1 := by field_simp; ring
        _ ≤ _ := this
    calc Real.exp (-(k * ((n : ℝ) * p n) / (1 - p n)))
        = Real.exp (-(p n / (1 - p n))) ^ (k * n) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 - p n) ^ (k * n) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
      _ ≤ (1 - p n) ^ m n := pow_le_pow_of_le_one hp1.le (by linarith [hp n]) hmn.1
  · filter_upwards [hm, hsmall] with n hmn hpn
    have hp1 : 0 ≤ 1 - p n := by linarith
    calc (1 - p n) ^ m n ≤ Real.exp (-p n) ^ m n :=
          pow_le_pow_left₀ hp1 (by linarith [Real.add_one_le_exp (-p n)]) _
      _ = Real.exp (-(p n * m n)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp (-(k * ((n : ℝ) * p n) - a * p n)) := by
          apply Real.exp_le_exp.2
          have : ((k * n : ℕ) : ℝ) ≤ (m n : ℝ) + a := by exact_mod_cast hmn.2
          push_cast at this
          nlinarith [hp n]

theorem m_bounds (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ n : ℕ in atTop, k.choose 2 + k * (n - k) - (k - 1) ≤ k * n ∧
      k * n ≤ k.choose 2 + k * (n - k) - (k - 1) + (k * k + k) := by
  filter_upwards [eventually_ge_atTop k] with n hn
  have h1 : k * (n - k) + k * k = k * n := by
    rw [← mul_add, Nat.sub_add_cancel hn]
  have h2 : k.choose 2 ≤ k * k := by
    have := Nat.choose_le_pow k 2
    rwa [sq] at this
  omega

/-- The expected number of tree components of size `k`, divided by `n`, tends to
`k^(k-2) c^(k-1) e^(-kc) / k!`. -/
theorem tendsto_lowT {p : ℕ → ℝ} {c : ℝ} (hp : ∀ n, 0 ≤ p n)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => lowT n k (p n) / n) atTop (𝓝 (hterm k c)) := by
  have hE := tendsto_one_sub_pow hp hc k (k * k + k)
    (fun n => k.choose 2 + k * (n - k) - (k - 1)) (m_bounds k hk)
  have h := (((tendsto_const_nhds (x := ((k : ℝ) ^ (k - 2)))).mul
    (tendsto_choose_div_pow k)).mul (hc.pow (k - 1))).mul hE
  have heq : (k : ℝ) ^ (k - 2) * (1 / k.factorial) * c ^ (k - 1) * Real.exp (-(k * c)) =
      hterm k c := by
    unfold hterm; ring
  rw [heq] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [lowT, Nat.add_sub_cancel, mul_pow, pow_succ]
  field_simp

theorem tendsto_denseT {p : ℕ → ℝ} {c : ℝ}
    (hc : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun n : ℕ => denseT n k (p n) / n) atTop (𝓝 0) := by
  have h := (((tendsto_choose_div_pow k).mul
    (tendsto_const_nhds (x := (((k.choose 2).choose k : ℕ) : ℝ)))).mul (hc.pow k)).mul
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  simp only [denseT, mul_pow]
  field_simp

/-! ### The number of components divided by `n` -/

/-- **Pointwise limit.** If `Φ n` is bounded below by the expected number of tree components of
size `≤ K`, above by that number plus the dense-set term plus `n/(K+1)` (for every `K`), `Φ n ≤ n`,
and `n p n → c`, then `(Φ n - 1)/n → H(c)`. -/
theorem tendsto_Phi (Φ p : ℕ → ℝ) (c : ℝ) (hp : ∀ n, 0 ≤ p n)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop (𝓝 c))
    (hlow : ∀ n K, ∑ k ∈ Icc 1 K, lowT n k (p n) ≤ Φ n)
    (hup : ∀ n K, Φ n ≤ ∑ k ∈ Icc 1 K, (lowT n k (p n) + denseT n k (p n)) + n / (K + 1))
    (hle : ∀ n, Φ n ≤ n) :
    Summable (fun k => hterm (k + 1) c) ∧
      Tendsto (fun n : ℕ => (Φ n - 1) / n) atTop (𝓝 (Hsum c)) := by
  have hc0 : 0 ≤ c := ge_of_tendsto' hc fun n => mul_nonneg (Nat.cast_nonneg n) (hp n)
  have hn1 : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast hn
  -- limits of the partial sums
  have hlowlim : ∀ K, Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 K, lowT n k (p n)) / n) atTop
      (𝓝 (∑ k ∈ Icc 1 K, hterm k c)) := by
    intro K
    simp only [sum_div]
    exact tendsto_finsetSum _ fun k hk => tendsto_lowT hp hc (mem_Icc.1 hk).1
  have hdenselim : ∀ K, Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 K, denseT n k (p n)) / n) atTop
      (𝓝 0) := by
    intro K
    simp only [sum_div]
    have := tendsto_finsetSum (Icc 1 K) fun k _ => tendsto_denseT (p := p) hc k
    simpa using this
  have hpart : ∀ K, ∑ k ∈ Icc 1 K, hterm k c ≤ 1 := by
    intro K
    refine le_of_tendsto (hlowlim K) ?_
    filter_upwards [hn1] with n hn'
    rw [div_le_one hn']
    exact (hlow n K).trans (hle n)
  have hsum : Summable (fun k => hterm (k + 1) c) := by
    refine summable_of_sum_range_le (c := 1) (fun k => hterm_nonneg _ hc0) fun K => ?_
    rw [← sum_Icc_one_eq (fun k => hterm k c)]
    exact hpart K
  refine ⟨hsum, ?_⟩
  have hS : Tendsto (fun K => ∑ k ∈ Icc 1 K, hterm k c) atTop (𝓝 (Hsum c)) := by
    simp only [sum_Icc_one_eq (fun k => hterm k c)]
    exact hsum.hasSum.tendsto_sum_nat
  have hSle : ∀ K, ∑ k ∈ Icc 1 K, hterm k c ≤ Hsum c := by
    intro K
    rw [sum_Icc_one_eq (fun k => hterm k c)]
    exact hsum.sum_le_tsum _ (fun k _ => hterm_nonneg _ hc0)
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨K, hK⟩ := (hS.eventually (lt_mem_nhds ha)).exists
    have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 K, lowT n k (p n)) / n - 1 / n) atTop
        (𝓝 (∑ k ∈ Icc 1 K, hterm k c - 0)) :=
      (hlowlim K).sub (tendsto_const_div_atTop_nhds_zero_nat 1)
    rw [sub_zero] at hlim
    filter_upwards [hlim.eventually (lt_mem_nhds hK), hn1] with n hn hn'
    refine lt_of_lt_of_le hn ?_
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [hlow n K]) hn'.le
  · intro b hb
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (show 0 < (b - Hsum c) / 2 by linarith)
    have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Icc 1 K, lowT n k (p n)) / n +
        (∑ k ∈ Icc 1 K, denseT n k (p n)) / n + 1 / ((K : ℝ) + 1) - 1 / n) atTop
        (𝓝 (∑ k ∈ Icc 1 K, hterm k c + 0 + 1 / ((K : ℝ) + 1) - 0)) :=
      (((hlowlim K).add (hdenselim K)).add tendsto_const_nhds).sub
        (tendsto_const_div_atTop_nhds_zero_nat 1)
    have hlt : ∑ k ∈ Icc 1 K, hterm k c + 0 + 1 / ((K : ℝ) + 1) - 0 < b := by
      have := hSle K
      linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hlt), hn1] with n hn hn'
    refine lt_of_le_of_lt ?_ hn
    have h1 := hup n K
    rw [sum_add_distrib] at h1
    have h2 : (Φ n - 1) / n ≤ (∑ k ∈ Icc 1 K, lowT n k (p n) + ∑ k ∈ Icc 1 K, denseT n k (p n) +
        n / (K + 1) - 1) / n := div_le_div_of_nonneg_right (by linarith) hn'.le
    refine h2.trans (le_of_eq ?_)
    field_simp

/-! ### The limit integral -/

theorem integral_hterm (k : ℕ) {D : ℝ} (hD : 0 < D) :
    ∫ x in Set.Ioi (0 : ℝ), hterm (k + 1) (D * x) = 1 / (D * ((k : ℝ) + 1) ^ 3) := by
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  have hr : 0 < ((k : ℝ) + 1) * D := by positivity
  have hpow : ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 2) * ((k : ℝ) + 1) ^ 2 = ((k : ℝ) + 1) ^ (k + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · push_cast
      rw [← pow_add]
      congr 1
      omega
  have hfun : ∀ x ∈ Set.Ioi (0 : ℝ), hterm (k + 1) (D * x) =
      (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) + 1) ^ 2 * D ^ k / ((k + 1).factorial : ℝ)) *
        (x ^ ((((k + 1 : ℕ) : ℝ)) - 1) * Real.exp (-((((k : ℝ) + 1) * D) * x))) := by
    intro x hx
    have hx' : (0 : ℝ) < x := hx
    rw [show ((((k + 1 : ℕ) : ℝ)) - 1) = ((k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    unfold hterm
    rw [← hpow]
    simp only [Nat.add_sub_cancel, mul_pow]
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hr, Real.rpow_natCast]
  rw [show (((k + 1 : ℕ) : ℝ)) = (k : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial]
  rw [Nat.factorial_succ]
  push_cast
  set K : ℝ := (k : ℝ) + 1 with hK
  have hK0 : K ≠ 0 := hk1.ne'
  have hf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hD0 : D ≠ 0 := hD.ne'
  rw [div_pow, one_pow, mul_pow]
  field_simp
  ring

theorem lintegral_hterm (k : ℕ) {D : ℝ} (hD : 0 < D) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (hterm (k + 1) (D * x)) =
      ENNReal.ofReal (1 / (D * ((k : ℝ) + 1) ^ 3)) := by
  rw [← integral_hterm k hD]
  refine (ofReal_integral_eq_lintegral_ofReal ?_ ?_).symm
  · refine Integrable.of_integral_ne_zero ?_
    rw [integral_hterm k hD]
    positivity
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
    exact hterm_nonneg _ (mul_nonneg hD.le (le_of_lt hx))

theorem measurable_hterm (k : ℕ) : Measurable fun c : ℝ => hterm k c := by
  unfold hterm
  fun_prop

/-- `∫_0^∞ H(D x) dx = ζ(3)/D`. -/
theorem lintegral_Hsum {D : ℝ} (hD : 0 < D)
    (hs : ∀ x : ℝ, 0 < x → Summable (fun k => hterm (k + 1) (D * x))) :
    ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Hsum (D * x)) =
      ENNReal.ofReal ((∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D) := by
  have h1 : ∀ x ∈ Set.Ioi (0 : ℝ), ENNReal.ofReal (Hsum (D * x)) =
      ∑' k : ℕ, ENNReal.ofReal (hterm (k + 1) (D * x)) := by
    intro x hx
    exact ENNReal.ofReal_tsum_of_nonneg (fun k => hterm_nonneg _ (mul_nonneg hD.le (le_of_lt hx)))
      (hs x hx)
  rw [setLIntegral_congr_fun measurableSet_Ioi h1,
    lintegral_tsum (f := fun k x => ENNReal.ofReal (hterm (k + 1) (D * x))) fun k =>
      ((measurable_hterm (k + 1)).comp (measurable_id.const_mul D)).ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_hterm _ hD]
  have hsum : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 3) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3))
    simpa using this
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hsum.div_const D |>.congr
    fun k => by field_simp)]
  congr 1
  rw [← tsum_div_const]
  exact tsum_congr fun k => by field_simp

end FriezeZeta3
