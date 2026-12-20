/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Asymp

/-!
# Uniform bounds on the number of components

* `dom_bound`: a bound `(Φ - 1)/n ≤ e^(12 - D x / 4)` when `n p ≥ D x / 2`, used as the
  dominating function in the dominated convergence theorem.
* `tail_le`, `tendsto_eps`: for `1 - p ≤ q₀ < 1` the expected number of components minus one is
  at most `(1 - p) ε_n` with `ε_n → 0`.
-/

@[expose] public section

namespace FriezeZeta3

open Filter Topology Finset Real

theorem geom_le_two {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) (m : ℕ) :
    ∑ j ∈ range m, ρ ^ j ≤ 2 :=
  (sum_le_sum fun j _ => pow_le_pow_left₀ h0 h1 j).trans (sum_geometric_two_le m)

/-- One term of the bound on `κ - 1`, for components of size `k = j + 1 ≤ n / 2`. -/
theorem term_bound (n j : ℕ) (hj : 2 * (j + 1) ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (n.choose (j + 1) : ℝ) * (((j + 1).choose 2).choose j : ℝ) * p ^ j *
      (1 - p) ^ ((j + 1) * (n - (j + 1))) ≤
    n * Real.exp (2 - n * p / 2) * (n * p * Real.exp (2 - n * p / 2)) ^ j := by
  set k := j + 1 with hk
  have hkpos : (0 : ℝ) < k := by positivity
  have hA : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have hB : ((k.choose 2).choose j : ℝ) ≤ ((k : ℝ) ^ 2) ^ j / j.factorial := by
    refine (Nat.choose_le_pow_div j (k.choose 2)).trans ?_
    gcongr
    exact_mod_cast Nat.choose_le_pow k 2
  have hC : (1 - p) ^ (k * (n - k)) ≤ Real.exp (-(n * p * k / 2)) := by
    have h1 : (1 - p) ^ (k * (n - k)) ≤ Real.exp (-p) ^ (k * (n - k)) :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
    refine h1.trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have h2 : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * k : ℝ) ≤ n := by exact_mod_cast hj
      linarith
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hkpos.le hp0)]
  have hX : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp _ hkpos.le k
  have hY : (k : ℝ) ^ j / j.factorial = (k : ℝ) ^ k / k.factorial := by
    rw [hk, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hZ : (k : ℝ) ^ j / k.factorial ≤ (k : ℝ) ^ k / k.factorial := by
    gcongr
    · exact_mod_cast Nat.one_le_iff_ne_zero.2 (by omega)
    · omega
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n.choose k : ℝ) * ((k.choose 2).choose j : ℝ) * p ^ j * (1 - p) ^ (k * (n - k))
      ≤ ((n : ℝ) ^ k / k.factorial) * (((k : ℝ) ^ 2) ^ j / j.factorial) * p ^ j *
          Real.exp (-(n * p * k / 2)) := by
        gcongr
      _ = n * (n * p) ^ j * ((k : ℝ) ^ j / j.factorial) * ((k : ℝ) ^ j / k.factorial) *
          Real.exp (-(n * p * k / 2)) := by
        rw [hk]; field_simp; ring
      _ ≤ n * (n * p) ^ j * Real.exp k * Real.exp k * Real.exp (-(n * p * k / 2)) := by
        rw [hY]
        gcongr
        exact hZ.trans hX
      _ = n * (n * p) ^ j * (Real.exp k * Real.exp k * Real.exp (-(n * p * k / 2))) := by ring
      _ = n * Real.exp (2 - n * p / 2) * (n * p * Real.exp (2 - n * p / 2)) ^ j := by
        have e1 : Real.exp k * Real.exp k * Real.exp (-(n * p * k / 2)) =
            Real.exp (2 - n * p / 2) * Real.exp (2 - n * p / 2) ^ j := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hk]; push_cast; ring
        rw [e1]
        ring

/-- **Dominating bound.** If `n p ≥ D x / 2`, then `(Φ - 1)/n ≤ e^(12 - D x / 4)`. -/
theorem dom_bound {n : ℕ} (hn : 1 ≤ n) {p x D Φ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hpx : D * x / 2 ≤ n * p) (hΦn : Φ ≤ n)
    (hΦ : Φ - 1 ≤ ∑ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
      p ^ (k - 1) * (1 - p) ^ (k * (n - k))) :
    (Φ - 1) / n ≤ Real.exp (12 - D * x / 4) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases hsmall : D * x / 2 < 20
  · calc (Φ - 1) / n ≤ 1 := by rw [div_le_one hn']; linarith
      _ ≤ Real.exp (12 - D * x / 4) := Real.one_le_exp (by linarith)
  · push Not at hsmall
    set P := (n : ℝ) * p with hP
    have hP20 : 20 ≤ P := by linarith
    set ρ := P * Real.exp (2 - P / 2) with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ1 : ρ ≤ 1 / 2 := by
      have hy : 8 ≤ P / 2 - 2 := by linarith
      have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ P / 2 - 2 by linarith)
      have h2P : 2 * P ≤ Real.exp (P / 2 - 2) := by nlinarith
      have he : Real.exp (2 - P / 2) * Real.exp (P / 2 - 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hpos := Real.exp_pos (2 - P / 2)
      rw [hρ]
      nlinarith
    have hsum : ∑ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) * ((k.choose 2).choose (k - 1) : ℝ) *
        p ^ (k - 1) * (1 - p) ^ (k * (n - k)) ≤ n * Real.exp (2 - P / 2) * 2 := by
      rw [sum_Icc_one_eq]
      calc ∑ i ∈ range (n / 2), (n.choose (i + 1) : ℝ) * (((i + 1).choose 2).choose (i + 1 - 1) : ℝ) *
            p ^ (i + 1 - 1) * (1 - p) ^ ((i + 1) * (n - (i + 1)))
          ≤ ∑ i ∈ range (n / 2), n * Real.exp (2 - P / 2) * ρ ^ i := by
            refine sum_le_sum fun i hi => ?_
            simp only [Nat.add_sub_cancel]
            exact term_bound n i (by have := mem_range.1 hi; omega) hp0 hp1
        _ = n * Real.exp (2 - P / 2) * ∑ i ∈ range (n / 2), ρ ^ i := by rw [mul_sum]
        _ ≤ n * Real.exp (2 - P / 2) * 2 := by
            gcongr
            exact geom_le_two hρ0 hρ1 _
    calc (Φ - 1) / n ≤ (n * Real.exp (2 - P / 2) * 2) / n :=
          div_le_div_of_nonneg_right (hΦ.trans hsum) hn'.le
      _ = 2 * Real.exp (2 - P / 2) := by field_simp
      _ ≤ 2 * Real.exp (2 - D * x / 4) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
      _ ≤ Real.exp 10 * Real.exp (2 - D * x / 4) := by
          gcongr
          linarith [Real.add_one_le_exp 10]
      _ = Real.exp (12 - D * x / 4) := by rw [← Real.exp_add]; ring_nf

/-- The tail sum `ε_n = ∑_{1 ≤ k ≤ n/2} C(n,k) q₀^(k(n-k)-1)`. -/
noncomputable def eps (n : ℕ) (q₀ : ℝ) : ℝ :=
  ∑ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) * q₀ ^ (k * (n - k) - 1)

theorem tail_le (n : ℕ) {q q₀ : ℝ} (hq : 0 ≤ q) (hqq₀ : q ≤ q₀) :
    ∑ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) * q ^ (k * (n - k)) ≤ q * eps n q₀ := by
  rw [eps, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk' := mem_Icc.1 hk
  have hm : 1 ≤ k * (n - k) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  have : q ^ (k * (n - k)) = q * q ^ (k * (n - k) - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [this]
  have h1 : q ^ (k * (n - k) - 1) ≤ q₀ ^ (k * (n - k) - 1) := pow_le_pow_left₀ hq hqq₀ _
  have h2 : (0 : ℝ) ≤ n.choose k := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h2 hq)]

theorem eps_nonneg (n : ℕ) {q₀ : ℝ} (h : 0 ≤ q₀) : 0 ≤ eps n q₀ :=
  sum_nonneg fun k _ => by positivity

theorem tendsto_eps {q₀ : ℝ} (h0 : 1 / 2 ≤ q₀) (h1 : q₀ < 1) :
    Tendsto (fun n : ℕ => eps n q₀) atTop (𝓝 0) := by
  set r := Real.sqrt q₀ with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r < 1 := by rw [hr, Real.sqrt_lt' one_pos]; linarith
  have hrr : r ^ 2 = q₀ := Real.sq_sqrt (by linarith)
  have ha := tendsto_self_mul_const_pow_of_lt_one hr0 hr1
  have hlim : Tendsto (fun n : ℕ => 4 * ((n : ℝ) * r ^ n)) atTop (𝓝 (4 * 0)) :=
    tendsto_const_nhds.mul ha
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => eps_nonneg n (by linarith)) ?_
  filter_upwards [ha.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  set a := (n : ℝ) * r ^ n with ha_def
  have ha0 : 0 ≤ a := by positivity
  have hterm : ∀ k ∈ Icc 1 (n / 2), (n.choose k : ℝ) * q₀ ^ (k * (n - k) - 1) ≤ 2 * a ^ k := by
    intro k hk
    have hk' := mem_Icc.1 hk
    have hm : 1 ≤ k * (n - k) := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hq0 : 0 < q₀ := by linarith
    have e1 : q₀ ^ (k * (n - k) - 1) ≤ 2 * q₀ ^ (k * (n - k)) := by
      have : q₀ ^ (k * (n - k)) = q₀ * q₀ ^ (k * (n - k) - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]
      have := pow_nonneg hq0.le (k * (n - k) - 1)
      nlinarith
    have e2 : q₀ ^ (k * (n - k)) ≤ (r ^ n) ^ k := by
      rw [← hrr, ← pow_mul, ← pow_mul]
      refine pow_le_pow_of_le_one hr0 hr1.le ?_
      have : n ≤ 2 * (n - k) := by omega
      calc n * k ≤ 2 * (n - k) * k := Nat.mul_le_mul_right _ this
        _ = 2 * (k * (n - k)) := by ring
    have e3 : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow n k
    calc (n.choose k : ℝ) * q₀ ^ (k * (n - k) - 1) ≤ (n : ℝ) ^ k * (2 * (r ^ n) ^ k) := by
          gcongr
          exact e1.trans (by linarith)
      _ = 2 * a ^ k := by rw [ha_def, mul_pow]; ring
  calc eps n q₀ ≤ ∑ k ∈ Icc 1 (n / 2), 2 * a ^ k := sum_le_sum hterm
    _ = 2 * a * ∑ i ∈ range (n / 2), a ^ i := by
        rw [sum_Icc_one_eq, mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ 2 * a * 2 := by
        gcongr
        exact geom_le_two ha0 hn.le _
    _ = 4 * a := by ring

end FriezeZeta3
