/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import FriezeZeta3.Main
public import FriezeZeta3.Second

/-!
# Convergence in probability: `L_n → ζ(3)/D`

Frieze's Theorem (1b). The lower tail `P(L_n < ζ(3)/D - δ) → 0` comes from a Riemann lower sum
`L ≥ ∑_i s (κ(G_w((i+1)s)) - 1)` (`κ` decreases in `t`), the bound `κ ≥ treeN K`, and Chebyshev's
inequality for `treeN K` at finitely many thresholds. The upper tail then follows from
`E L_n → ζ(3)/D` (`frieze_mst_main`) and `L_n ≥ 0`.
-/

@[expose] public section

namespace FriezeZeta3

open MeasureTheory Filter Topology Finset

open scoped ENNReal

variable {n : ℕ}

/-! ### A Riemann lower sum for the minimum spanning tree weight -/

theorem kappa_below_anti (w : KEdge n → ℝ) {s t : ℝ} (h : s ≤ t) :
    kappa (below w t) ≤ kappa (below w s) :=
  kappa_anti fun e he => mem_below.2 ((mem_below.1 he).trans h)

theorem lintegral_Ioc_ge (hn : 1 ≤ n) (w : KEdge n → ℝ) (s : ℝ) (hs : 0 < s) (M : ℕ) :
    ∑ i ∈ range M, ENNReal.ofReal s * (((kappa (below w ((i + 1) * s)) - 1 : ℕ)) : ℝ≥0∞) ≤
      ∫⁻ t in Set.Ioc 0 (M * s), (((kappa (below w t) - 1 : ℕ)) : ℝ≥0∞) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ]
    have hsplit : Set.Ioc (0 : ℝ) ((M + 1 : ℕ) * s) =
        Set.Ioc 0 (M * s) ∪ Set.Ioc (M * s) ((M + 1 : ℕ) * s) := by
      rw [Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by push_cast; nlinarith)]
    rw [hsplit, lintegral_union measurableSet_Ioc (Set.disjoint_left.2 fun x hx hx' =>
      absurd hx.2 (not_le.2 hx'.1))]
    refine add_le_add ih ?_
    calc ENNReal.ofReal s * (((kappa (below w ((M + 1) * s)) - 1 : ℕ)) : ℝ≥0∞)
        = ∫⁻ _ in Set.Ioc (M * s) ((M + 1 : ℕ) * s),
            (((kappa (below w ((M + 1) * s)) - 1 : ℕ)) : ℝ≥0∞) := by
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
          congr 2
          push_cast; ring
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          have : kappa (below w ((M + 1) * s)) ≤ kappa (below w t) :=
            kappa_below_anti w (by have := ht.2; push_cast at this; exact this)
          exact_mod_cast Nat.sub_le_sub_right this 1

/-- `MST(w) ≥ ∑_{i<M} s (κ(G_w((i+1)s)) - 1)` for nonnegative weights. -/
theorem mst_ge_riemann (hn : 1 ≤ n) (w : KEdge n → ℝ) (hw : ∀ e, 0 ≤ w e) (s : ℝ) (hs : 0 < s)
    (M : ℕ) :
    ∑ i ∈ range M, s * ((kappa (below w ((i + 1) * s)) : ℝ) - 1) ≤ mstWeight n w := by
  have h1 := lintegral_Ioc_ge hn w s hs M
  have h2 : ∫⁻ t in Set.Ioc 0 (M * s), (((kappa (below w t) - 1 : ℕ)) : ℝ≥0∞) ≤
      ENNReal.ofReal (mstWeight n w) := by
    rw [ofReal_mstWeight hn w hw]
    exact lintegral_mono_set Set.Ioc_subset_Ioi_self
  have h3 : ∑ i ∈ range M, ENNReal.ofReal s * (((kappa (below w ((i + 1) * s)) - 1 : ℕ)) : ℝ≥0∞) =
      ENNReal.ofReal (∑ i ∈ range M, s * ((kappa (below w ((i + 1) * s)) : ℝ) - 1)) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    · refine sum_congr rfl fun i _ => ?_
      have := one_le_kappa hn (below w ((i + 1) * s))
      rw [ENNReal.ofReal_mul hs.le, show ((kappa (below w ((i + 1) * s)) : ℝ) - 1) =
        ((kappa (below w ((i + 1) * s)) - 1 : ℕ) : ℝ) by rw [Nat.cast_sub this, Nat.cast_one],
        ENNReal.ofReal_natCast]
    · intro i _
      have := one_le_kappa hn (below w ((i + 1) * s))
      have : (1 : ℝ) ≤ kappa (below w ((i + 1) * s)) := by exact_mod_cast this
      nlinarith
  rw [h3] at h1
  have := h1.trans h2
  rwa [ENNReal.ofReal_le_ofReal_iff (mstWeight_nonneg w hw)] at this

section prob

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem one_le_Phi (hn : 1 ≤ n) (t : ℝ) : 1 ≤ Phi ν n t := by
  calc (1 : ℝ) = ex ν n t (fun _ => 1) := (ex_const t 1).symm
    _ ≤ Phi ν n t := ex_mono fun H => by exact_mod_cast one_le_kappa hn H

theorem Phi_anti (hn : 1 ≤ n) {s t : ℝ} (h : s ≤ t) : Phi ν n t ≤ Phi ν n s := by
  have h1 : ENNReal.ofReal (Phi ν n t - 1) ≤ ENNReal.ofReal (Phi ν n s - 1) := by
    rw [← lintegral_kappa hn t, ← lintegral_kappa hn s]
    exact lintegral_mono fun w => Nat.mono_cast (Nat.sub_le_sub_right (kappa_below_anti w h) 1)
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith [one_le_Phi (ν := ν) hn s])] at h1
  linarith

/-- The scaled pointwise limit `(Φ_n(x/n) - 1)/n → H(Dx)`. -/
theorem tendsto_Phi_scaled (D : ℝ)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) (x : ℝ) (hx : 0 < x) :
    Summable (fun k => hterm (k + 1) (D * x)) ∧
      Tendsto (fun n : ℕ => (Phi ν n (x / n) - 1) / n) atTop (𝓝 (Hsum (D * x))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ν.real (Set.Iic (x / n))) atTop (𝓝 (D * x)) := by
  have hc : Tendsto (fun n : ℕ => (n : ℝ) * ν.real (Set.Iic (x / n))) atTop (𝓝 (D * x)) := by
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
    have hx0 : x ≠ 0 := hx.ne'
    simp only [Function.comp]
    field_simp
  have := tendsto_Phi (fun n => Phi ν n (x / n)) (fun n => ν.real (Set.Iic (x / n))) (D * x)
    (fun n => measureReal_nonneg) hc (fun n K => ex_kappa_ge _ K) (fun n K => ex_kappa_le _ K)
    (fun n => Phi_le _)
  exact ⟨this.1, this.2, hc⟩

theorem Hsum_anti (D : ℝ) (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D))
    (hD : 0 < D) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : Hsum (D * y) ≤ Hsum (D * x) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  refine le_of_tendsto_of_tendsto' (tendsto_Phi_scaled (ν := ν) D hF y hy).2.1
    (tendsto_Phi_scaled (ν := ν) D hF x hx).2.1 fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    refine div_le_div_of_nonneg_right ?_ hn'.le
    have := Phi_anti (ν := ν) hn (div_le_div_of_nonneg_right hxy hn'.le)
    linarith

theorem Hsum_le_one (D : ℝ) (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D))
    {x : ℝ} (hx : 0 < x) : Hsum (D * x) ≤ 1 := by
  refine le_of_tendsto (tendsto_Phi_scaled (ν := ν) D hF x hx).2.1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_one hn']
  linarith [Phi_le (ν := ν) (n := n) (x / n)]

theorem Hsum_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ Hsum c :=
  tsum_nonneg fun k => hterm_nonneg _ hc

/-- A Riemann lower sum for `∫_0^∞ H(Dx) dx = ζ(3)/D`. -/
theorem exists_riemann (D : ℝ) (hD : 0 < D)
    (hF : Tendsto (fun x : ℝ => ν.real (Set.Iic x) / x) (𝓝[>] 0) (𝓝 D)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ M : ℕ, (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D - 2 * σ ≤
      ∑ i ∈ range M, σ * Hsum (D * ((i + 1) * σ)) := by
  set a := (∑' k : ℕ, 1 / ((k : ℝ) + 1) ^ 3) / D
  have hint := lintegral_Hsum hD (fun x hx => (tendsto_Phi_scaled (ν := ν) D hF x hx).1)
  set f : ℕ → ℝ := fun i => σ * Hsum (D * ((i + 1) * σ)) with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg hσ.le (Hsum_nonneg (by positivity))
  -- `Ioi 0 ⊆ Ioc 0 σ ∪ ⋃ i, Ioc ((i+1)σ) ((i+2)σ)`
  have hcover : Set.Ioi (0 : ℝ) ⊆ Set.Ioc 0 σ ∪ ⋃ i : ℕ, Set.Ioc ((i + 1) * σ) ((i + 2) * σ) := by
    intro x hx
    have hx : 0 < x := hx
    by_cases hxσ : x ≤ σ
    · exact Or.inl ⟨hx, hxσ⟩
    · right
      push Not at hxσ
      have h1 : 1 < x / σ := by rw [lt_div_iff₀ hσ]; linarith
      set c := ⌈x / σ⌉₊ with hc
      have hc1 : x / σ ≤ c := Nat.le_ceil _
      have hc2 : (c : ℝ) < x / σ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hc3 : 2 ≤ c := by
        have : (1 : ℝ) < c := lt_of_lt_of_le h1 hc1
        exact_mod_cast (show (1 : ℝ) < c from this)
      refine Set.mem_iUnion.2 ⟨c - 2, ?_, ?_⟩
      · have : ((c - 2 : ℕ) : ℝ) + 1 = c - 1 := by
          rw [Nat.cast_sub hc3]; push_cast; ring
        rw [this]
        have := (lt_div_iff₀ hσ).1 (show (c : ℝ) - 1 < x / σ by linarith)
        linarith
      · have : ((c - 2 : ℕ) : ℝ) + 2 = c := by
          rw [Nat.cast_sub hc3]; push_cast; ring
        rw [this]
        have := (div_le_iff₀ hσ).1 hc1
        linarith
  have hbound : ENNReal.ofReal a ≤ ENNReal.ofReal σ + ∑' i : ℕ, ENNReal.ofReal (f i) := by
    rw [← hint]
    calc ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (Hsum (D * x))
        ≤ ∫⁻ x in Set.Ioc 0 σ ∪ ⋃ i : ℕ, Set.Ioc ((i + 1) * σ) ((i + 2) * σ),
            ENNReal.ofReal (Hsum (D * x)) := lintegral_mono_set hcover
      _ ≤ (∫⁻ x in Set.Ioc 0 σ, ENNReal.ofReal (Hsum (D * x))) +
          ∫⁻ x in ⋃ i : ℕ, Set.Ioc ((i + 1) * σ) ((i + 2) * σ), ENNReal.ofReal (Hsum (D * x)) :=
          lintegral_union_le (fun x => ENNReal.ofReal (Hsum (D * x))) _ _
      _ ≤ ENNReal.ofReal σ + ∑' i : ℕ, ENNReal.ofReal (f i) := by
          refine add_le_add ?_ ?_
          · calc ∫⁻ x in Set.Ioc 0 σ, ENNReal.ofReal (Hsum (D * x))
                ≤ ∫⁻ _ in Set.Ioc 0 σ, (1 : ℝ≥0∞) := by
                  refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
                  rw [← ENNReal.ofReal_one]
                  exact ENNReal.ofReal_le_ofReal (Hsum_le_one (ν := ν) D hF hx.1)
              _ = ENNReal.ofReal σ := by
                  rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
          · refine (lintegral_iUnion_le _ _).trans (ENNReal.tsum_le_tsum fun i => ?_)
            calc ∫⁻ x in Set.Ioc ((i + 1) * σ) ((i + 2) * σ), ENNReal.ofReal (Hsum (D * x))
                ≤ ∫⁻ _ in Set.Ioc ((i + 1) * σ) ((i + 2) * σ),
                    ENNReal.ofReal (Hsum (D * ((i + 1) * σ))) := by
                  refine setLIntegral_mono' measurableSet_Ioc fun x hx => ?_
                  exact ENNReal.ofReal_le_ofReal (Hsum_anti (ν := ν) D hF hD (by positivity)
                    hx.1.le)
              _ = ENNReal.ofReal (f i) := by
                  rw [setLIntegral_const, Real.volume_Ioc,
                    ← ENNReal.ofReal_mul (Hsum_nonneg (by positivity)), hf]
                  congr 1
                  dsimp only
                  ring
  by_cases ha : a - 2 * σ ≤ 0
  · exact ⟨0, by simpa using ha⟩
  · push Not at ha
    have hlt : ENNReal.ofReal (a - 2 * σ) < ∑' i : ℕ, ENNReal.ofReal (f i) := by
      have h1 : ENNReal.ofReal (a - 2 * σ) + ENNReal.ofReal σ < ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_add ha.le hσ.le]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      have h2 := lt_of_lt_of_le h1 hbound
      rw [add_comm (ENNReal.ofReal σ)] at h2
      exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h2
    rw [ENNReal.tsum_eq_iSup_nat, lt_iSup_iff] at hlt
    obtain ⟨M, hM⟩ := hlt
    refine ⟨M, ?_⟩
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hf0 i)] at hM
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le).1 hM).le

end prob

end FriezeZeta3
