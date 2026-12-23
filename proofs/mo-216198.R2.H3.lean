import OMAReductions.R_mo_216198_R2

/-!
Proof of `mo-216198.R2.H3`:
$$\sum_{d = 1}^{D} \frac{\mu(d)\,\chi_4(d)}{d} \longrightarrow \frac{4}{\pi} \quad (D \to \infty).$$

We lift `ZMod.χ₄` to a non-principal Dirichlet character `χ₄C : DirichletCharacter ℂ 4`,
identify `L(1, χ₄C) = π / 4` via the uniform alternating bound and Leibniz's series
`Real.tendsto_sum_pi_div_four`, observe that `g(z) = L(1 + z, χ₄C)⁻¹` is analytic on
`{z : ℂ | 0 ≤ z.re}` by `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and equals
`LSeries (χ₄C * μ) (1 + z)` on `{z | 0 < z.re}` by `LSeries.convolution_mul_moebius`,
and apply Newman's contour-integral Tauberian argument on three rectangles using
`Complex.integral_boundary_rect_eq_zero_of_differentiableOn` and `Complex.differentiableOn_dslope`.
-/

namespace OMA.Proof_mo_216198_R2_H3

open Complex Real Filter Finset Topology MeasureTheory
open scoped ArithmeticFunction

noncomputable section

private def w (d : ℕ) : ℝ :=
  ((ArithmeticFunction.moebius d * ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)

private lemma abs_w_le_one (d : ℕ) : |w d| ≤ 1 := by
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    by_cases hsq : Squarefree d
    · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      simp
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simp
  have hchi : |((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)| ≤ 1 := by
    have h := ZMod.χ₄_nat_eq_if_mod_four d
    rw [h]
    split_ifs <;> norm_num
  have hw : w d = (ArithmeticFunction.moebius d : ℝ) * ((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ) := by
    simp [w]
  rw [hw, abs_mul]
  calc |(ArithmeticFunction.moebius d : ℝ)| * |((ZMod.χ₄ (d : ZMod 4) : ℤ) : ℝ)|
      ≤ 1 * 1 := mul_le_mul hmu hchi (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma w_zero : w 0 = 0 := by
  simp [w]

private def χ₄C : DirichletCharacter ℂ 4 where
  toFun a := (ZMod.χ₄ a : ℂ)
  map_one' := by simp
  map_mul' a b := by simp [map_mul]
  map_nonunit' a ha := by simp [ZMod.χ₄.map_nonunit ha]

private lemma χ₄C_apply (a : ZMod 4) : χ₄C a = (ZMod.χ₄ a : ℂ) := rfl

private lemma χ₄C_ne_one : χ₄C ≠ 1 := by
  intro h
  have h3 := congrArg (fun f : DirichletCharacter ℂ 4 => f (3 : ZMod 4)) h
  have hu : IsUnit (3 : ZMod 4) := by
    refine isUnit_iff_exists_inv.mpr ⟨3, by decide⟩
  rw [MulChar.one_apply hu, χ₄C_apply] at h3
  have hv : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
  rw [hv] at h3
  norm_num at h3

private lemma alt_partial_sum_bounds :
    ∀ n : ℕ, ∀ (b : ℕ → ℝ), Antitone b → (∀ k, 0 ≤ b k) →
      0 ≤ ∑ j ∈ range n, (-1 : ℝ) ^ j * b j ∧
      ∑ j ∈ range n, (-1 : ℝ) ^ j * b j ≤ b 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b hb_anti hb_nn
    match n with
    | 0 => simp [hb_nn 0]
    | 1 => simp [hb_nn 0]
    | m + 2 =>
      have hsplit : ∑ j ∈ range (m + 2), (-1 : ℝ) ^ j * b j =
          (b 0 - b 1) + ∑ j ∈ range m, (-1 : ℝ) ^ j * b (j + 2) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hterm : ∀ j : ℕ, (-1 : ℝ) ^ (j + 1 + 1) * b (j + 1 + 1) = (-1 : ℝ) ^ j * b (j + 2) := by
          intro j; rw [pow_succ, pow_succ]; ring
        simp_rw [hterm]
        simp only [pow_zero, one_mul]
        ring
      have hih := ih m (by omega) (fun j => b (j + 2))
        (fun j k h => hb_anti (by omega)) (fun j => hb_nn (j + 2))
      have h01 : b 1 ≤ b 0 := hb_anti (by omega)
      have h12 : b 2 ≤ b 1 := hb_anti (by omega)
      rw [hsplit]
      constructor <;> linarith

private lemma alt_tail_abs_le {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ k, 0 ≤ a k)
    {M N : ℕ} (hMN : M ≤ N) :
    |∑ k ∈ Ico M N, (-1 : ℝ) ^ k * a k| ≤ a M := by
  have hshift : ∑ k ∈ Ico M N, (-1 : ℝ) ^ k * a k =
      (-1 : ℝ) ^ M * ∑ j ∈ range (N - M), (-1 : ℝ) ^ j * a (M + j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k - M) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Ico] at hk; simp only [mem_range]; omega
    · intro k1 hk1 k2 hk2 heq; simp only [mem_Ico] at hk1 hk2; omega
    · intro j hj; simp only [mem_range] at hj
      refine ⟨M + j, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [mem_Ico] at hk
      have hkm : M + (k - M) = k := by omega
      rw [hkm, ← mul_assoc, ← pow_add, hkm]
  rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hb := alt_partial_sum_bounds (N - M) (fun j => a (M + j))
    (fun j k h => ha_anti (by omega)) (fun j => ha_nn (M + j))
  rw [abs_of_nonneg hb.1]
  simpa using hb.2

private lemma sum_chi4_even_eq_alt (σ : ℝ) (N : ℕ) :
    ∑ n ∈ range (2 * N), (if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ) =
      ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ σ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    have hev : (if 2 * N = 0 then (0 : ℝ) else ((ZMod.χ₄ ((2 * N : ℕ) : ZMod 4) : ℤ) : ℝ) / ((2 * N : ℕ) : ℝ) ^ σ) = 0 := by
      split_ifs with h0
      · rfl
      · have hc : ZMod.χ₄ ((2 * N : ℕ) : ZMod 4) = 0 := by
          rw [ZMod.χ₄_nat_eq_if_mod_four]
          simp [Nat.mul_mod_right]
        rw [hc]
        simp
    have hodd : ZMod.χ₄ ((2 * N + 1 : ℕ) : ZMod 4) = (-1 : ℤ) ^ N := by
      have h := ZMod.χ₄_eq_neg_one_pow (n := 2 * N + 1) (by omega)
      simpa [show (2 * N + 1) / 2 = N by omega] using h
    rw [hev, add_zero, if_neg (by omega), hodd]
    push_cast
    rfl

private lemma LSeries_χ₄C_real_eq (σ : ℝ) (hσ : 1 < σ) :
    LSeries (fun n : ℕ => χ₄C (n : ZMod 4)) (σ : ℂ) =
      ((∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ σ : ℝ) : ℂ) := by
  have hsumC : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ₄C (n : ZMod 4)) (σ : ℂ) n) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄C (by simp [hσ])
  have hterm : ∀ n : ℕ, LSeries.term (fun n : ℕ => χ₄C (n : ZMod 4)) (σ : ℂ) n =
      ((if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ) := by
    intro n
    by_cases hn : n = 0
    · simp [LSeries.term, hn]
    · simp only [LSeries.term, if_neg hn, χ₄C_apply]
      have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le]
      push_cast
      rfl
  have hsumR : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ) := by
    have h1 : Summable (fun n : ℕ => ((if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ : ℝ) : ℂ)) := by
      simpa [hterm] using hsumC
    exact Complex.summable_ofReal.mp h1
  have hsumK : Summable (fun k : ℕ => (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ σ) := by
    refine Summable.of_norm_bounded (g := fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-σ)) ?_ ?_
    · exact (Real.summable_nat_rpow.mpr (by linarith)).comp_injective Nat.succ_injective
    · intro k
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
      have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
      have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [abs_of_pos (Real.rpow_pos_of_pos hpos1 _), one_div, ← Real.rpow_neg hpos1.le]
      exact Real.rpow_le_rpow_of_nonpos hpos2 (by push_cast; linarith) (by linarith)
  have ht1 : Tendsto (fun N : ℕ => ∑ n ∈ range (2 * N),
      (if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ))
      atTop (𝓝 (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ)) :=
    hsumR.hasSum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega) (fun b => ⟨b, by omega⟩))
  have ht2 : Tendsto (fun N : ℕ => ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ σ)
      atTop (𝓝 (∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ σ)) :=
    hsumK.hasSum.tendsto_sum_nat
  have heqR : (∑' n : ℕ, if n = 0 then (0 : ℝ) else ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ) / (n : ℝ) ^ σ) =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ σ := by
    refine tendsto_nhds_unique ht1 ?_
    simpa only [sum_chi4_even_eq_alt] using ht2
  rw [LSeries, tsum_congr hterm, ← Complex.ofReal_tsum, heqR]

private lemma LFunction_χ₄C_one : DirichletCharacter.LFunction χ₄C 1 = (Real.pi / 4 : ℂ) := by
  have hcont : Continuous (DirichletCharacter.LFunction χ₄C) :=
    (DirichletCharacter.differentiable_LFunction χ₄C_ne_one).continuous
  let σ : ℕ → ℝ := fun m => 1 + 1 / ((m : ℝ) + 1)
  have hσ_gt : ∀ m, 1 < σ m := fun m => by
    dsimp [σ]; linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
  have hσ_tend : Tendsto σ atTop (𝓝 (1 : ℝ)) := by
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [σ] using h0.const_add 1
  have hL_tend1 : Tendsto (fun m : ℕ => DirichletCharacter.LFunction χ₄C (σ m : ℂ)) atTop
      (𝓝 (DirichletCharacter.LFunction χ₄C 1)) := by
    have hc : Tendsto (fun m : ℕ => (σ m : ℂ)) atTop (𝓝 (1 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto 1).comp hσ_tend
      simpa [Function.comp_def] using h
    exact (hcont.tendsto 1).comp hc
  have hL_tend2 : Tendsto (fun m : ℕ => DirichletCharacter.LFunction χ₄C (σ m : ℂ)) atTop
      (𝓝 (Real.pi / 4 : ℂ)) := by
    have hreal : Tendsto (fun m : ℕ => ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) atTop
        (𝓝 (Real.pi / 4)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
      have hM_bound : (1 : ℝ) / (2 * (M : ℝ) + 1) < ε / 3 := by
        have hpos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ hpos (by norm_num : (0 : ℝ) < 3)]
        have : 3 / ε < M := hM
        have : 3 < (M : ℝ) * ε := (div_lt_iff₀ hε).mp this
        nlinarith
      have hpi_tail : |Real.pi / 4 - ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)| ≤
          1 / (2 * (M : ℝ) + 1) := by
        have hlim : Tendsto (fun N : ℕ => ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) -
            ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)) atTop
            (𝓝 (Real.pi / 4 - ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))) :=
          Real.tendsto_sum_pi_div_four.sub_const _
        refine le_of_tendsto (hlim.abs) ?_
        filter_upwards [eventually_ge_atTop M] with N hNM
        rw [← Finset.sum_Ico_eq_sub _ hNM]
        have hbound := alt_tail_abs_le (a := fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1))
          (fun j k hjk => by
            apply one_div_le_one_div_of_le (by positivity)
            have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk
            linarith)
          (fun k => by positivity) hNM
        simpa only [div_eq_mul_inv, one_mul] using hbound
      have hfin_tend : Tendsto (fun m : ℕ => ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m))
          atTop (𝓝 (∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))) := by
        refine tendsto_finsetSum _ fun k _ => ?_
        have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
        have hpow : Tendsto (fun m : ℕ => (2 * (k : ℝ) + 1) ^ (σ m)) atTop (𝓝 ((2 * (k : ℝ) + 1) ^ (1 : ℝ))) :=
          (Real.continuousAt_const_rpow hpos.ne').tendsto.comp hσ_tend
        rw [Real.rpow_one] at hpow
        exact tendsto_const_nhds.div hpow hpos.ne'
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hfin_tend) (ε / 3) (by linarith)
      refine ⟨N0, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hsumK : Summable (fun k : ℕ => (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) := by
        refine Summable.of_norm_bounded (g := fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-(σ m))) ?_ ?_
        · exact (Real.summable_nat_rpow.mpr (by linarith [hσ_gt m])).comp_injective Nat.succ_injective
        · intro k
          rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_one, one_pow]
          have hpos1 : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
          have hpos2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          rw [abs_of_pos (Real.rpow_pos_of_pos hpos1 _), one_div, ← Real.rpow_neg hpos1.le]
          exact Real.rpow_le_rpow_of_nonpos hpos2 (by push_cast; linarith) (by linarith [hσ_gt m])
      have htail_m : |(∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) -
          ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)| ≤ 1 / (2 * (M : ℝ) + 1) := by
        have hlim : Tendsto (fun N : ℕ => ∑ k ∈ range N, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m) -
            ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) atTop
            (𝓝 ((∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) -
              ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m))) :=
          hsumK.hasSum.tendsto_sum_nat.sub_const _
        refine (le_of_tendsto (b := 1 / (2 * (M : ℝ) + 1) ^ (σ m)) hlim.abs ?_).trans ?_
        · filter_upwards [eventually_ge_atTop M] with N hNM
          rw [← Finset.sum_Ico_eq_sub _ hNM]
          have hbound := alt_tail_abs_le (a := fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ) + 1) ^ (σ m))
            (fun j k hjk => by
              apply one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by positivity) _)
              apply Real.rpow_le_rpow (by positivity)
              · have : (j : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hjk; linarith
              · linarith [hσ_gt m])
            (fun k => by positivity) hNM
          simpa only [div_eq_mul_inv, one_mul] using hbound
        · apply one_div_le_one_div_of_le (by positivity)
          have hge1 : (1 : ℝ) ≤ 2 * (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
          simpa using Real.rpow_le_rpow_of_exponent_le hge1 (le_of_lt (hσ_gt m))
      have hmid : |∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m) -
          ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)| < ε / 3 := by
        simpa [Real.dist_eq] using hN0 m hm
      have htri : |(∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) - Real.pi / 4| ≤
          |(∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)) -
            ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)| +
          |∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m) -
            ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)| +
          |Real.pi / 4 - ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)| := by
        set A := ∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)
        set B := ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m)
        set C := ∑ k ∈ range M, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1)
        set D := Real.pi / 4
        calc |A - D| = |(A - B) + ((B - C) + (C - D))| := by ring_nf
          _ ≤ |A - B| + |(B - C) + (C - D)| := abs_add_le _ _
          _ ≤ |A - B| + (|B - C| + |C - D|) := by linarith [abs_add_le (B - C) (C - D)]
          _ = |A - B| + |B - C| + |D - C| := by rw [abs_sub_comm C D]; ring
      linarith
    have hc : Tendsto (fun m : ℕ => ((∑' k : ℕ, (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) ^ (σ m) : ℝ) : ℂ))
        atTop (𝓝 ((Real.pi / 4 : ℂ))) := by
      have h := (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp hreal
      simpa [Function.comp_def] using h
    refine hc.congr fun m => ?_
    rw [DirichletCharacter.LFunction_eq_LSeries χ₄C (by simp [hσ_gt m]), LSeries_χ₄C_real_eq _ (hσ_gt m)]
  exact tendsto_nhds_unique hL_tend1 (by simpa using hL_tend2)

private def g (z : ℂ) : ℂ := (DirichletCharacter.LFunction χ₄C (1 + z))⁻¹

private lemma g_zero : g 0 = ((4 / Real.pi : ℝ) : ℂ) := by
  simp [g, LFunction_χ₄C_one]

private lemma LFunction_χ₄C_ne_zero_of_nonneg_re {z : ℂ} (hz : 0 ≤ z.re) :
    DirichletCharacter.LFunction χ₄C (1 + z) ≠ 0 :=
  DirichletCharacter.LFunction_ne_zero_of_one_le_re χ₄C (Or.inl χ₄C_ne_one) (by simp; linarith)

private lemma g_eq_LSeries {z : ℂ} (hz : 0 < z.re) :
    g z = LSeries (fun d : ℕ => (w d : ℂ)) (1 + z) := by
  have hs : 1 < (1 + z).re := by simp; linarith
  have hconv := DirichletCharacter.convolution_mul_moebius χ₄C
  have hfun : ((fun n : ℕ => χ₄C (n : ZMod 4)) * (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))) =
      fun d : ℕ => (w d : ℂ) := by
    ext d
    change χ₄C (d : ZMod 4) * ((ArithmeticFunction.moebius d : ℤ) : ℂ) = (w d : ℂ)
    simp [w, χ₄C_apply, mul_comm]
  have hsum1 : LSeriesSummable (fun n : ℕ => χ₄C (n : ZMod 4)) (1 + z) :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄C hs
  have hsum2 : LSeriesSummable (fun d : ℕ => (w d : ℂ)) (1 + z) := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_w_le_one n
  have hprod : LSeries (fun n : ℕ => χ₄C (n : ZMod 4)) (1 + z) *
      LSeries (fun d : ℕ => (w d : ℂ)) (1 + z) = 1 := by
    rw [← LSeries_convolution' hsum1 hsum2, ← hfun]
    have h1 := congrFun (congrArg LSeries hconv) (1 + z)
    rw [LSeries_delta] at h1
    exact h1
  have hL : DirichletCharacter.LFunction χ₄C (1 + z) = LSeries (fun n : ℕ => χ₄C (n : ZMod 4)) (1 + z) :=
    DirichletCharacter.LFunction_eq_LSeries χ₄C hs
  rw [g, hL]
  exact inv_eq_of_mul_eq_one_right hprod

private def S_D (D : ℕ) (z : ℂ) : ℂ :=
  ∑ d ∈ Ioc 0 D, (w d : ℂ) * Complex.exp (-(1 + z) * (Real.log (d : ℝ) : ℂ))

private lemma S_D_zero (D : ℕ) : S_D D 0 = ((∑ d ∈ Ioc 0 D, w d / (d : ℝ) : ℝ) : ℂ) := by
  simp only [S_D, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
  rw [add_zero, neg_one_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg,
    Real.exp_log hd_pos]
  push_cast
  ring

private lemma differentiable_S_D (D : ℕ) : Differentiable ℂ (S_D D) := by
  unfold S_D
  refine Differentiable.fun_sum fun d _ => ?_
  exact (differentiable_const _).mul
    (Complex.differentiable_exp.comp (((differentiable_const 1).add differentiable_id).neg.mul_const _))

private lemma LSeries_term_w_eq (z : ℂ) (d : ℕ) (hd : 0 < d) :
    LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d =
      (w d : ℂ) * Complex.exp (-(1 + z) * (Real.log (d : ℝ) : ℂ)) := by
  have hd0 : d ≠ 0 := hd.ne'
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  simp only [LSeries.term, if_neg hd0, div_eq_mul_inv]
  rw [← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hdC, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hdR.le, mul_comm (Complex.ofReal (Real.log (d : ℝ)))]

private lemma integral_rpow_tail_bound {x : ℝ} (hx : 0 < x) {D : ℕ} (hD : 1 ≤ D) :
    ∀ N : ℕ, D ≤ N → ∑ d ∈ Ioc D N, (d : ℝ) ^ (-1 - x) ≤ (D : ℝ) ^ (-x) / x := by
  intro N hDN
  have hstep : ∀ d ∈ Ioc D N, (d : ℝ) ^ (-1 - x) ≤
      ∫ t in ((d - 1 : ℕ) : ℝ)..(d : ℝ), t ^ (-1 - x) := by
    intro d hd
    have hd_ge : 2 ≤ d := by simp only [mem_Ioc] at hd; omega
    have hdm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-1 - x)) (Set.uIcc ((d - 1 : ℕ) : ℝ) (d : ℝ)) := by
      rw [Set.uIcc_of_le hle]
      exact fun t ht => (Real.continuousAt_rpow_const t (-1 - x) (Or.inl (lt_of_lt_of_le hdm_pos ht.1).ne')).continuousWithinAt
    have hconst : (d : ℝ) ^ (-1 - x) = ∫ _ in ((d - 1 : ℕ) : ℝ)..(d : ℝ), (d : ℝ) ^ (-1 - x) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have : (d : ℝ) - ((d - 1 : ℕ) : ℝ) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      rw [this, one_mul]
    rw [hconst]
    refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hdm_pos ht.1) ht.2 (by linarith)
  have hsum_int : ∑ d ∈ Ioc D N, ∫ t in ((d - 1 : ℕ) : ℝ)..(d : ℝ), t ^ (-1 - x) =
      ∫ t in (D : ℝ)..(N : ℝ), t ^ (-1 - x) := by
    clear hstep
    induction N, hDN using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hsplit : Ioc D (m + 1) = insert (m + 1) (Ioc D m) := by
        ext k; simp only [mem_Ioc, mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [mem_Ioc]; omega), ih]
      have h1 : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
      rw [h1, add_comm]
      refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (Nat.cast_le.mpr hm)]
        exact fun t ht => (Real.continuousAt_rpow_const t (-1 - x)
          (Or.inl (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) ht.1).ne')).continuousWithinAt
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        exact fun t ht => (Real.continuousAt_rpow_const t (-1 - x)
          (Or.inl (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) ht.1).ne')).continuousWithinAt
  have hint_eval : ∫ t in (D : ℝ)..(N : ℝ), t ^ (-1 - x) =
      ((D : ℝ) ^ (-x) - (N : ℝ) ^ (-x)) / x := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hderiv : ∀ t ∈ Set.uIcc (D : ℝ) (N : ℝ),
        HasDerivAt (fun u : ℝ => -(u ^ (-x) / x)) (t ^ (-1 - x)) t := by
      intro t ht
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hDN)] at ht
      have ht_pos : 0 < t := lt_of_lt_of_le hD_pos ht.1
      have h1 := ((Real.hasDerivAt_rpow_const (p := -x) (Or.inl ht_pos.ne')).div_const x).neg
      have heq : -(-x * t ^ (-x - 1) / x) = t ^ (-1 - x) := by
        rw [show -x - 1 = -1 - x by ring]; field_simp [hx.ne']
      rwa [heq] at h1
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-1 - x)) (Set.uIcc (D : ℝ) (N : ℝ)) := by
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hDN)]
      exact fun t ht => (Real.continuousAt_rpow_const t (-1 - x)
        (Or.inl (lt_of_lt_of_le hD_pos ht.1).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    ring
  calc ∑ d ∈ Ioc D N, (d : ℝ) ^ (-1 - x)
      ≤ ∑ d ∈ Ioc D N, ∫ t in ((d - 1 : ℕ) : ℝ)..(d : ℝ), t ^ (-1 - x) := Finset.sum_le_sum hstep
    _ = ∫ t in (D : ℝ)..(N : ℝ), t ^ (-1 - x) := hsum_int
    _ = ((D : ℝ) ^ (-x) - (N : ℝ) ^ (-x)) / x := hint_eval
    _ ≤ (D : ℝ) ^ (-x) / x := by
        have hnn : 0 ≤ (N : ℝ) ^ (-x) := Real.rpow_nonneg (Nat.cast_nonneg N) _
        exact div_le_div_of_nonneg_right (by linarith) hx.le

private lemma norm_g_sub_S_D_le {z : ℂ} (hz : 0 < z.re) {D : ℕ} (hD : 1 ≤ D) :
    ‖g z - S_D D z‖ ≤ (D : ℝ) ^ (-z.re) / z.re := by
  have hs : 1 < (1 + z).re := by simp; linarith
  have hsum : Summable (fun d : ℕ => LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d) := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hs
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_w_le_one n
  have hEq : g z - S_D D z =
      (∑' d : ℕ, LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d) -
      ∑ d ∈ range (D + 1), LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d := by
    rw [g_eq_LSeries hz, LSeries]
    congr 1
    have hsplit : range (D + 1) = insert 0 (Ioc 0 D) := by
      ext d; simp only [mem_range, mem_insert, mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
    exact Finset.sum_congr rfl fun d hd => (LSeries_term_w_eq z d (mem_Ioc.mp hd).1).symm
  rw [hEq]
  have hlim : Tendsto (fun N : ℕ =>
      (∑ d ∈ range (N + 1), LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d) -
      ∑ d ∈ range (D + 1), LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d) atTop
      (𝓝 ((∑' d : ℕ, LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d) -
        ∑ d ∈ range (D + 1), LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d)) :=
    (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub_const _
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [eventually_ge_atTop D] with N hDN
  have hsub : (∑ d ∈ range (N + 1), LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d) -
      ∑ d ∈ range (D + 1), LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d =
      ∑ d ∈ Ioc D N, LSeries.term (fun n : ℕ => (w n : ℂ)) (1 + z) d := by
    rw [← Finset.sum_Ico_eq_sub _ (by omega : D + 1 ≤ N + 1)]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d; simp only [mem_Ico, mem_Ioc]; omega
  rw [hsub]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun d hd => ?_).trans (integral_rpow_tail_bound hz hD N hDN)
  have hd_pos : 0 < d := by simp only [mem_Ioc] at hd; omega
  rw [LSeries_term_w_eq z d hd_pos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp]
  have hre : (-(1 + z) * (Real.log (d : ℝ) : ℂ)).re = Real.log (d : ℝ) * (-1 - z.re) := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.add_im, Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hre, ← Real.rpow_def_of_pos (Nat.cast_pos.mpr hd_pos)]
  calc |w d| * (d : ℝ) ^ (-1 - z.re)
      ≤ 1 * (d : ℝ) ^ (-1 - z.re) := mul_le_mul_of_nonneg_right (abs_w_le_one d) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    _ = (d : ℝ) ^ (-1 - z.re) := one_mul _

private lemma sum_rpow_prefix_bound {x : ℝ} (hx : 0 < x) {D : ℕ} (hD : 1 ≤ D) :
    ∑ d ∈ Ioc 0 D, (d : ℝ) ^ (x - 1) ≤ (D : ℝ) ^ x * (1 / x + 1 / (D : ℝ)) := by
  have hsplit : Ioc 0 D = insert D (Ioc 0 (D - 1)) := by
    ext d; simp only [mem_Ioc, mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlast : (D : ℝ) ^ (x - 1) = (D : ℝ) ^ x * (1 / (D : ℝ)) := by
    rw [Real.rpow_sub hD_pos, Real.rpow_one, div_eq_mul_inv, one_div]
  have hrest : ∑ d ∈ Ioc 0 (D - 1), (d : ℝ) ^ (x - 1) ≤ (D : ℝ) ^ x * (1 / x) := by
    by_cases hD1 : D = 1
    · subst hD1; simp; positivity
    have hD2 : 2 ≤ D := by omega
    by_cases hx1 : 1 ≤ x
    · have hstep : ∀ d ∈ Ioc 0 (D - 1), (d : ℝ) ^ (x - 1) ≤
          ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (x - 1) := by
        intro d hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
        have hle : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hcont : ContinuousOn (fun t : ℝ => t ^ (x - 1)) (Set.uIcc (d : ℝ) ((d + 1 : ℕ) : ℝ)) := by
          rw [Set.uIcc_of_le hle]
          exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
            (Or.inl (lt_of_lt_of_le hd_pos ht.1).ne')).continuousWithinAt
        have hconst : (d : ℝ) ^ (x - 1) = ∫ _ in (d : ℝ)..((d + 1 : ℕ) : ℝ), (d : ℝ) ^ (x - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
        exact Real.rpow_le_rpow hd_pos.le ht.1 (by linarith)
      have hsum_int : ∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Ioc 0 m, ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (x - 1) =
          ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (x - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have h1 : Ioc 0 1 = {1} := by ext d; simp only [mem_Ioc, mem_singleton]; omega
          rw [h1, Finset.sum_singleton]; simp
        | succ k hk ih =>
          have hs : Ioc 0 (k + 1) = insert (k + 1) (Ioc 0 k) := by
            ext d; simp only [mem_Ioc, mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp only [mem_Ioc]; omega), ih, add_comm]
          refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])]
            exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
              (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')).continuousWithinAt
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (by push_cast; linarith)]
            exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
              (Or.inl (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega : 0 < k + 1)) ht.1).ne')).continuousWithinAt
      have hint_eval : ∫ t in (1 : ℝ)..(D : ℝ), t ^ (x - 1) = ((D : ℝ) ^ x - 1) / x := by
        have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) (D : ℝ),
            HasDerivAt (fun u : ℝ => u ^ x / x) (t ^ (x - 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le (by exact_mod_cast hD)] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
          have h1 := (Real.hasDerivAt_rpow_const (p := x) (Or.inl ht_pos.ne')).div_const x
          have heq : x * t ^ (x - 1) / x = t ^ (x - 1) := by field_simp [hx.ne']
          rwa [heq] at h1
        have hcont : ContinuousOn (fun t : ℝ => t ^ (x - 1)) (Set.uIcc (1 : ℝ) (D : ℝ)) := by
          rw [Set.uIcc_of_le (by exact_mod_cast hD)]
          exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
            (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, Real.one_rpow]
        ring
      have hD1eq : ((D - 1 + 1 : ℕ) : ℝ) = (D : ℝ) := by rw [Nat.sub_add_cancel hD]
      calc ∑ d ∈ Ioc 0 (D - 1), (d : ℝ) ^ (x - 1)
          ≤ ∑ d ∈ Ioc 0 (D - 1), ∫ t in (d : ℝ)..((d + 1 : ℕ) : ℝ), t ^ (x - 1) := Finset.sum_le_sum hstep
        _ = ∫ t in (1 : ℝ)..((D - 1 + 1 : ℕ) : ℝ), t ^ (x - 1) := hsum_int (D - 1) (by omega)
        _ = ((D : ℝ) ^ x - 1) / x := by rw [hD1eq, hint_eval]
        _ ≤ (D : ℝ) ^ x * (1 / x) := by rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) hx.le
    · push Not at hx1
      have hsp : Ioc 0 (D - 1) = insert 1 (Ioc 1 (D - 1)) := by
        ext d; simp only [mem_Ioc, mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
      have hstep : ∀ d ∈ Ioc 1 (D - 1), (d : ℝ) ^ (x - 1) ≤
          ∫ t in ((d - 1 : ℕ) : ℝ)..(d : ℝ), t ^ (x - 1) := by
        intro d hd
        have hd_ge : 2 ≤ d := by simp only [mem_Ioc] at hd; omega
        have hdm_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (by omega)
        have hcont : ContinuousOn (fun t : ℝ => t ^ (x - 1)) (Set.uIcc ((d - 1 : ℕ) : ℝ) (d : ℝ)) := by
          rw [Set.uIcc_of_le hle]
          exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
            (Or.inl (lt_of_lt_of_le hdm_pos ht.1).ne')).continuousWithinAt
        have hconst : (d : ℝ) ^ (x - 1) = ∫ _ in ((d - 1 : ℕ) : ℝ)..(d : ℝ), (d : ℝ) ^ (x - 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on hle intervalIntegrable_const hcont.intervalIntegrable fun t ht => ?_
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hdm_pos ht.1) ht.2 (by linarith)
      have hsum_int : ∀ m : ℕ, 1 ≤ m →
          ∑ d ∈ Ioc 1 m, ∫ t in ((d - 1 : ℕ) : ℝ)..(d : ℝ), t ^ (x - 1) =
          ∫ t in (1 : ℝ)..(m : ℝ), t ^ (x - 1) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hs : Ioc 1 (k + 1) = insert (k + 1) (Ioc 1 k) := by
            ext d; simp only [mem_Ioc, mem_insert]; omega
          rw [hs, Finset.sum_insert (by simp only [mem_Ioc]; omega), ih]
          have h1 : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by simp
          rw [h1, add_comm]
          refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (by exact_mod_cast hk)]
            exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
              (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')).continuousWithinAt
          · refine ContinuousOn.intervalIntegrable ?_
            rw [Set.uIcc_of_le (by push_cast; linarith)]
            exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
              (Or.inl (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega : 0 < k)) ht.1).ne')).continuousWithinAt
      have hint_eval : ∫ t in (1 : ℝ)..((D - 1 : ℕ) : ℝ), t ^ (x - 1) =
          (((D - 1 : ℕ) : ℝ) ^ x - 1) / x := by
        have hderiv : ∀ t ∈ Set.uIcc (1 : ℝ) ((D - 1 : ℕ) : ℝ),
            HasDerivAt (fun u : ℝ => u ^ x / x) (t ^ (x - 1)) t := by
          intro t ht
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ D - 1))] at ht
          have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
          have h1 := (Real.hasDerivAt_rpow_const (p := x) (Or.inl ht_pos.ne')).div_const x
          have heq : x * t ^ (x - 1) / x = t ^ (x - 1) := by field_simp [hx.ne']
          rwa [heq] at h1
        have hcont : ContinuousOn (fun t : ℝ => t ^ (x - 1)) (Set.uIcc (1 : ℝ) ((D - 1 : ℕ) : ℝ)) := by
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ D - 1))]
          exact fun t ht => (Real.continuousAt_rpow_const t (x - 1)
            (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')).continuousWithinAt
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, Real.one_rpow]
        ring
      have hpow_le : ((D - 1 : ℕ) : ℝ) ^ x ≤ (D : ℝ) ^ x :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) hx.le
      calc 1 + ∑ d ∈ Ioc 1 (D - 1), (d : ℝ) ^ (x - 1)
          ≤ 1 + ∑ d ∈ Ioc 1 (D - 1), ∫ t in ((d - 1 : ℕ) : ℝ)..(d : ℝ), t ^ (x - 1) := by
            linarith [Finset.sum_le_sum hstep]
        _ = 1 + (((D - 1 : ℕ) : ℝ) ^ x - 1) / x := by rw [hsum_int (D - 1) (by omega), hint_eval]
        _ ≤ ((D - 1 : ℕ) : ℝ) ^ x / x := by
            have : (1 : ℝ) - 1 / x ≤ 0 := by
              rw [sub_nonpos, one_le_div hx]; linarith
            linarith [show 1 + (((D - 1 : ℕ) : ℝ) ^ x - 1) / x =
              ((D - 1 : ℕ) : ℝ) ^ x / x + (1 - 1 / x) by field_simp [hx.ne']; ring]
        _ ≤ (D : ℝ) ^ x * (1 / x) := by
            rw [mul_one_div]
            exact div_le_div_of_nonneg_right hpow_le hx.le
  linarith [show (D : ℝ) ^ x * (1 / x + 1 / (D : ℝ)) =
    (D : ℝ) ^ x * (1 / x) + (D : ℝ) ^ x * (1 / (D : ℝ)) by ring]

private lemma norm_S_D_le {z : ℂ} (hz : z.re < 0) {D : ℕ} (hD : 1 ≤ D) :
    ‖S_D D z‖ ≤ (D : ℝ) ^ (-z.re) * (1 / (-z.re) + 1 / (D : ℝ)) := by
  unfold S_D
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun d hd => ?_).trans (sum_rpow_prefix_bound (x := -z.re) (by linarith) hD)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Ioc.mp hd).1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
  have hre : (-(1 + z) * (Real.log (d : ℝ) : ℂ)).re = Real.log (d : ℝ) * (-z.re - 1) := by
    simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.add_im, Complex.one_im, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [hre, ← Real.rpow_def_of_pos hd_pos]
  calc |w d| * (d : ℝ) ^ (-z.re - 1)
      ≤ 1 * (d : ℝ) ^ (-z.re - 1) := mul_le_mul_of_nonneg_right (abs_w_le_one d) (Real.rpow_nonneg hd_pos.le _)
    _ = (d : ℝ) ^ (-z.re - 1) := one_mul _

/-! ### Rectangular Cauchy integral machinery -/

private def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma rectInt_eq_zero {f : ℂ → ℂ} {a b c d : ℝ}
    (hf : DifferentiableOn ℂ f (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (a + c * I) (b + d * I)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, smul_eq_mul] at h
  exact h hf

private lemma hasDerivAt_horiz_inv {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    HasDerivAt (fun u : ℝ => ((1 / 2 * Real.log (u ^ 2 + y ^ 2) : ℝ) : ℂ) -
        I * ((Real.arctan (u / y) : ℝ) : ℂ))
      ((x : ℂ) + (y : ℂ) * I)⁻¹ x := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hd1 : HasDerivAt (fun u : ℝ => 1 / 2 * Real.log (u ^ 2 + y ^ 2)) (x / (x ^ 2 + y ^ 2)) x := by
    have hq : HasDerivAt (fun u : ℝ => u ^ 2 + y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have hlog := (hq.log hpos.ne').const_mul (1 / 2)
    have heq : 1 / 2 * (2 * x / (x ^ 2 + y ^ 2)) = x / (x ^ 2 + y ^ 2) := by ring
    rwa [heq] at hlog
  have hd2 : HasDerivAt (fun u : ℝ => Real.arctan (u / y)) (y / (x ^ 2 + y ^ 2)) x := by
    have hq : HasDerivAt (fun u : ℝ => u / y) (1 / y) x := (hasDerivAt_id x).div_const y
    have ha := (Real.hasDerivAt_arctan (x / y)).comp x hq
    have heq : 1 / (1 + (x / y) ^ 2) * (1 / y) = y / (x ^ 2 + y ^ 2) := by
      field_simp [hy, hpos.ne']; ring
    rwa [heq] at ha
  have hdc1 := hd1.ofReal_comp
  have hdc2 := (hd2.ofReal_comp).const_mul I
  have hsub := hdc1.sub hdc2
  suffices hval : ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
      ((x : ℂ) + (y : ℂ) * I)⁻¹ by rwa [hval] at hsub
  have hnz : (x : ℂ) + (y : ℂ) * I ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp at him
    exact hy him
  have hsq : ((x : ℂ) + (y : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination - (y : ℂ) ^ 2 * I_sq
  have hposC : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  apply eq_inv_of_mul_eq_one_left
  push_cast
  calc (((x : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - I * ((y : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2))) *
        ((x : ℂ) + (y : ℂ) * I))
      = (((x : ℂ) + (y : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I)) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring
    _ = ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
        congr 1; simpa using hsq
    _ = 1 := div_self (by simpa using hposC)

private lemma hasDerivAt_vert_inv {x : ℝ} (hx : x ≠ 0) (y : ℝ) :
    HasDerivAt (fun v : ℝ => ((Real.arctan (v / x) : ℝ) : ℂ) -
        I * ((1 / 2 * Real.log (x ^ 2 + v ^ 2) : ℝ) : ℂ))
      ((x : ℂ) + (y : ℂ) * I)⁻¹ y := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hd1 : HasDerivAt (fun v : ℝ => Real.arctan (v / x)) (x / (x ^ 2 + y ^ 2)) y := by
    have hq : HasDerivAt (fun v : ℝ => v / x) (1 / x) y := (hasDerivAt_id y).div_const x
    have ha := (Real.hasDerivAt_arctan (y / x)).comp y hq
    have heq : 1 / (1 + (y / x) ^ 2) * (1 / x) = x / (x ^ 2 + y ^ 2) := by
      field_simp [hx, hpos.ne']
    rwa [heq] at ha
  have hd2 : HasDerivAt (fun v : ℝ => 1 / 2 * Real.log (x ^ 2 + v ^ 2)) (y / (x ^ 2 + y ^ 2)) y := by
    have hq : HasDerivAt (fun v : ℝ => x ^ 2 + v ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    have hlog := (hq.log hpos.ne').const_mul (1 / 2)
    have heq : 1 / 2 * (2 * y / (x ^ 2 + y ^ 2)) = y / (x ^ 2 + y ^ 2) := by ring
    rwa [heq] at hlog
  have hdc1 := hd1.ofReal_comp
  have hdc2 := (hd2.ofReal_comp).const_mul I
  have hsub := hdc1.sub hdc2
  suffices hval : ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) =
      ((x : ℂ) + (y : ℂ) * I)⁻¹ by rwa [hval] at hsub
  have hsq : ((x : ℂ) + (y : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I) = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by
    push_cast; linear_combination - (y : ℂ) ^ 2 * I_sq
  have hposC : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  apply eq_inv_of_mul_eq_one_left
  push_cast
  calc (((x : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) - I * ((y : ℂ) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2))) *
        ((x : ℂ) + (y : ℂ) * I))
      = (((x : ℂ) + (y : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I)) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by ring
    _ = ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) / ((x : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
        congr 1; simpa using hsq
    _ = 1 := div_self (by simpa using hposC)

private lemma rectInt_inv {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    rectInt (fun z : ℂ => z⁻¹) a b c d = 2 * Real.pi * I := by
  have hint_h : ∀ y : ℝ, y ≠ 0 →
      ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        (((1 / 2 * Real.log (b ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((Real.arctan (b / y) : ℝ) : ℂ)) -
        (((1 / 2 * Real.log (a ^ 2 + y ^ 2) : ℝ) : ℂ) - I * ((Real.arctan (a / y) : ℝ) : ℂ)) := by
    intro y hy
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_horiz_inv hy x) ?_
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x h0 => ?_
    have him := congrArg Complex.im h0; simp at him; exact hy him
  have hint_v : ∀ x : ℝ, x ≠ 0 →
      ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        (((Real.arctan (d / x) : ℝ) : ℂ) - I * ((1 / 2 * Real.log (x ^ 2 + d ^ 2) : ℝ) : ℂ)) -
        (((Real.arctan (c / x) : ℝ) : ℂ) - I * ((1 / 2 * Real.log (x ^ 2 + c ^ 2) : ℝ) : ℂ)) := by
    intro x hx
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_vert_inv hx y) ?_
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y h0 => ?_
    have hre := congrArg Complex.re h0; simp at hre; exact hx hre
  unfold rectInt
  rw [hint_h c hc.ne, hint_h d hd.ne', hint_v b hb.ne', hint_v a ha.ne]
  have h1 : Real.arctan (b / d) + Real.arctan (d / b) = Real.pi / 2 := by
    have hpos : 0 < b / d := div_pos hb hd
    have hinv : (b / d)⁻¹ = d / b := inv_div b d
    have := Real.arctan_inv_of_pos hpos
    rw [hinv] at this; linarith
  have h2 : Real.arctan ((-a) / d) + Real.arctan (d / (-a)) = Real.pi / 2 := by
    have hpos : 0 < (-a) / d := div_pos (neg_pos.mpr ha) hd
    have hinv : ((-a) / d)⁻¹ = d / (-a) := inv_div (-a) d
    have := Real.arctan_inv_of_pos hpos
    rw [hinv] at this; linarith
  have h3 : Real.arctan (b / (-c)) + Real.arctan ((-c) / b) = Real.pi / 2 := by
    have hpos : 0 < b / (-c) := div_pos hb (neg_pos.mpr hc)
    have hinv : (b / (-c))⁻¹ = (-c) / b := inv_div b (-c)
    have := Real.arctan_inv_of_pos hpos
    rw [hinv] at this; linarith
  have h4 : Real.arctan ((-a) / (-c)) + Real.arctan ((-c) / (-a)) = Real.pi / 2 := by
    have hpos : 0 < (-a) / (-c) := div_pos (neg_pos.mpr ha) (neg_pos.mpr hc)
    have hinv : ((-a) / (-c))⁻¹ = (-c) / (-a) := inv_div (-a) (-c)
    have := Real.arctan_inv_of_pos hpos
    rw [hinv] at this; linarith
  have hn1 : Real.arctan (b / c) = -Real.arctan (b / (-c)) := by
    rw [← Real.arctan_neg, div_neg, neg_neg]
  have hn2 : Real.arctan (a / c) = Real.arctan ((-a) / (-c)) := by
    rw [neg_div_neg_eq]
  have hn3 : Real.arctan (a / d) = -Real.arctan ((-a) / d) := by
    rw [← Real.arctan_neg, neg_div, neg_neg]
  have hn4 : Real.arctan (c / b) = -Real.arctan ((-c) / b) := by
    rw [← Real.arctan_neg, neg_div, neg_neg]
  have hn5 : Real.arctan (d / a) = -Real.arctan (d / (-a)) := by
    rw [← Real.arctan_neg, div_neg, neg_neg]
  have hn6 : Real.arctan (c / a) = Real.arctan ((-c) / (-a)) := by
    rw [neg_div_neg_eq]
  rw [hn1, hn2, hn3, hn4, hn5, hn6]
  have hsum_real : Real.arctan (b / (-c)) + Real.arctan ((-c) / b) +
      (Real.arctan ((-a) / (-c)) + Real.arctan ((-c) / (-a))) +
      (Real.arctan (b / d) + Real.arctan (d / b)) +
      (Real.arctan ((-a) / d) + Real.arctan (d / (-a))) = 2 * Real.pi := by
    linarith
  have hsumC : ((Real.arctan (b / (-c)) + Real.arctan ((-c) / b) +
      (Real.arctan ((-a) / (-c)) + Real.arctan ((-c) / (-a))) +
      (Real.arctan (b / d) + Real.arctan (d / b)) +
      (Real.arctan ((-a) / d) + Real.arctan (d / (-a))) : ℝ) : ℂ) = 2 * Real.pi := by
    exact_mod_cast hsum_real
  push_cast at hsumC ⊢
  linear_combination I * hsumC - (1 / 2 : ℂ) * ((Real.log (b ^ 2 + d ^ 2) : ℂ) -
    (Real.log (b ^ 2 + c ^ 2) : ℂ) - (Real.log (a ^ 2 + d ^ 2) : ℂ) +
    (Real.log (a ^ 2 + c ^ 2) : ℂ)) * I_sq

private lemma rectInt_cauchy_zero {F : ℂ → ℂ} {a b c d : ℝ}
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (hF : DifferentiableOn ℂ F (Set.uIcc a b ×ℂ Set.uIcc c d)) :
    rectInt (fun z => F z * z⁻¹) a b c d = 2 * Real.pi * I * F 0 := by
  have hmem : Set.uIcc a b ×ℂ Set.uIcc c d ∈ 𝓝 (0 : ℂ) := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    refine Filter.mem_of_superset
      ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds
        ⟨⟨by simpa using ha, by simpa using hb⟩, ⟨by simpa using hc, by simpa using hd⟩⟩) ?_
    intro z hz
    exact ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hdslope : DifferentiableOn ℂ (dslope F 0) (Set.uIcc a b ×ℂ Set.uIcc c d) :=
    (Complex.differentiableOn_dslope hmem).mpr hF
  have hzero : rectInt (dslope F 0) a b c d = 0 := rectInt_eq_zero hdslope
  have hF_cont : ContinuousOn F (Set.uIcc a b ×ℂ Set.uIcc c d) := hF.continuousOn
  have h_eq_off : ∀ z : ℂ, z ≠ 0 → dslope F 0 z = F z * z⁻¹ - F 0 * z⁻¹ := by
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field, sub_zero, sub_div, div_eq_mul_inv, div_eq_mul_inv]
  have hcont_h : ∀ y : ℝ, y ≠ 0 → y ∈ Set.uIcc c d →
      IntervalIntegrable (fun x : ℝ => F (x + y * I) * (x + y * I)⁻¹) volume a b := by
    intro y hy hycd
    have hmap : Continuous (fun u : ℝ => (u : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    refine ContinuousOn.intervalIntegrable ?_
    refine (hF_cont.comp hmap.continuousOn fun u hu => ⟨by simpa using hu, by simpa using hycd⟩).mul ?_
    exact (Continuous.inv₀ hmap fun u h0 => by have him := congrArg Complex.im h0; simp at him; exact hy him).continuousOn
  have hcont_v : ∀ x : ℝ, x ≠ 0 → x ∈ Set.uIcc a b →
      IntervalIntegrable (fun y : ℝ => F (x + y * I) * (x + y * I)⁻¹) volume c d := by
    intro x hx hxab
    have hmap : Continuous (fun v : ℝ => (x : ℂ) + (v : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine ContinuousOn.intervalIntegrable ?_
    refine (hF_cont.comp hmap.continuousOn fun v hv => ⟨by simpa using hxab, by simpa using hv⟩).mul ?_
    exact (Continuous.inv₀ hmap fun v h0 => by have hre := congrArg Complex.re h0; simp at hre; exact hx hre).continuousOn
  have hinv_h : ∀ y : ℝ, y ≠ 0 →
      IntervalIntegrable (fun x : ℝ => F 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume a b := by
    intro y hy
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x h0 => ?_)
    have him := congrArg Complex.im h0; simp at him; exact hy him
  have hinv_v : ∀ x : ℝ, x ≠ 0 →
      IntervalIntegrable (fun y : ℝ => F 0 * ((x : ℂ) + (y : ℂ) * I)⁻¹) volume c d := by
    intro x hx
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Continuous.inv₀ (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun y h0 => ?_)
    have hre := congrArg Complex.re h0; simp at hre; exact hx hre
  have hsplit_h : ∀ y : ℝ, y ≠ 0 → y ∈ Set.uIcc c d →
      (∫ x : ℝ in a..b, dslope F 0 (x + y * I)) =
        (∫ x : ℝ in a..b, F (x + y * I) * (x + y * I)⁻¹) -
        F 0 * (∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y hy hycd
    have hcongr : ∀ x : ℝ, dslope F 0 (x + y * I) = F (x + y * I) * (x + y * I)⁻¹ - F 0 * (x + y * I)⁻¹ := by
      intro x; exact h_eq_off _ (fun h0 => by have him := congrArg Complex.im h0; simp at him; exact hy him)
    simp_rw [hcongr]
    rw [intervalIntegral.integral_sub (hcont_h y hy hycd) (hinv_h y hy),
      intervalIntegral.integral_const_mul]
  have hsplit_v : ∀ x : ℝ, x ≠ 0 → x ∈ Set.uIcc a b →
      (∫ y : ℝ in c..d, dslope F 0 (x + y * I)) =
        (∫ y : ℝ in c..d, F (x + y * I) * (x + y * I)⁻¹) -
        F 0 * (∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro x hx hxab
    have hcongr : ∀ y : ℝ, dslope F 0 (x + y * I) = F (x + y * I) * (x + y * I)⁻¹ - F 0 * (x + y * I)⁻¹ := by
      intro y; exact h_eq_off _ (fun h0 => by have hre := congrArg Complex.re h0; simp at hre; exact hx hre)
    simp_rw [hcongr]
    rw [intervalIntegral.integral_sub (hcont_v x hx hxab) (hinv_v x hx),
      intervalIntegral.integral_const_mul]
  unfold rectInt at hzero ⊢
  rw [hsplit_h c hc.ne Set.left_mem_uIcc, hsplit_h d hd.ne' Set.right_mem_uIcc,
    hsplit_v b hb.ne' Set.right_mem_uIcc, hsplit_v a ha.ne Set.left_mem_uIcc] at hzero
  have hinv_val := rectInt_inv ha hb hc hd
  unfold rectInt at hinv_val
  linear_combination hzero + F 0 * hinv_val

/-! ### Newman kernel estimates and main theorem -/

private def K_ker (D : ℕ) (T : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (z * (Real.log (D : ℝ) : ℂ)) * (1 + z ^ 2 / (T : ℂ) ^ 2)

private lemma K_ker_zero (D : ℕ) (T : ℝ) : K_ker D T 0 = 1 := by
  simp [K_ker]

private lemma differentiable_K_ker (D : ℕ) (T : ℝ) : Differentiable ℂ (K_ker D T) := by
  unfold K_ker
  exact (Complex.differentiable_exp.comp (differentiable_id.mul_const _)).mul
    ((differentiable_const 1).add ((differentiable_id.pow 2).div_const _))

private lemma norm_exp_logD {D : ℕ} (hD : 1 ≤ D) (z : ℂ) :
    ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ = (D : ℝ) ^ z.re := by
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Complex.norm_exp, Real.rpow_def_of_pos hD_pos]
  congr 1
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_comm]

private lemma norm_ker_horiz {T : ℝ} (hT : 0 < T) {x y : ℝ} (hy : |y| = T) :
    ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (T : ℂ) ^ 2) * ((x : ℂ) + (y : ℂ) * I)⁻¹‖ ≤
      2 * |x| / T ^ 2 := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hy2 : y ^ 2 = T ^ 2 := by rw [← sq_abs, hy]
  have hnz : z ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp [z] at him; rw [him, abs_zero] at hy; linarith
  have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  have hfac : (1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹ = (z ^ 2 + (T : ℂ) ^ 2) / ((T : ℂ) ^ 2 * z) := by
    field_simp [hT0, hnz]; ring
  rw [hfac, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
  have hnum_sq : ‖z ^ 2 + (T : ℂ) ^ 2‖ ^ 2 = x ^ 2 * (x ^ 2 + 4 * T ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq]
    have hre : (z ^ 2 + (T : ℂ) ^ 2).re = x ^ 2 := by
      simp [z, sq]; linarith
    have him : (z ^ 2 + (T : ℂ) ^ 2).im = 2 * x * y := by
      simp [z, sq]; ring
    rw [Complex.normSq_apply, hre, him]
    have : (2 * x * y) * (2 * x * y) = 4 * x ^ 2 * y ^ 2 := by ring
    rw [this, hy2]; ring
  have hz_sq : ‖z‖ ^ 2 = x ^ 2 + T ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [z]; rw [← sq, ← sq, hy2]
  have hnum_le : ‖z ^ 2 + (T : ℂ) ^ 2‖ ≤ 2 * |x| * ‖z‖ := by
    have h1 : ‖z ^ 2 + (T : ℂ) ^ 2‖ ^ 2 ≤ (2 * |x| * ‖z‖) ^ 2 := by
      rw [hnum_sq, mul_pow, mul_pow, sq_abs, hz_sq]
      nlinarith [sq_nonneg x, sq_nonneg T]
    have hnn : 0 ≤ 2 * |x| * ‖z‖ := by positivity
    nlinarith [h1, hnn, norm_nonneg (z ^ 2 + (T : ℂ) ^ 2)]
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hT) (norm_pos_iff.mpr hnz)) (sq_pos_of_pos hT)]
  nlinarith [sq_pos_of_pos hT]

private lemma norm_ker_vert {T : ℝ} (hT : 0 < T) {x y : ℝ} (hx : |x| = T) (hy : |y| ≤ T) :
    ‖(1 + ((x : ℂ) + (y : ℂ) * I) ^ 2 / (T : ℂ) ^ 2) * ((x : ℂ) + (y : ℂ) * I)⁻¹‖ ≤ 3 / T := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hz_ge : T ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z
    simpa [z, hx] using this
  have hz_sq : ‖z‖ ^ 2 ≤ 2 * T ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hx2 : x ^ 2 = T ^ 2 := by rw [← sq_abs, hx]
    have hy2 : y ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    simp [z]; nlinarith
  have h1 : ‖1 + z ^ 2 / (T : ℂ) ^ 2‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have : ‖z‖ ^ 2 / T ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hT)]; linarith
    linarith
  rw [norm_mul, norm_inv]
  have hinv : ‖z‖⁻¹ ≤ T⁻¹ := inv_anti₀ hT hz_ge
  calc ‖1 + z ^ 2 / (T : ℂ) ^ 2‖ * ‖z‖⁻¹
      ≤ 3 * T⁻¹ := mul_le_mul h1 hinv (inv_nonneg.mpr (norm_nonneg z)) (by norm_num)
    _ = 3 / T := by rw [div_eq_mul_inv]

private lemma norm_ker_left_vert {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδT : δ ≤ T) {y : ℝ} (hy : |y| ≤ T) :
    ‖(1 + ((-δ : ℂ) + (y : ℂ) * I) ^ 2 / (T : ℂ) ^ 2) * ((-δ : ℂ) + (y : ℂ) * I)⁻¹‖ ≤ 3 / δ := by
  set z : ℂ := (-δ : ℂ) + (y : ℂ) * I
  have hz_ge : δ ≤ ‖z‖ := by
    have := Complex.abs_re_le_norm z
    simpa [z, abs_of_pos hδ] using this
  have hz_sq : ‖z‖ ^ 2 ≤ 2 * T ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hy2 : y ^ 2 ≤ T ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
    simp [z]; nlinarith
  have h1 : ‖1 + z ^ 2 / (T : ℂ) ^ 2‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hT]
    have : ‖z‖ ^ 2 / T ^ 2 ≤ 2 := by rw [div_le_iff₀ (sq_pos_of_pos hT)]; linarith
    linarith
  rw [norm_mul, norm_inv]
  calc ‖1 + z ^ 2 / (T : ℂ) ^ 2‖ * ‖z‖⁻¹
      ≤ 3 * δ⁻¹ := mul_le_mul h1 (inv_anti₀ hδ hz_ge) (inv_nonneg.mpr (norm_nonneg z)) (by norm_num)
    _ = 3 / δ := by rw [div_eq_mul_inv]

private lemma exists_strip_bound (T : ℝ) (hT : 0 < T) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ T / 2 ∧
      ∃ M : ℝ, 1 ≤ M ∧
        (∀ z ∈ Set.Icc (-δ₀) T ×ℂ Set.Icc (-T) T,
          DirichletCharacter.LFunction χ₄C (1 + z) ≠ 0 ∧ ‖g z‖ ≤ M) := by
  let K : Set ℂ := Set.Icc 0 T ×ℂ Set.Icc (-T) T
  let U : Set ℂ := {z : ℂ | DirichletCharacter.LFunction χ₄C (1 + z) ≠ 0}
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hL_cont : Continuous (fun z : ℂ => DirichletCharacter.LFunction χ₄C (1 + z)) :=
    (DirichletCharacter.differentiable_LFunction χ₄C_ne_one).continuous.comp (continuous_const.add continuous_id)
  have hU_open : IsOpen U := isOpen_ne.preimage hL_cont
  have hKU : K ⊆ U := fun z hz => LFunction_χ₄C_ne_zero_of_nonneg_re hz.1.1
  obtain ⟨r, hr_pos, hr_sub⟩ := hK_comp.exists_thickening_subset_open hU_open hKU
  let δ₀ : ℝ := min (T / 2) (r / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hδ₀_le : δ₀ ≤ T / 2 := min_le_left _ _
  have hsubU : Set.Icc (-δ₀) T ×ℂ Set.Icc (-T) T ⊆ U := by
    intro z hz
    apply hr_sub
    rw [Metric.mem_thickening_iff]
    refine ⟨((max (0 : ℝ) z.re : ℝ) : ℂ) + (z.im : ℂ) * I, ?_, ?_⟩
    · refine ⟨⟨by simp, by simp [hT.le, hz.1.2]⟩, ⟨by simp [hz.2.1], by simp [hz.2.2]⟩⟩
    · rw [Complex.dist_eq]
      have hdiff : z - (((max (0 : ℝ) z.re : ℝ) : ℂ) + (z.im : ℂ) * I) = ((z.re - max (0 : ℝ) z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [hdiff, Complex.norm_real, Real.norm_eq_abs]
      have hle : |z.re - max (0 : ℝ) z.re| ≤ δ₀ := by
        by_cases h0 : 0 ≤ z.re
        · rw [max_eq_right h0, sub_self, abs_zero]; exact hδ₀_pos.le
        · push Not at h0
          rw [max_eq_left h0.le, sub_zero, abs_of_neg h0]
          linarith [hz.1.1]
      exact lt_of_le_of_lt hle (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  have hg_cont : ContinuousOn g (Set.Icc (-δ₀) T ×ℂ Set.Icc (-T) T) :=
    fun z hz => ((hL_cont.continuousAt.inv₀ (hsubU hz)).continuousWithinAt)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn hg_cont
  refine ⟨δ₀, hδ₀_pos, hδ₀_le, max 1 M0, le_max_left _ _, fun z hz =>
    ⟨hsubU hz, (hM0 z hz).trans (le_max_right _ _)⟩⟩

private lemma g_differentiableOn_strip {δ T : ℝ}
    (hne : ∀ z ∈ Set.uIcc (-δ) T ×ℂ Set.uIcc (-T) T, DirichletCharacter.LFunction χ₄C (1 + z) ≠ 0) :
    DifferentiableOn ℂ g (Set.uIcc (-δ) T ×ℂ Set.uIcc (-T) T) := by
  intro z hz
  have hd : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunction χ₄C (1 + w)) z :=
    ((DirichletCharacter.differentiable_LFunction χ₄C_ne_one) (1 + z)).comp z
      ((differentiableAt_const 1).add differentiableAt_id)
  exact (hd.inv (hne z hz)).differentiableWithinAt

private lemma newman_three_rect_identity {T δ : ℝ} (_hT : 1 ≤ T) (hδ : 0 < δ) (hδT : δ ≤ T / 2)
    (hne : ∀ z ∈ Set.Icc (-δ) T ×ℂ Set.Icc (-T) T, DirichletCharacter.LFunction χ₄C (1 + z) ≠ 0)
    (D : ℕ) :
    2 * Real.pi * I * (g 0 - S_D D 0) =
      (∫ x : ℝ in (-δ)..0, g (x + (-T) * I) * K_ker D T (x + (-T) * I) * (x + (-T) * I)⁻¹) -
      (∫ x : ℝ in (-δ)..0, g (x + T * I) * K_ker D T (x + T * I) * (x + T * I)⁻¹) -
      I * (∫ y : ℝ in (-T)..T, g ((-δ) + y * I) * K_ker D T ((-δ) + y * I) * ((-δ) + y * I)⁻¹) -
      ((∫ x : ℝ in (-T)..0, S_D D (x + (-T) * I) * K_ker D T (x + (-T) * I) * (x + (-T) * I)⁻¹) -
       (∫ x : ℝ in (-T)..0, S_D D (x + T * I) * K_ker D T (x + T * I) * (x + T * I)⁻¹) -
       I * (∫ y : ℝ in (-T)..T, S_D D ((-T) + y * I) * K_ker D T ((-T) + y * I) * ((-T) + y * I)⁻¹)) +
      ((∫ x : ℝ in (0 : ℝ)..T, (g (x + (-T) * I) - S_D D (x + (-T) * I)) *
          K_ker D T (x + (-T) * I) * (x + (-T) * I)⁻¹) -
       (∫ x : ℝ in (0 : ℝ)..T, (g (x + T * I) - S_D D (x + T * I)) *
          K_ker D T (x + T * I) * (x + T * I)⁻¹) +
       I * (∫ y : ℝ in (-T)..T, (g (T + y * I) - S_D D (T + y * I)) *
          K_ker D T (T + y * I) * (T + y * I)⁻¹)) := by
  let ε : ℝ := T / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt : ε < T := by dsimp [ε]; linarith
  have hg_diff_full : DifferentiableOn ℂ g (Set.Icc (-δ) T ×ℂ Set.Icc (-T) T) := by
    have h1 : Set.uIcc (-δ) T ×ℂ Set.uIcc (-T) T = Set.Icc (-δ) T ×ℂ Set.Icc (-T) T := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    rw [← h1]; exact g_differentiableOn_strip (by rwa [h1])
  have hK_diff : Differentiable ℂ (K_ker D T) := differentiable_K_ker D T
  have hS_diff : Differentiable ℂ (S_D D) := differentiable_S_D D
  -- Rectangle 1: [-δ, ε] × [-T, T] for g * K_ker
  have hR1 : rectInt (fun z => g z * K_ker D T z * z⁻¹) (-δ) ε (-T) T = 2 * Real.pi * I * g 0 := by
    have hsub : Set.uIcc (-δ) ε ×ℂ Set.uIcc (-T) T ⊆ Set.Icc (-δ) T ×ℂ Set.Icc (-T) T := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      intro z hz; exact ⟨⟨hz.1.1, hz.1.2.trans hε_lt.le⟩, hz.2⟩
    have h := rectInt_cauchy_zero (F := fun z => g z * K_ker D T z) (a := -δ) (b := ε) (c := -T) (d := T)
      (by linarith) hε_pos (by linarith) (by linarith)
      ((hg_diff_full.mono hsub).mul hK_diff.differentiableOn)
    simpa [K_ker_zero] using h
  -- Rectangle 2: [-T, ε] × [-T, T] for S_D * K_ker
  have hR2 : rectInt (fun z => S_D D z * K_ker D T z * z⁻¹) (-T) ε (-T) T = 2 * Real.pi * I * S_D D 0 := by
    have h := rectInt_cauchy_zero (F := fun z => S_D D z * K_ker D T z) (a := -T) (b := ε) (c := -T) (d := T)
      (by linarith) hε_pos (by linarith) (by linarith)
      (hS_diff.mul hK_diff).differentiableOn
    simpa [K_ker_zero] using h
  -- Rectangle 3: [ε, T] × [-T, T] for (g - S_D) * K_ker * inv
  have hR3 : rectInt (fun z => (g z - S_D D z) * K_ker D T z * z⁻¹) ε T (-T) T = 0 := by
    refine rectInt_eq_zero ?_
    have hsub : Set.uIcc ε T ×ℂ Set.uIcc (-T) T ⊆ Set.Icc (-δ) T ×ℂ Set.Icc (-T) T := by
      rw [Set.uIcc_of_le hε_lt.le, Set.uIcc_of_le (by linarith)]
      intro z hz; exact ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
    refine (((hg_diff_full.mono hsub).sub hS_diff.differentiableOn).mul hK_diff.differentiableOn).mul ?_
    intro z hz
    rw [Set.uIcc_of_le hε_lt.le] at hz
    have hnz : z ≠ 0 := by
      intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith [hz.1.1]
    exact (differentiableAt_id.inv hnz).differentiableWithinAt
  -- Continuity helpers for splitting integrals at 0 and ε
  have hcont_g_h : ∀ y : ℝ, y ≠ 0 → y ∈ Set.Icc (-T) T →
      ContinuousOn (fun x : ℝ => g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) (Set.Icc (-δ) T) := by
    intro y hy hyT
    have hmap : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    refine ((hg_diff_full.continuousOn.comp hmap.continuousOn fun x hx => ⟨by simpa using hx, by simpa using hyT⟩).mul
      (hK_diff.continuous.comp hmap).continuousOn).mul ?_
    exact (Continuous.inv₀ hmap fun x h0 => by have him := congrArg Complex.im h0; simp at him; exact hy him).continuousOn
  have hcont_S_h : ∀ y : ℝ, y ≠ 0 →
      Continuous (fun x : ℝ => S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) := by
    intro y hy
    have hmap : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * I) :=
      Complex.continuous_ofReal.add continuous_const
    exact ((hS_diff.continuous.comp hmap).mul (hK_diff.continuous.comp hmap)).mul
      (Continuous.inv₀ hmap fun x h0 => by have him := congrArg Complex.im h0; simp at him; exact hy him)
  have hcont_g_v : ContinuousOn (fun y : ℝ => g (ε + y * I) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹) (Set.Icc (-T) T) := by
    have hmap : Continuous (fun y : ℝ => (ε : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    refine ((hg_diff_full.continuousOn.comp hmap.continuousOn fun y hy =>
      ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hy⟩).mul
      (hK_diff.continuous.comp hmap).continuousOn).mul ?_
    exact (Continuous.inv₀ hmap fun y h0 => by have hre := congrArg Complex.re h0; simp at hre; linarith).continuousOn
  have hcont_S_v : Continuous (fun y : ℝ => S_D D (ε + y * I) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹) := by
    have hmap : Continuous (fun y : ℝ => (ε : ℂ) + (y : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ((hS_diff.continuous.comp hmap).mul (hK_diff.continuous.comp hmap)).mul
      (Continuous.inv₀ hmap fun y h0 => by have hre := congrArg Complex.re h0; simp at hre; linarith)
  -- Split horizontal integrals on y = ±T
  have hsplit_g : ∀ y : ℝ, y ≠ 0 → y ∈ Set.Icc (-T) T →
      (∫ x : ℝ in (-δ)..ε, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) =
      (∫ x : ℝ in (-δ)..0, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) +
      (∫ x : ℝ in (0 : ℝ)..ε, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) := by
    intro y hy hyT
    symm
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · refine ((hcont_g_h y hy hyT).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by linarith)]; intro x hx; exact ⟨hx.1, by linarith [hx.2]⟩
    · refine ((hcont_g_h y hy hyT).mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le hε_pos.le]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsplit_S : ∀ y : ℝ, y ≠ 0 →
      (∫ x : ℝ in (-T)..ε, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) =
      (∫ x : ℝ in (-T)..0, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) +
      (∫ x : ℝ in (0 : ℝ)..ε, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) := by
    intro y hy
    symm
    exact intervalIntegral.integral_add_adjacent_intervals
      ((hcont_S_h y hy).intervalIntegrable _ _) ((hcont_S_h y hy).intervalIntegrable _ _)
  have hcomb_h : ∀ y : ℝ, y ≠ 0 → y ∈ Set.Icc (-T) T →
      (∫ x : ℝ in (0 : ℝ)..ε, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) -
      (∫ x : ℝ in (0 : ℝ)..ε, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) +
      (∫ x : ℝ in ε..T, (g (x + y * I) - S_D D (x + y * I)) * K_ker D T (x + y * I) * (x + y * I)⁻¹) =
      ∫ x : ℝ in (0 : ℝ)..T, (g (x + y * I) - S_D D (x + y * I)) * K_ker D T (x + y * I) * (x + y * I)⁻¹ := by
    intro y hy hyT
    have hint_g0ε : IntervalIntegrable (fun x : ℝ => g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) volume 0 ε :=
      ((hcont_g_h y hy hyT).mono (by rw [Set.uIcc_of_le hε_pos.le]; intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
    have hint_S0ε : IntervalIntegrable (fun x : ℝ => S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) volume 0 ε :=
      (hcont_S_h y hy).intervalIntegrable _ _
    have hsub0ε : (∫ x : ℝ in (0 : ℝ)..ε, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) -
        (∫ x : ℝ in (0 : ℝ)..ε, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) =
        ∫ x : ℝ in (0 : ℝ)..ε, (g (x + y * I) - S_D D (x + y * I)) * K_ker D T (x + y * I) * (x + y * I)⁻¹ := by
      rw [← intervalIntegral.integral_sub hint_g0ε hint_S0ε]
      refine intervalIntegral.integral_congr fun x _ => by ring
    rw [hsub0ε]
    refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
    · have h1 := hint_g0ε.sub hint_S0ε
      refine h1.congr_ae (Filter.Eventually.of_forall fun x => by ring)
    · have hint_gεT : IntervalIntegrable (fun x : ℝ => g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) volume ε T :=
        ((hcont_g_h y hy hyT).mono (by rw [Set.uIcc_of_le hε_lt.le]; intro x hx; exact ⟨by linarith [hx.1], hx.2⟩)).intervalIntegrable
      have hint_SεT : IntervalIntegrable (fun x : ℝ => S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹) volume ε T :=
        (hcont_S_h y hy).intervalIntegrable _ _
      exact (hint_gεT.sub hint_SεT).congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hcomb_v : (∫ y : ℝ in (-T)..T, g (ε + y * I) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹) -
      (∫ y : ℝ in (-T)..T, S_D D (ε + y * I) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹) =
      ∫ y : ℝ in (-T)..T, (g (ε + y * I) - S_D D (ε + y * I)) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹ := by
    have hint_g : IntervalIntegrable (fun y : ℝ => g (ε + y * I) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹) volume (-T) T :=
      (hcont_g_v.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
    have hint_S : IntervalIntegrable (fun y : ℝ => S_D D (ε + y * I) * K_ker D T (ε + y * I) * (ε + y * I)⁻¹) volume (-T) T :=
      hcont_S_v.intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub hint_g hint_S]
    refine intervalIntegral.integral_congr fun y _ => by ring
  unfold rectInt at hR1 hR2 hR3
  have hnegT_mem : -T ∈ Set.Icc (-T) T := ⟨le_rfl, by linarith⟩
  have hposT_mem : T ∈ Set.Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hbot := hcomb_h (-T) (by linarith) hnegT_mem
  have htop := hcomb_h T (by linarith) hposT_mem
  rw [hsplit_g (-T) (by linarith) hnegT_mem, hsplit_g T (by linarith) hposT_mem] at hR1
  rw [hsplit_S (-T) (by linarith), hsplit_S T (by linarith)] at hR2
  dsimp only at hR1 hR2 hR3
  simp only [Complex.ofReal_neg] at hR1 hR2 hR3 hbot htop ⊢
  linear_combination -hR1 + hR2 - hR3 + hbot - htop + I * hcomb_v

private lemma norm_integral_Icc_bound {f : ℝ → ℂ} {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Ioo a b, ‖f x‖ ≤ C) :
    ‖∫ x in a..b, f x‖ ≤ C * (b - a) := by
  have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc a b → ‖f x‖ ≤ C := by
    rw [Set.uIoc_of_le hab]
    have hne : ∀ᵐ x ∂volume, x ≠ b := by
      rw [ae_iff]; simp
    filter_upwards [hne] with x hxb hx
    exact hf x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩
  have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  simpa [abs_of_nonneg (sub_nonneg.mpr hab)] using h

private lemma h3_proof : OMA.R_mo_216198_R2.H3 := by
  dsimp only [OMA.R_mo_216198_R2.H3]
  change Tendsto (fun D : ℕ => ∑ d ∈ Ioc 0 D, w d / (d : ℝ)) atTop (𝓝 (4 / Real.pi))
  rw [Metric.tendsto_atTop]
  intro η hη
  let T : ℝ := max 1 (12 / η)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT_pos : 0 < T := by linarith
  have hT_eta : 12 / η ≤ T := le_max_right _ _
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le, M, hM1, hstrip⟩ := exists_strip_bound T hT_pos
  let δ : ℝ := min δ₀ (min 1 (T / (4 * M)))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (lt_min zero_lt_one (by positivity))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_half : δ ≤ T / 2 := hδ_le_δ₀.trans hδ₀_le
  have hδ_M : δ ≤ T / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  have hstrip' : ∀ z ∈ Set.Icc (-δ) T ×ℂ Set.Icc (-T) T,
      DirichletCharacter.LFunction χ₄C (1 + z) ≠ 0 ∧ ‖g z‖ ≤ M := by
    intro z hz
    exact hstrip z ⟨⟨by linarith [hz.1.1], hz.1.2⟩, hz.2⟩
  -- Eventually 10 / D < η and (6 * M * T / δ) * D ^ (-δ) < η
  have hD1 : ∀ᶠ D : ℕ in atTop, 10 / (D : ℝ) < η := by
    have hlim : Tendsto (fun D : ℕ => (10 : ℝ) / (D : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact hlim.eventually (gt_mem_nhds hη)
  have hD2 : ∀ᶠ D : ℕ in atTop, (6 * M * T / δ) * (D : ℝ) ^ (-δ) < η := by
    have hpow : Tendsto (fun D : ℕ => (D : ℝ) ^ (-δ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun D : ℕ => (6 * M * T / δ) * (D : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      simpa using hpow.const_mul (6 * M * T / δ)
    exact hlim.eventually (gt_mem_nhds hη)
  obtain ⟨D0, hD0⟩ := Filter.eventually_atTop.mp (hD1.and (hD2.and (eventually_ge_atTop 1)))
  refine ⟨D0, fun D hDD0 => ?_⟩
  obtain ⟨hD_eta1, hD_eta2, hD_ge1⟩ := hD0 D hDD0
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hid := newman_three_rect_identity hT1 hδ_pos hδ_le_half (fun z hz => (hstrip' z hz).1) D
  -- Bound each of the 9 terms!
  -- 1 & 2: Left horizontal g on [-δ, 0], y = ±T
  have h_lg : ∀ y : ℝ, |y| = T →
      ‖∫ x : ℝ in (-δ)..0, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹‖ ≤ 1 / (2 * T) := by
    intro y hy
    have hbound : ‖∫ x : ℝ in (-δ)..0, g (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹‖ ≤
        (M * (2 * δ / T ^ 2)) * (0 - (-δ)) := by
      refine norm_integral_Icc_bound (by linarith) fun x hx => ?_
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_mem : z ∈ Set.Icc (-δ) T ×ℂ Set.Icc (-T) T := by
        have hy_le : -T ≤ y ∧ y ≤ T := abs_le.mp hy.le
        exact ⟨⟨by simp [z]; linarith [hx.1], by simp [z]; linarith [hx.2]⟩, ⟨by simp [z, hy_le.1], by simp [z, hy_le.2]⟩⟩
      have hgM : ‖g z‖ ≤ M := (hstrip' z hz_mem).2
      have hre : z.re = x := by simp [z]
      have hexp : ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ ≤ 1 := by
        rw [norm_exp_logD hD_ge1, hre]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hD_ge1) hx.2.le
      have hker := norm_ker_horiz hT_pos hy (x := x)
      have hxk : |x| ≤ δ := by rw [abs_of_neg hx.2]; linarith [hx.1]
      have hker' : ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖ ≤ 2 * δ / T ^ 2 :=
        hker.trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg T))
      rw [K_ker, mul_assoc, mul_assoc, norm_mul, norm_mul]
      calc ‖g z‖ * (‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ * ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖)
          ≤ M * (1 * (2 * δ / T ^ 2)) :=
            mul_le_mul hgM (mul_le_mul hexp hker' (norm_nonneg _) zero_le_one) (by positivity) (by linarith)
        _ = M * (2 * δ / T ^ 2) := by rw [one_mul]
    refine hbound.trans ?_
    have h4M : 4 * M * δ ≤ T := by
      have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).mp hδ_M
      linarith
    have h4Mδ : 4 * M * δ * δ ≤ T := by
      calc 4 * M * δ * δ ≤ T * 1 := mul_le_mul h4M hδ_le_one hδ_pos.le hT_pos.le
        _ = T := mul_one T
    have h2 : M * (2 * δ / T ^ 2) * (0 - (-δ)) = (2 * M * δ * δ) / T ^ 2 := by ring
    rw [h2, div_le_div_iff₀ (sq_pos_of_pos hT_pos) (by positivity)]
    nlinarith [h4Mδ, hT_pos]
  -- 3: Left vertical g at x = -δ, y ∈ [-T, T]
  have h_lvg : ‖I * (∫ y : ℝ in (-T)..T, g ((-δ) + y * I) * K_ker D T ((-δ) + y * I) * ((-δ) + y * I)⁻¹)‖ ≤
      (6 * M * T / δ) * (D : ℝ) ^ (-δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ y : ℝ in (-T)..T, g ((-δ) + y * I) * K_ker D T ((-δ) + y * I) * ((-δ) + y * I)⁻¹‖ ≤
        (M * (D : ℝ) ^ (-δ) * (3 / δ)) * (T - (-T)) := by
      refine norm_integral_Icc_bound (by linarith) fun y hy => ?_
      set z : ℂ := (-δ : ℂ) + (y : ℂ) * I
      have hz_mem : z ∈ Set.Icc (-δ) T ×ℂ Set.Icc (-T) T :=
        ⟨⟨by simp [z], by simp [z]; linarith⟩, ⟨by simp [z]; linarith [hy.1], by simp [z]; linarith [hy.2]⟩⟩
      have hgM : ‖g z‖ ≤ M := (hstrip' z hz_mem).2
      have hre : z.re = -δ := by simp [z]
      have hexp : ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ = (D : ℝ) ^ (-δ) := by
        rw [norm_exp_logD hD_ge1, hre]
      have hker := norm_ker_left_vert hT_pos hδ_pos (by linarith) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      rw [K_ker, mul_assoc, mul_assoc, norm_mul, norm_mul, hexp, mul_assoc M]
      exact mul_le_mul hgM (mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg hD_pos.le _))
        (by positivity) (by linarith)
    refine hbound.trans (le_of_eq ?_)
    ring
  -- 4 & 5: Left horizontal S_D on [-T, 0], y = ±T
  have h_lS : ∀ y : ℝ, |y| = T →
      ‖∫ x : ℝ in (-T)..0, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹‖ ≤
        2 / T + 2 / (D : ℝ) := by
    intro y hy
    have hbound : ‖∫ x : ℝ in (-T)..0, S_D D (x + y * I) * K_ker D T (x + y * I) * (x + y * I)⁻¹‖ ≤
        (2 / T ^ 2 + 2 / ((D : ℝ) * T)) * (0 - (-T)) := by
      refine norm_integral_Icc_bound (by linarith) fun x hx => ?_
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hre : z.re = x := by simp [z]
      have hS := norm_S_D_le (z := z) (by rw [hre]; exact hx.2) hD_ge1
      have hexp : ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ = (D : ℝ) ^ x := by
        rw [norm_exp_logD hD_ge1, hre]
      have hker := norm_ker_horiz hT_pos hy (x := x)
      have hnegx : -x = |x| := (abs_of_neg hx.2).symm
      have hcancel : (D : ℝ) ^ (-x) * (D : ℝ) ^ x = 1 := by
        rw [← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero]
      rw [K_ker, mul_assoc, mul_assoc, norm_mul, norm_mul, hexp]
      have hmx : 0 < -x := by linarith [hx.2]
      have hprod : ‖S_D D z‖ * ((D : ℝ) ^ x * ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖) ≤
          ((D : ℝ) ^ (-x) * (1 / (-x) + 1 / (D : ℝ))) * ((D : ℝ) ^ x * (2 * |x| / T ^ 2)) :=
        mul_le_mul (by rwa [hre] at hS)
          (mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg hD_pos.le _))
          (by positivity) (by positivity)
      refine hprod.trans ?_
      have halg : ((D : ℝ) ^ (-x) * (1 / (-x) + 1 / (D : ℝ))) * ((D : ℝ) ^ x * (2 * |x| / T ^ 2)) =
          ((D : ℝ) ^ (-x) * (D : ℝ) ^ x) * (2 / T ^ 2 + 2 * (-x) / ((D : ℝ) * T ^ 2)) := by
        rw [← hnegx]; field_simp [hx.2.ne, hD_pos.ne', hT_pos.ne']; ring
      rw [halg, hcancel, one_mul]
      have hle : 2 * (-x) / ((D : ℝ) * T ^ 2) ≤ 2 / ((D : ℝ) * T) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hDT : 0 < (D : ℝ) * T := by positivity
        nlinarith [hx.1, hDT, hT_pos]
      linarith
    refine hbound.trans (le_of_eq ?_)
    field_simp [hT_pos.ne', hD_pos.ne']; ring
  -- 6: Left vertical S_D at x = -T, y ∈ [-T, T]
  have h_lvS : ‖I * (∫ y : ℝ in (-T)..T, S_D D ((-T) + y * I) * K_ker D T ((-T) + y * I) * ((-T) + y * I)⁻¹)‖ ≤
      6 / T + 6 / (D : ℝ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ y : ℝ in (-T)..T, S_D D ((-T) + y * I) * K_ker D T ((-T) + y * I) * ((-T) + y * I)⁻¹‖ ≤
        ((1 / T + 1 / (D : ℝ)) * (3 / T)) * (T - (-T)) := by
      refine norm_integral_Icc_bound (by linarith) fun y hy => ?_
      set z : ℂ := (-T : ℂ) + (y : ℂ) * I
      have hre : z.re = -T := by simp [z]
      have hS := norm_S_D_le (z := z) (by rw [hre]; linarith) hD_ge1
      have hexp : ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ = (D : ℝ) ^ (-T) := by
        rw [norm_exp_logD hD_ge1, hre]
      have hker0 := norm_ker_vert hT_pos (x := -T) (by simp [abs_of_pos hT_pos]) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      have hker : ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖ ≤ 3 / T := by simpa [z] using hker0
      have hcancel : (D : ℝ) ^ T * (D : ℝ) ^ (-T) = 1 := by
        rw [← Real.rpow_add hD_pos, add_neg_cancel, Real.rpow_zero]
      rw [K_ker, mul_assoc, mul_assoc, norm_mul, norm_mul, hexp]
      have hS' : ‖S_D D z‖ ≤ (D : ℝ) ^ T * (1 / T + 1 / (D : ℝ)) := by
        simpa [hre] using hS
      calc ‖S_D D z‖ * ((D : ℝ) ^ (-T) * ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖)
          ≤ ((D : ℝ) ^ T * (1 / T + 1 / (D : ℝ))) * ((D : ℝ) ^ (-T) * (3 / T)) :=
            mul_le_mul hS' (mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg hD_pos.le _))
              (by positivity) (by positivity)
        _ = ((D : ℝ) ^ T * (D : ℝ) ^ (-T)) * ((1 / T + 1 / (D : ℝ)) * (3 / T)) := by ring
        _ = (1 / T + 1 / (D : ℝ)) * (3 / T) := by rw [hcancel, one_mul]
    refine hbound.trans (le_of_eq ?_)
    field_simp [hT_pos.ne', hD_pos.ne']
    ring
  -- 7 & 8: Right horizontal (g - S_D) on [0, T], y = ±T
  have h_rgS : ∀ y : ℝ, |y| = T →
      ‖∫ x : ℝ in (0 : ℝ)..T, (g (x + y * I) - S_D D (x + y * I)) *
          K_ker D T (x + y * I) * (x + y * I)⁻¹‖ ≤ 2 / T := by
    intro y hy
    have hbound : ‖∫ x : ℝ in (0 : ℝ)..T, (g (x + y * I) - S_D D (x + y * I)) *
          K_ker D T (x + y * I) * (x + y * I)⁻¹‖ ≤ (2 / T ^ 2) * (T - 0) := by
      refine norm_integral_Icc_bound hT_pos.le fun x hx => ?_
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hre : z.re = x := by simp [z]
      have htail := norm_g_sub_S_D_le (z := z) (by rw [hre]; exact hx.1) hD_ge1
      have hexp : ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ = (D : ℝ) ^ x := by
        rw [norm_exp_logD hD_ge1, hre]
      have hker := norm_ker_horiz hT_pos hy (x := x)
      have hcancel : (D : ℝ) ^ (-x) * (D : ℝ) ^ x = 1 := by
        rw [← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero]
      have hx_pos : 0 < x := hx.1
      rw [K_ker, mul_assoc, mul_assoc, norm_mul, norm_mul, hexp]
      calc ‖g z - S_D D z‖ * ((D : ℝ) ^ x * ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖)
          ≤ ((D : ℝ) ^ (-x) / x) * ((D : ℝ) ^ x * (2 * |x| / T ^ 2)) :=
            mul_le_mul (by rwa [hre] at htail)
              (mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg hD_pos.le _))
              (by positivity) (by positivity)
        _ = ((D : ℝ) ^ (-x) * (D : ℝ) ^ x) * (2 / T ^ 2) := by
            rw [abs_of_pos hx_pos]; field_simp [hx_pos.ne', hT_pos.ne']
        _ = 2 / T ^ 2 := by rw [hcancel, one_mul]
    refine hbound.trans (le_of_eq ?_)
    field_simp [hT_pos.ne']; ring
  -- 9: Right vertical (g - S_D) at x = T, y ∈ [-T, T]
  have h_rvgS : ‖I * (∫ y : ℝ in (-T)..T, (g (T + y * I) - S_D D (T + y * I)) *
      K_ker D T (T + y * I) * (T + y * I)⁻¹)‖ ≤ 6 / T := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ‖∫ y : ℝ in (-T)..T, (g (T + y * I) - S_D D (T + y * I)) *
        K_ker D T (T + y * I) * (T + y * I)⁻¹‖ ≤ (3 / T ^ 2) * (T - (-T)) := by
      refine norm_integral_Icc_bound (by linarith) fun y hy => ?_
      set z : ℂ := (T : ℂ) + (y : ℂ) * I
      have hre : z.re = T := by simp [z]
      have htail := norm_g_sub_S_D_le (z := z) (by rw [hre]; exact hT_pos) hD_ge1
      have hexp : ‖Complex.exp (z * (Real.log (D : ℝ) : ℂ))‖ = (D : ℝ) ^ T := by
        rw [norm_exp_logD hD_ge1, hre]
      have hker := norm_ker_vert hT_pos (x := T) (abs_of_pos hT_pos) (abs_le.mpr ⟨hy.1.le, hy.2.le⟩)
      have hcancel : (D : ℝ) ^ (-T) * (D : ℝ) ^ T = 1 := by
        rw [← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero]
      rw [K_ker, mul_assoc, mul_assoc, norm_mul, norm_mul, hexp]
      calc ‖g z - S_D D z‖ * ((D : ℝ) ^ T * ‖(1 + z ^ 2 / (T : ℂ) ^ 2) * z⁻¹‖)
          ≤ ((D : ℝ) ^ (-T) / T) * ((D : ℝ) ^ T * (3 / T)) :=
            mul_le_mul (by rwa [hre] at htail)
              (mul_le_mul_of_nonneg_left hker (Real.rpow_nonneg hD_pos.le _))
              (by positivity) (by positivity)
        _ = ((D : ℝ) ^ (-T) * (D : ℝ) ^ T) * (3 / T ^ 2) := by ring
        _ = 3 / T ^ 2 := by rw [hcancel, one_mul]
    refine hbound.trans (le_of_eq ?_)
    field_simp [hT_pos.ne']
    ring
  -- Triangle inequality over all 9 terms!
  have htotal : ‖2 * Real.pi * I * (g 0 - S_D D 0)‖ ≤
      21 / T + 10 / (D : ℝ) + (6 * M * T / δ) * (D : ℝ) ^ (-δ) := by
    rw [hid]
    have h1 := h_lg (-T) (by simp [abs_of_pos hT_pos])
    have h2 := h_lg T (abs_of_pos hT_pos)
    have h4 := h_lS (-T) (by simp [abs_of_pos hT_pos])
    have h5 := h_lS T (abs_of_pos hT_pos)
    have h7 := h_rgS (-T) (by simp [abs_of_pos hT_pos])
    have h8 := h_rgS T (abs_of_pos hT_pos)
    have htri : ∀ a b c d e f g' h' k : ℂ,
        ‖a - b - c - (d - e - f) + (g' - h' + k)‖ ≤
          ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by
      intro a b c d e f g' h' k
      have e1 : a - b - c - (d - e - f) + (g' - h' + k) =
          a + (-b) + (-c) + (-d) + e + f + g' + (-h') + k := by ring
      rw [e1]
      calc ‖a + (-b) + (-c) + (-d) + e + f + g' + (-h') + k‖
          ≤ ‖a + (-b) + (-c) + (-d) + e + f + g' + (-h')‖ + ‖k‖ := norm_add_le _ _
        _ ≤ ‖a + (-b) + (-c) + (-d) + e + f + g'‖ + ‖-h'‖ + ‖k‖ := by linarith [norm_add_le (a + (-b) + (-c) + (-d) + e + f + g') (-h')]
        _ ≤ ‖a + (-b) + (-c) + (-d) + e + f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by rw [norm_neg]; linarith [norm_add_le (a + (-b) + (-c) + (-d) + e + f) g']
        _ ≤ ‖a + (-b) + (-c) + (-d) + e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by linarith [norm_add_le (a + (-b) + (-c) + (-d) + e) f]
        _ ≤ ‖a + (-b) + (-c) + (-d)‖ + ‖e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by linarith [norm_add_le (a + (-b) + (-c) + (-d)) e]
        _ ≤ ‖a + (-b) + (-c)‖ + ‖-d‖ + ‖e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by linarith [norm_add_le (a + (-b) + (-c)) (-d)]
        _ ≤ ‖a + (-b)‖ + ‖-c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by rw [norm_neg]; linarith [norm_add_le (a + (-b)) (-c)]
        _ ≤ ‖a‖ + ‖-b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by rw [norm_neg]; linarith [norm_add_le a (-b)]
        _ = ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g'‖ + ‖h'‖ + ‖k‖ := by rw [norm_neg]
    have hlin : 1 / (2 * T) + 1 / (2 * T) + (6 * M * T / δ) * (D : ℝ) ^ (-δ) +
        (2 / T + 2 / (D : ℝ)) + (2 / T + 2 / (D : ℝ)) + (6 / T + 6 / (D : ℝ)) +
        2 / T + 2 / T + 6 / T = 21 / T + 10 / (D : ℝ) + (6 * M * T / δ) * (D : ℝ) ^ (-δ) := by
      field_simp [hT_pos.ne', hD_pos.ne', hδ_pos.ne']; ring
    simp only [Complex.ofReal_neg] at h1 h4 h7
    exact (htri _ _ _ _ _ _ _ _ _).trans (by linarith [h1, h2, h_lvg, h4, h5, h_lvS, h7, h8, h_rvgS, hlin])
  -- Convert back to Real.dist_eq!
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have h21T : 21 / T < 2 * η := by
    have : 21 / T ≤ 21 / (12 / η) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT_eta
    have : 21 / (12 / η) = 7 / 4 * η := by field_simp [hη.ne']; ring
    linarith
  have hnorm_lhs : ‖2 * Real.pi * I * (g 0 - S_D D 0)‖ =
      2 * Real.pi * |∑ d ∈ Ioc 0 D, w d / (d : ℝ) - 4 / Real.pi| := by
    rw [g_zero, S_D_zero, ← Complex.ofReal_sub, norm_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
  rw [hnorm_lhs] at htotal
  rw [Real.dist_eq]
  nlinarith [hpi, h21T, hD_eta1, hD_eta2]

end

end OMA.Proof_mo_216198_R2_H3

theorem OMA.solution : OMA.R_mo_216198_R2.H3 :=
  OMA.Proof_mo_216198_R2_H3.h3_proof
