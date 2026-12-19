import OMAStatements.S_mo_127968

/-!
Proof for mo-127968: Borel summation of order `s = -m` of `L(m) = -Σ ζ(km)/k`, with an explicit closed form
of the Borel transform for every real `m < 0`.

* (1) moments: `Real.Gamma_eq_integral`;
* (2) functional equation `riemannZeta_one_sub` turns `-ζ(-ks)/k · t^(ks-1)/Γ(ks)` into
  `(s/(πt)) Σ_n (1/n) r_n^k sin(kθ)`; summing over `k` first (geometric series of `r e^{iθ}`) gives the closed form;
* (3), (5) the bound `|closedTerm| ≤ |sin θ|⁻¹ r_n/(n+1)`, so `|B m t| ≤ C t^(s-1)`;
* (4) the complexified series is holomorphic near each `t₀ > 0` (Weierstrass), hence `B m` is real-analytic;
* (6) Mittag-Leffler expansion of `cot` at `i t / (2π)`;
* (7) `∫ e^{-t} B_1(t) dt` as a telescoping series of Stirling-sequence logarithms.
-/

open MeasureTheory Real Set Filter Topology
open OMA.S_mo_127968

namespace OMA.P_mo_127968

lemma moment (m : ℝ) (hm : m < 0) (k : ℕ) (hk : 1 ≤ k) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * (t ^ ((k : ℝ) * (-m) - 1) / Real.Gamma ((k : ℝ) * (-m))) = 1 := by
  have hu : 0 < (k : ℝ) * (-m) := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hG : 0 < Real.Gamma ((k : ℝ) * (-m)) := Real.Gamma_pos_of_pos hu
  simp_rw [← mul_div_assoc]
  rw [integral_div, ← Real.Gamma_eq_integral hu, div_self hG.ne']

/-- `c n = 1/((n+1)^s (n+1))` -/
noncomputable def cc (s : ℝ) (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) ^ s * ((n : ℝ) + 1))

lemma cc_summable (s : ℝ) (hs : 0 < s) : Summable (cc s) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ (s + 1))) :=
    Real.summable_one_div_nat_rpow.mpr (by linarith)
  have h2 := (summable_nat_add_iff 1).mpr h
  refine h2.congr (fun n => ?_)
  simp only [cc, Nat.cast_add, Nat.cast_one]
  rw [Real.rpow_add_one (by positivity)]

lemma cc_nonneg (s : ℝ) (n : ℕ) : 0 ≤ cc s n := by
  unfold cc; positivity

lemma r_eq (m t : ℝ) (ht : 0 < t) (n : ℕ) :
    r m t n = (t / (2 * π)) ^ (-m) / ((n : ℝ) + 1) ^ (-m) := by
  unfold r
  rw [← Real.div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

lemma r_nonneg (m t : ℝ) (ht : 0 < t) (n : ℕ) : 0 ≤ r m t n := by
  unfold r; positivity

lemma frac_bound (x S C : ℝ) (hSC : S ^ 2 + C ^ 2 = 1) (hx : 0 ≤ x) :
    |x * S / (1 - 2 * x * C + x ^ 2)| ≤ |S|⁻¹ * x := by
  by_cases hS : S = 0
  · simp [hS]
  have hD : S ^ 2 ≤ 1 - 2 * x * C + x ^ 2 := by nlinarith [sq_nonneg (x - C)]
  have hS2 : 0 < S ^ 2 := by positivity
  have hDpos : 0 < 1 - 2 * x * C + x ^ 2 := lt_of_lt_of_le hS2 hD
  rw [abs_div, abs_of_pos hDpos, abs_mul, abs_of_nonneg hx, div_le_iff₀ hDpos]
  have hSa : 0 < |S| := abs_pos.mpr hS
  have : |S| ^ 2 = S ^ 2 := sq_abs S
  calc x * |S| = |S|⁻¹ * x * |S| ^ 2 := by field_simp
    _ ≤ |S|⁻¹ * x * (1 - 2 * x * C + x ^ 2) := by
        rw [this]; exact mul_le_mul_of_nonneg_left hD (by positivity)

lemma closedTerm_bound (m t : ℝ) (ht : 0 < t) (n : ℕ) :
    |closedTerm m t n| ≤ |Real.sin (π * (-m) / 2)|⁻¹ * (t / (2 * π)) ^ (-m) * cc (-m) n := by
  unfold closedTerm
  have hb := frac_bound (r m t n) (Real.sin (π * (-m) / 2)) (Real.cos (π * (-m) / 2))
    (Real.sin_sq_add_cos_sq _) (r_nonneg m t ht n)
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ((n : ℝ) + 1))]
  calc 1 / ((n : ℝ) + 1) * |r m t n * Real.sin (π * -m / 2) /
        (1 - 2 * r m t n * Real.cos (π * -m / 2) + r m t n ^ 2)|
      ≤ 1 / ((n : ℝ) + 1) * (|Real.sin (π * (-m) / 2)|⁻¹ * r m t n) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = |Real.sin (π * (-m) / 2)|⁻¹ * (t / (2 * π)) ^ (-m) * cc (-m) n := by
        rw [r_eq m t ht n]; unfold cc; field_simp

lemma closedTerm_summable (m : ℝ) (hm : m < 0) (t : ℝ) (ht : 0 < t) :
    Summable (closedTerm m t) := by
  refine Summable.of_norm_bounded ((cc_summable (-m) (by linarith)).mul_left
    (|Real.sin (π * (-m) / 2)|⁻¹ * (t / (2 * π)) ^ (-m))) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact closedTerm_bound m t ht n

lemma B_bound (m : ℝ) (hm : m < 0) (t : ℝ) (ht : 0 < t) :
    |B m t| ≤ ((-m) / π * |Real.sin (π * (-m) / 2)|⁻¹ * (1 / (2 * π)) ^ (-m) * ∑' n, cc (-m) n) *
      t ^ (-m - 1) := by
  have hsum := closedTerm_summable m hm t ht
  have hcs := cc_summable (-m) (by linarith)
  unfold B
  have hpos : (0:ℝ) < -m / (π * t) := div_pos (by linarith) (by positivity)
  rw [abs_mul, abs_of_pos hpos]
  have h1 : |∑' n, closedTerm m t n| ≤ ∑' n, |Real.sin (π * (-m) / 2)|⁻¹ * (t / (2 * π)) ^ (-m) * cc (-m) n := by
    calc |∑' n, closedTerm m t n| = ‖∑' n, closedTerm m t n‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' n, ‖closedTerm m t n‖ := norm_tsum_le_tsum_norm hsum.norm
      _ ≤ _ := by
        apply Summable.tsum_le_tsum _ hsum.norm (hcs.mul_left _)
        intro n; rw [Real.norm_eq_abs]; exact closedTerm_bound m t ht n
  rw [tsum_mul_left] at h1
  calc -m / (π * t) * |∑' n, closedTerm m t n|
      ≤ -m / (π * t) * (|Real.sin (π * (-m) / 2)|⁻¹ * (t / (2 * π)) ^ (-m) * ∑' n, cc (-m) n) :=
        mul_le_mul_of_nonneg_left h1 hpos.le
    _ = _ := by
        rw [Real.div_rpow ht.le (by positivity), Real.div_rpow zero_le_one (by positivity),
          Real.one_rpow, Real.rpow_sub_one ht.ne']
        field_simp

lemma integrable_B (m : ℝ) (hm : m < 0) :
    IntegrableOn (fun t => Real.exp (-t) * B m t) (Ioi 0) := by
  set K := (-m) / π * |Real.sin (π * (-m) / 2)|⁻¹ * (1 / (2 * π)) ^ (-m) * ∑' n, cc (-m) n
  have hg : IntegrableOn (fun t => K * (Real.exp (-t) * t ^ (-m - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by linarith : (0:ℝ) < -m)).const_mul K
  refine Integrable.mono' hg ?_ ?_
  · have hT : AEStronglyMeasurable (fun t => ∑' n, closedTerm m t n) (volume.restrict (Ioi 0)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun N t => ∑ n ∈ Finset.range N, closedTerm m t n) (fun N => ?_) ?_
      · apply Measurable.aestronglyMeasurable
        apply Finset.measurable_sum
        intro n _
        unfold closedTerm r
        fun_prop
      · rw [ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall (fun t ht => (closedTerm_summable m hm t ht).hasSum.tendsto_sum_nat)
    unfold B
    have h2 : AEStronglyMeasurable (fun t : ℝ => Real.exp (-t) * ((-m) / (π * t))) (volume.restrict (Ioi 0)) :=
      (by fun_prop : Measurable (fun t : ℝ => Real.exp (-t) * ((-m) / (π * t)))).aestronglyMeasurable
    exact (h2.mul hT).congr (Eventually.of_forall (fun t => by simp only [Pi.mul_apply]; ring))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall (fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have := B_bound m hm t ht
    calc Real.exp (-t) * |B m t| ≤ Real.exp (-t) * (K * t ^ (-m - 1)) :=
          mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
      _ = K * (Real.exp (-t) * t ^ (-m - 1)) := by ring

/-- real Dirichlet series -/
noncomputable def Z (p : ℝ) : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ p

lemma zeta_neg_real (u : ℝ) (hu : 0 < u) :
    riemannZeta ((-u : ℝ) : ℂ) =
      ((-(2 * (2 * π) ^ (-(1 + u)) * Real.Gamma (1 + u) * Real.sin (π * u / 2) * Z (1 + u)) : ℝ) : ℂ) := by
  have h1 : ∀ n : ℕ, ((1 + u : ℝ) : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have h2 : ((1 + u : ℝ) : ℂ) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hfe := riemannZeta_one_sub h1 h2
  have hl : (1 : ℂ) - ((1 + u : ℝ) : ℂ) = ((-u : ℝ) : ℂ) := by push_cast; ring
  rw [hl] at hfe
  rw [hfe]
  have hre : 1 < ((1 + u : ℝ) : ℂ).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hZ : (∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ ((1 + u : ℝ) : ℂ)) = ((Z (1 + u) : ℝ) : ℂ) := by
    rw [Z, Complex.ofReal_tsum]
    congr 1; ext n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hZ, Complex.Gamma_ofReal]
  have hc : Complex.cos (↑π * ((1 + u : ℝ) : ℂ) / 2) = ((-Real.sin (π * u / 2) : ℝ) : ℂ) := by
    rw [← Real.cos_add_pi_div_two]
    push_cast
    congr 1; ring
  have hp : (2 * (π : ℂ)) ^ (-((1 + u : ℝ) : ℂ)) = (((2 * π) ^ (-(1 + u)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  rw [hc, hp]
  push_cast
  ring

lemma im_aux (a b : ℝ) (h : 0 < (1 - a) ^ 2 + b ^ 2) :
    (((a : ℂ) + (b : ℂ) * Complex.I) * (1 - ((a : ℂ) + (b : ℂ) * Complex.I))⁻¹).im =
      b / ((1 - a) ^ 2 + b ^ 2) := by
  rw [Complex.mul_im, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]
  simp
  have h' : (1 - a) * (1 - a) + b * b ≠ 0 := by nlinarith
  field_simp
  ring

lemma geom_sin (x θ : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun k : ℕ => x ^ (k + 1) * Real.sin ((k + 1) * θ))
      (x * Real.sin θ / (1 - 2 * x * Real.cos θ + x ^ 2)) := by
  set w : ℂ := (x : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) with hw
  have hnw : ‖w‖ < 1 := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hx0]
    exact hx1
  have hg := (hasSum_geometric_of_norm_lt_one hnw).mul_left w
  have him := Complex.hasSum_im hg
  have hterm : ∀ k : ℕ, (w * w ^ k).im = x ^ (k + 1) * Real.sin ((k + 1) * θ) := by
    intro k
    rw [← pow_succ', hw, mul_pow, ← Complex.exp_nat_mul, ← Complex.ofReal_pow]
    have : ((k + 1 : ℕ) : ℂ) * ((θ : ℂ) * Complex.I) = ((((k : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm] at him
  convert him using 1
  have hwe : w = ((x * Real.cos θ : ℝ) : ℂ) + ((x * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [hw, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have hD : 0 < 1 - 2 * x * Real.cos θ + x ^ 2 := by
    have := Real.sin_sq_add_cos_sq θ
    have hc : Real.cos θ ≤ 1 := Real.cos_le_one θ
    nlinarith [sq_nonneg (x - Real.cos θ), sq_nonneg (Real.sin θ), mul_nonneg hx0 (sub_nonneg.mpr hc)]
  rw [hwe, im_aux _ _ (by nlinarith [sq_nonneg (1 - x * Real.cos θ), sq_nonneg (x * Real.sin θ), Real.sin_sq_add_cos_sq θ])]
  congr 1
  linear_combination (-x ^ 2) * Real.sin_sq_add_cos_sq θ

lemma Z_hasSum (p : ℝ) (hp : 1 < p) : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) (Z p) := by
  have h : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ p)) := Real.summable_one_div_nat_rpow.mpr hp
  have h2 := (summable_nat_add_iff 1).mpr h
  have h3 : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p) := h2.congr (fun n => by push_cast; rfl)
  exact h3.hasSum

lemma borelTerm_eq (m : ℝ) (hm : m < 0) (t : ℝ) (ht : 0 < t) (k : ℕ) :
    borelTerm m t (k + 1) =
      (((-m) / (π * t) * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) *
        Real.sin (((k : ℝ) + 1) * (π * (-m) / 2)) * Z (1 + ((k : ℝ) + 1) * (-m))) : ℝ) : ℂ) := by
  have hs0 : 0 < -m := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set u := ((k : ℝ) + 1) * (-m) with hu
  have hu0 : 0 < u := by positivity
  unfold borelTerm a
  have harg : (((k + 1 : ℕ) : ℂ) * (m : ℂ)) = ((-u : ℝ) : ℂ) := by rw [hu]; push_cast; ring
  have hcast : ((k + 1 : ℕ) : ℝ) * (-m) = u := by rw [hu]; push_cast; ring
  rw [harg, zeta_neg_real u hu0, hcast]
  have hG : Real.Gamma (1 + u) = u * Real.Gamma u := by
    rw [add_comm]; exact Real.Gamma_add_one hu0.ne'
  have hGpos : 0 < Real.Gamma u := Real.Gamma_pos_of_pos hu0
  have hkc : ((k + 1 : ℕ) : ℂ) = (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
  rw [hkc]
  rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_mul]
  congr 1
  rw [hG, Real.rpow_neg (by positivity), Real.rpow_add (by positivity), Real.rpow_one,
    Real.div_rpow ht.le (by positivity), Real.rpow_sub_one ht.ne']
  have hsin : Real.sin (π * u / 2) = Real.sin (((k : ℝ) + 1) * (π * (-m) / 2)) := by
    congr 1; rw [hu]; ring
  rw [hsin]
  have hpi := Real.pi_pos
  have h2pu : 0 < (2 * π) ^ u := by positivity
  have htu : 0 < t ^ u := by positivity
  field_simp
  rw [hu]
  ring

lemma r_le (m t : ℝ) (hm : m < 0) (ht : 0 < t) (n : ℕ) : r m t n ≤ (t / (2 * π)) ^ (-m) := by
  unfold r
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  apply div_le_div_of_nonneg_left ht.le (by positivity)
  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hpi := Real.pi_pos
  nlinarith

lemma borel_hasSum (m : ℝ) (hm : m < 0) (t : ℝ) (ht : 0 < t) (ht2 : t < 2 * π) :
    HasSum (fun k : ℕ => (-m) / (π * t) * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) *
        Real.sin (((k : ℝ) + 1) * (π * (-m) / 2)) * Z (1 + ((k : ℝ) + 1) * (-m)))) (B m t) := by
  have hs0 : 0 < -m := by linarith
  have hpi := Real.pi_pos
  set θ := π * (-m) / 2 with hθ
  set C := (-m) / (π * t) with hC
  have hC0 : 0 < C := div_pos hs0 (by positivity)
  set ρ := (t / (2 * π)) ^ (-m) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ < 1 := by
    apply Real.rpow_lt_one (by positivity) _ hs0
    rw [div_lt_one (by positivity)]; exact ht2
  set f : ℕ × ℕ → ℝ := fun p =>
    C * (1 / ((p.2 : ℝ) + 1) * (r m t p.2 ^ (p.1 + 1) * Real.sin (((p.1 : ℝ) + 1) * θ))) with hf
  -- summability
  have hg : Summable (fun p : ℕ × ℕ => (C * ρ ^ p.1) * (1 / ((p.2 : ℝ) + 1) * r m t p.2)) := by
    apply summable_mul_of_summable_norm (f := fun k : ℕ => C * ρ ^ k)
      (g := fun n : ℕ => 1 / ((n : ℝ) + 1) * r m t n)
    · have := (summable_geometric_of_lt_one hρ0 hρ1).mul_left C
      refine this.congr (fun k => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · have := (cc_summable (-m) hs0).mul_left ρ
      refine this.congr (fun n => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (r_nonneg m t ht n)),
        r_eq m t ht n, hρ]
      unfold cc
      field_simp
  have hfs : Summable f := by
    refine Summable.of_norm_bounded hg (fun p => ?_)
    rw [Real.norm_eq_abs]
    simp only [hf]
    have hr0 := r_nonneg m t ht p.2
    have hrle := r_le m t hm ht p.2
    rw [abs_mul, abs_of_pos hC0, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / ((p.2 : ℝ) + 1)),
      abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    have hs1 : |Real.sin (((p.1 : ℝ) + 1) * θ)| ≤ 1 := Real.abs_sin_le_one _
    have hpow : r m t p.2 ^ (p.1 + 1) ≤ r m t p.2 * ρ ^ p.1 := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hrle _) hr0
    calc C * (1 / ((p.2 : ℝ) + 1) * (r m t p.2 ^ (p.1 + 1) * |Real.sin (((p.1 : ℝ) + 1) * θ)|))
        ≤ C * (1 / ((p.2 : ℝ) + 1) * (r m t p.2 * ρ ^ p.1 * 1)) := by
          gcongr
      _ = C * ρ ^ p.1 * (1 / ((p.2 : ℝ) + 1) * r m t p.2) := by ring
  have hS := hfs.hasSum
  -- fibres over k
  have H1 := hS.prod_fiberwise (g := fun k : ℕ => C * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) *
        Real.sin (((k : ℝ) + 1) * θ) * Z (1 + ((k : ℝ) + 1) * (-m)))) (fun k => by
    have hu0 : 0 < ((k : ℝ) + 1) * (-m) := by positivity
    have hZ := (Z_hasSum (1 + ((k : ℝ) + 1) * (-m)) (by linarith)).mul_left
      (C * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) * Real.sin (((k : ℝ) + 1) * θ)))
    have heq : (fun n : ℕ => f (k, n)) = fun n : ℕ =>
        C * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) * Real.sin (((k : ℝ) + 1) * θ)) *
          (1 / ((n : ℝ) + 1) ^ (1 + ((k : ℝ) + 1) * (-m))) := by
      funext n
      simp only [hf]
      have hrk : r m t n ^ (k + 1) = (t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) / ((n : ℝ) + 1) ^ (((k : ℝ) + 1) * (-m)) := by
        unfold r
        rw [← Real.rpow_mul_natCast (by positivity), ← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        · field_simp
        · push_cast; ring
      rw [hrk, Real.rpow_add (by positivity), Real.rpow_one]
      have hn : (0:ℝ) < (n : ℝ) + 1 := by positivity
      have hnu : (0:ℝ) < ((n : ℝ) + 1) ^ (((k : ℝ) + 1) * (-m)) := by positivity
      field_simp
    have hval : C * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) * Real.sin (((k : ℝ) + 1) * θ)) *
        Z (1 + ((k : ℝ) + 1) * (-m)) = C * ((t / (2 * π)) ^ (((k : ℝ) + 1) * (-m)) *
        Real.sin (((k : ℝ) + 1) * θ) * Z (1 + ((k : ℝ) + 1) * (-m))) := by ring
    rw [hval] at hZ
    rw [heq]
    exact hZ)
  -- fibres over n
  have hS' : HasSum (f ∘ (Equiv.prodComm ℕ ℕ)) (∑' p, f p) := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hS
  have H2 := hS'.prod_fiberwise (g := fun n : ℕ => C * closedTerm m t n) (fun n => by
    have hgs := ((geom_sin (r m t n) θ (r_nonneg m t ht n)
      (lt_of_le_of_lt (r_le m t hm ht n) hρ1)).mul_left (1 / ((n : ℝ) + 1))).mul_left C
    exact hgs)
  have H3 : HasSum (fun n : ℕ => C * closedTerm m t n) (B m t) :=
    (closedTerm_summable m hm t ht).hasSum.mul_left C
  rw [H2.unique H3] at H1
  exact H1

lemma part2 (m : ℝ) (hm : m < 0) (t : ℝ) (ht : 0 < t) (ht2 : t < 2 * π) :
    HasSum (fun k : ℕ => borelTerm m t (k + 1)) (B m t : ℂ) := by
  have := Complex.hasSum_ofReal.mpr (borel_hasSum m hm t ht ht2)
  convert this using 1
  funext k
  exact borelTerm_eq m hm t ht k

lemma cot_I (y : ℝ) (hy : 0 < y) :
    Complex.cot ((y : ℂ) * Complex.I) =
      -Complex.I * (((Real.exp y + Real.exp (-y)) / (Real.exp y - Real.exp (-y)) : ℝ) : ℂ) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (-y) < Real.exp y := Real.exp_lt_exp.mpr (by linarith)
  have hS : ((Real.exp y - Real.exp (-y)) / 2 : ℝ) ≠ 0 := by
    have : 0 < Real.exp y - Real.exp (-y) := by linarith
    positivity
  have hS' : ((Real.exp y - Real.exp (-y) : ℝ) : ℂ) ≠ 0 := by
    have : 0 < Real.exp y - Real.exp (-y) := by linarith
    exact_mod_cast this.ne'
  rw [div_mul_eq_div_div, div_eq_mul_inv _ Complex.I, Complex.inv_I]
  push_cast
  field_simp

lemma key (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => 2 * t / (t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2))
      (1 / 2 - 1 / t + 1 / (Real.exp t - 1)) := by
  set x : ℂ := ((t / (2 * π) : ℝ) : ℂ) * Complex.I with hx
  have hxim : 0 < x.im := by
    simp only [hx, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re]
    have := Real.pi_pos
    have : 0 < t / (2 * π) := by positivity
    linarith
  have hz : x ∈ Complex.integerComplement := UpperHalfPlane.coe_mem_integerComplement ⟨x, hxim⟩
  have h1 : HasSum (fun n : ℕ => cotTerm x n) (π * Complex.cot (π * x) - 1 / x) := by
    have := (summable_cotTerm hz).hasSum
    rwa [show (∑' n, cotTerm x n) = π * Complex.cot (π * x) - 1 / x by
      rw [cot_series_rep' hz]] at this
  have hc : (-2 * π * Complex.I : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, Real.pi_ne_zero]
  have hterm : ∀ n : ℕ, cotTerm x n =
      (-2 * π * Complex.I) * ((2 * t / (t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    rw [cotTerm_identity hz n]
    have hD : (0:ℝ) < t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    have hD' : ((t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
    have hprod : (x + (n + 1)) * (x - (n + 1)) =
        -(((t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2) / (4 * π ^ 2) : ℝ) : ℂ) := by
      rw [hx]
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hprod, hx]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast at hD' ⊢
    field_simp
    ring
  have hval : π * Complex.cot (π * x) - 1 / x =
      (-2 * π * Complex.I) * ((1 / 2 - 1 / t + 1 / (Real.exp t - 1) : ℝ) : ℂ) := by
    have hpx : (π : ℂ) * x = ((t / 2 : ℝ) : ℂ) * Complex.I := by
      rw [hx]
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast; field_simp
    rw [hpx, cot_I (t / 2) (by linarith), hx]
    have hE : Real.exp t = Real.exp (t / 2) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hE2 : Real.exp (-(t / 2)) = (Real.exp (t / 2))⁻¹ := Real.exp_neg _
    rw [hE, hE2]
    have h1E : 1 < Real.exp (t / 2) := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    set E := Real.exp (t / 2) with hEdef
    have hE0 : (E : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0:ℝ) < E).ne'
    have hEm : ((E ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
      have : (0:ℝ) < E ^ 2 - 1 := by nlinarith
      exact_mod_cast this.ne'
    have hEm' : ((E - E⁻¹ : ℝ) : ℂ) ≠ 0 := by
      have : (0:ℝ) < E - E⁻¹ := by
        have : E⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1E
        linarith
      exact_mod_cast this.ne'
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    push_cast at hEm hEm' ⊢
    have hEm'' : (E : ℂ) ^ 2 - 1 ≠ 0 := hEm
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hval] at h1
  simp_rw [hterm] at h1
  rw [hasSum_mul_left_iff hc] at h1
  exact Complex.hasSum_ofReal.mp h1

lemma B_neg_one (t : ℝ) (ht : 0 < t) :
    B (-1) t = (1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t := by
  have hterm : ∀ n : ℕ, closedTerm (-1) t n = π * (2 * t / (t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2)) := by
    intro n
    unfold closedTerm r
    simp only [neg_neg, Real.rpow_one]
    rw [show π * 1 / 2 = π / 2 by ring, Real.sin_pi_div_two, Real.cos_pi_div_two]
    have hpi := Real.pi_pos
    have hN : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hD : (0:ℝ) < t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    have hx : (1:ℝ) - 2 * (t / (2 * π * ((n:ℝ) + 1))) * 0 + (t / (2 * π * ((n:ℝ) + 1))) ^ 2 =
        (t ^ 2 + 4 * π ^ 2 * ((n : ℝ) + 1) ^ 2) / (2 * π * ((n:ℝ)+1)) ^ 2 := by
      field_simp; ring
    rw [hx]
    field_simp
  unfold B
  simp_rw [hterm]
  rw [tsum_mul_left, (key t ht).tsum_eq]
  have h1 : 1 < Real.exp t := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr ht
  have h2 : Real.exp t - 1 ≠ 0 := by linarith
  have h3 : 1 - Real.exp t ≠ 0 := by linarith
  have hpi := Real.pi_pos
  field_simp
  ring

lemma closedTerm_zero_of_sin (m t : ℝ) (h : Real.sin (π * (-m) / 2) = 0) (n : ℕ) :
    closedTerm m t n = 0 := by
  unfold closedTerm; rw [h]; simp

/-- `a_n = (2π(n+1))^(-s)` -/
noncomputable def an (s : ℝ) (n : ℕ) : ℝ := (2 * π * ((n : ℝ) + 1)) ^ (-s)

lemma an_pos (s : ℝ) (n : ℕ) : 0 < an s n := by unfold an; have := Real.pi_pos; positivity

lemma an_le (s : ℝ) (hs : 0 < s) (n : ℕ) : an s n ≤ an s 0 := by
  unfold an
  have hpi := Real.pi_pos
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  have : (0:ℝ) ≤ n := Nat.cast_nonneg n
  push_cast
  nlinarith

lemma an_div (s : ℝ) (n : ℕ) : an s n / ((n : ℝ) + 1) = (2 * π) ^ (-s) * cc s n := by
  unfold an cc
  have hpi := Real.pi_pos
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity : (0:ℝ) ≤ (n:ℝ) + 1)]
  field_simp

/-- complexified `r` -/
noncomputable def Rc (m : ℝ) (n : ℕ) (z : ℂ) : ℂ := (an (-m) n : ℂ) * z ^ ((-m : ℝ) : ℂ)

/-- complexified `closedTerm` -/
noncomputable def Tc (m : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (1 / ((n : ℂ) + 1)) * (Rc m n z * (Real.sin (π * (-m) / 2) : ℂ) /
    (1 - 2 * Rc m n z * (Real.cos (π * (-m) / 2) : ℂ) + Rc m n z ^ 2))

lemma Rc_real (m t : ℝ) (ht : 0 < t) (n : ℕ) : Rc m n (t : ℂ) = ((r m t n : ℝ) : ℂ) := by
  unfold Rc r an
  rw [← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul]
  congr 1
  have hpi := Real.pi_pos
  rw [Real.div_rpow ht.le (by positivity), Real.rpow_neg (by positivity)]
  ring

lemma Tc_real (m t : ℝ) (ht : 0 < t) (n : ℕ) : Tc m n (t : ℂ) = ((closedTerm m t n : ℝ) : ℂ) := by
  unfold Tc closedTerm
  rw [Rc_real m t ht n]
  push_cast
  ring

lemma analyticAt_B (m : ℝ) (hm : m < 0) (t0 : ℝ) (ht0 : 0 < t0) : AnalyticAt ℝ (B m) t0 := by
  have hs : 0 < -m := by linarith
  by_cases hS : Real.sin (π * (-m) / 2) = 0
  · have : B m = fun _ => 0 := by
      funext t
      unfold B
      simp [closedTerm_zero_of_sin m t hS]
    rw [this]
    exact analyticAt_const
  set S := Real.sin (π * (-m) / 2) with hSdef
  set c := Real.cos (π * (-m) / 2) with hcdef
  have hSC : S ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hS2 : 0 < S ^ 2 := by positivity
  have hS21 : S ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
  set P : ℂ → ℂ := fun z => z ^ ((-m : ℝ) : ℂ) with hP
  have ht0s : (t0 : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht0
  have hPc : ContinuousAt P (t0 : ℂ) := continuousAt_cpow_const ht0s
  set a0 := an (-m) 0 with ha0
  have ha0p : 0 < a0 := an_pos _ _
  set M := 3 + 2 * a0 * ‖P t0‖ with hM
  have hMp : 3 ≤ M := by have : 0 ≤ a0 * ‖P t0‖ := by positivity
                         linarith
  set ε := S ^ 2 / (2 * M * a0) with hε
  have hεp : 0 < ε := by positivity
  have ha0ε : a0 * ε = S ^ 2 / (2 * M) := by rw [hε]; field_simp
  have ha0ε1 : a0 * ε ≤ 1 := by
    rw [ha0ε, div_le_one (by positivity)]; nlinarith
  obtain ⟨δ1, hδ1, hδ1P⟩ := Metric.continuousAt_iff.mp hPc ε hεp
  set δ := min δ1 t0 with hδ
  have hδp : 0 < δ := lt_min hδ1 ht0
  set U := Metric.ball (t0 : ℂ) δ with hU
  -- properties on U
  have hre : ∀ z ∈ U, 0 < z.re := by
    intro z hz
    have h1 : dist z t0 < t0 := lt_of_lt_of_le hz (min_le_right _ _)
    rw [Complex.dist_eq] at h1
    have h2 := Complex.abs_re_le_norm (z - t0)
    simp only [Complex.sub_re, Complex.ofReal_re] at h2
    have h3 := neg_abs_le (z.re - t0)
    linarith
  have hPz : ∀ z ∈ U, ‖P z - P t0‖ < ε := by
    intro z hz
    have := hδ1P (lt_of_lt_of_le hz (min_le_left _ _))
    rwa [dist_eq_norm] at this
  have hR0 : ∀ n : ℕ, (an (-m) n : ℂ) * P t0 = ((r m t0 n : ℝ) : ℂ) := fun n => Rc_real m t0 ht0 n
  have hD : ∀ z ∈ U, ∀ n : ℕ, S ^ 2 / 2 ≤ ‖1 - 2 * Rc m n z * (c : ℂ) + Rc m n z ^ 2‖ := by
    intro z hz n
    set R := Rc m n z
    set R0 : ℂ := ((r m t0 n : ℝ) : ℂ)
    have hRR0 : ‖R - R0‖ ≤ a0 * ε := by
      have : R - R0 = (an (-m) n : ℂ) * (P z - P t0) := by
        simp only [R, R0, ← hR0 n, Rc, P]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (an_pos _ _)]
      exact mul_le_mul (an_le _ hs n) (hPz z hz).le (norm_nonneg _) ha0p.le
    have hR0n : ‖R0‖ ≤ a0 * ‖P t0‖ := by
      rw [show R0 = (an (-m) n : ℂ) * P t0 from (hR0 n).symm, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (an_pos _ _)]
      exact mul_le_mul_of_nonneg_right (an_le _ hs n) (norm_nonneg _)
    have hD0 : S ^ 2 ≤ ‖1 - 2 * R0 * (c : ℂ) + R0 ^ 2‖ := by
      have : 1 - 2 * R0 * (c : ℂ) + R0 ^ 2 = ((1 - 2 * r m t0 n * c + r m t0 n ^ 2 : ℝ) : ℂ) := by
        simp only [R0]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      have : S ^ 2 ≤ 1 - 2 * r m t0 n * c + r m t0 n ^ 2 := by nlinarith [sq_nonneg (r m t0 n - c)]
      exact le_trans this (le_abs_self _)
    have hid : 1 - 2 * R * (c : ℂ) + R ^ 2 =
        (1 - 2 * R0 * (c : ℂ) + R0 ^ 2) + (R - R0) * (R + R0 - 2 * c) := by ring
    have hsum : ‖R + R0 - 2 * (c : ℂ)‖ ≤ M := by
      have hc1 : ‖(2 : ℂ) * c‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have := Real.abs_cos_le_one (π * (-m) / 2)
        simp only [Complex.norm_ofNat]
        linarith
      calc ‖R + R0 - 2 * (c : ℂ)‖ = ‖(R - R0) + 2 * R0 - 2 * c‖ := by ring_nf
        _ ≤ ‖R - R0‖ + ‖(2 : ℂ) * R0‖ + ‖(2 : ℂ) * c‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
        _ ≤ 1 + 2 * (a0 * ‖P t0‖) + 2 := by
            rw [norm_mul (2 : ℂ) R0, Complex.norm_ofNat]
            linarith
        _ = M := by rw [hM]; ring
    have hprod : ‖(R - R0) * (R + R0 - 2 * c)‖ ≤ S ^ 2 / 2 := by
      rw [norm_mul]
      calc ‖R - R0‖ * ‖R + R0 - 2 * (c : ℂ)‖ ≤ (a0 * ε) * M :=
            mul_le_mul hRR0 hsum (norm_nonneg _) (by positivity)
        _ = S ^ 2 / 2 := by rw [ha0ε]; field_simp
    rw [hid]
    have := norm_sub_norm_le (1 - 2 * R0 * (c : ℂ) + R0 ^ 2) (-((R - R0) * (R + R0 - 2 * c)))
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  have hRn : ∀ z ∈ U, ∀ n : ℕ, ‖Rc m n z‖ ≤ an (-m) n * (‖P t0‖ + ε) := by
    intro z hz n
    unfold Rc
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (an_pos _ _)]
    apply mul_le_mul_of_nonneg_left _ (an_pos _ _).le
    have := hPz z hz
    have h2 := norm_le_insert' (P z) (P t0)
    linarith
  -- uniform bound
  set u : ℕ → ℝ := fun n => (2 / S ^ 2 * (‖P t0‖ + ε) * (2 * π) ^ (-(-m))) * cc (-m) n with hu
  have hus : Summable u := (cc_summable (-m) hs).mul_left _
  have hTb : ∀ n : ℕ, ∀ z ∈ U, ‖Tc m n z‖ ≤ u n := by
    intro n z hz
    unfold Tc
    rw [← hSdef, ← hcdef]
    have hDz := hD z hz n
    have hDpos : 0 < ‖1 - 2 * Rc m n z * (c : ℂ) + Rc m n z ^ 2‖ := lt_of_lt_of_le (by positivity) hDz
    have hn1 : ‖(1 : ℂ) / ((n : ℂ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
      rw [norm_div, norm_one]
      congr 1
      exact_mod_cast Complex.norm_natCast (n + 1)
    rw [norm_mul, hn1, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hSa : |S| ≤ 1 := Real.abs_sin_le_one _
    calc 1 / ((n : ℝ) + 1) * (‖Rc m n z‖ * |S| / ‖1 - 2 * Rc m n z * (c : ℂ) + Rc m n z ^ 2‖)
        ≤ 1 / ((n : ℝ) + 1) * (an (-m) n * (‖P t0‖ + ε) * 1 / (S ^ 2 / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply div_le_div₀ (by have := an_pos (-m) n; positivity) _ (by positivity) hDz
          exact mul_le_mul (hRn z hz n) hSa (abs_nonneg _) (by have := an_pos (-m) n; positivity)
      _ = 2 / S ^ 2 * (‖P t0‖ + ε) * (an (-m) n / ((n : ℝ) + 1)) := by
          field_simp
      _ = u n := by rw [an_div]; simp only [hu]; ring
  have hTd : ∀ n : ℕ, DifferentiableOn ℂ (Tc m n) U := by
    intro n z hz
    apply DifferentiableAt.differentiableWithinAt
    have hzs : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (hre z hz))
    have hRd : DifferentiableAt ℂ (Rc m n) z := by
      unfold Rc
      exact (differentiableAt_id.cpow_const hzs).const_mul _
    have hDne : 1 - 2 * Rc m n z * (c : ℂ) + Rc m n z ^ 2 ≠ 0 := by
      intro h0
      have := hD z hz n
      rw [h0, norm_zero] at this
      linarith
    unfold Tc
    rw [← hSdef, ← hcdef]
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.div (hRd.mul_const _) _ hDne
    exact ((differentiableAt_const _).sub ((hRd.const_mul _).mul_const _)).add (hRd.pow 2)
  have hF : DifferentiableOn ℂ (fun z => ∑' n, Tc m n z) U :=
    Complex.differentiableOn_tsum_of_summable_norm hus hTd Metric.isOpen_ball (fun n z hz => hTb n z hz)
  have hFa : AnalyticAt ℂ (fun z => ∑' n, Tc m n z) (t0 : ℂ) :=
    hF.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδp))
  have h1 : AnalyticAt ℝ (fun z => ∑' n, Tc m n z) ((Complex.ofRealCLM t0 : ℂ)) := hFa.restrictScalars
  have h3 : AnalyticAt ℝ (fun t : ℝ => (∑' n, Tc m n (t : ℂ))) t0 :=
    h1.comp (Complex.ofRealCLM.analyticAt t0)
  have h4 : AnalyticAt ℝ (fun t : ℝ => (∑' n, Tc m n (t : ℂ)).re) t0 :=
    (Complex.reCLM.analyticAt _).comp h3
  have h5 : AnalyticAt ℝ (fun t : ℝ => (-m) / (π * t)) t0 :=
    analyticAt_const.div (analyticAt_const.mul analyticAt_id) (by have := Real.pi_pos; positivity)
  refine (h5.mul h4).congr ?_
  filter_upwards [Ioi_mem_nhds ht0] with t ht
  have hT : (∑' n, Tc m n (t : ℂ)) = ((∑' n, closedTerm m t n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => Tc_real m t ht n)
  show (-m) / (π * t) * (∑' n, Tc m n (t : ℂ)).re = B m t
  rw [hT, Complex.ofReal_re]
  rfl

lemma analytic_B (m : ℝ) (hm : m < 0) : AnalyticOnNhd ℝ (B m) (Ioi 0) :=
  fun t ht => analyticAt_B m hm t ht

noncomputable def f1 (t : ℝ) : ℝ := (1 / 2 - 1 / t - 1 / (1 - Real.exp t)) / t

noncomputable def g (t : ℝ) : ℝ := (1 + Real.exp (-t)) / (2 * t) - (1 - Real.exp (-t)) / t ^ 2

lemma f1_eq (t : ℝ) (ht : 0 < t) : Real.exp (-t) * f1 t = g t * (Real.exp (-t) / (1 - Real.exp (-t))) := by
  have h1 : Real.exp t > 1 := by simpa using Real.exp_lt_exp.mpr ht
  have h2 : Real.exp (-t) = 1 / Real.exp t := by rw [Real.exp_neg]; simp
  rw [f1, g, h2]
  have h3 : 1 - Real.exp t ≠ 0 := by linarith
  have h4 : Real.exp t - 1 ≠ 0 := by linarith
  have h5 : Real.exp t ≠ 0 := by positivity
  have h6 : 1 - 1 / Real.exp t ≠ 0 := by
    rw [sub_ne_zero]; intro h; field_simp at h; linarith
  field_simp
  ring

lemma g_hasSum (t : ℝ) (ht : 0 < t) :
    HasSum (fun j : ℕ => g t * Real.exp (-(j + 1) * t)) (Real.exp (-t) * f1 t) := by
  rw [f1_eq t ht]
  have hq : ‖Real.exp (-t)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have := (hasSum_geometric_of_norm_lt_one hq).mul_left (g t * Real.exp (-t))
  have e1 : (fun j : ℕ => g t * Real.exp (-(j + 1) * t)) = fun i : ℕ => g t * Real.exp (-t) * Real.exp (-t) ^ i := by
    funext j
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have e2 : g t * (Real.exp (-t) / (1 - Real.exp (-t))) = g t * Real.exp (-t) * (1 - Real.exp (-t))⁻¹ := by
    ring
  rw [e1, e2]; exact this

lemma g_nonneg (t : ℝ) (ht : 0 < t) : 0 ≤ g t := by
  -- u(t) = t (e^t + 1) - 2 (e^t - 1) ≥ 0
  set u : ℝ → ℝ := fun t => t * (Real.exp t + 1) - 2 * (Real.exp t - 1) with hu
  have hmono : MonotoneOn u (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous u).continuousOn
    · exact (by fun_prop : Differentiable ℝ u).differentiableOn
    · intro x hx
      have hd : deriv u x = 1 - Real.exp x * (1 - x) := by
        have : HasDerivAt u ((1 * (Real.exp x + 1) + x * Real.exp x) - 2 * Real.exp x) x := by
          apply HasDerivAt.sub
          · exact (hasDerivAt_id x).mul ((Real.hasDerivAt_exp x).add_const 1)
          · simpa using ((Real.hasDerivAt_exp x).sub_const 1).const_mul 2
        rw [this.deriv]; ring
      rw [hd]
      have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have h2 : Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rw [← Real.exp_add] at h2; simp at h2
      linarith
  have hu0 : u 0 = 0 := by simp [hu]
  have hut : 0 ≤ u t := by
    have := hmono (Set.mem_Ici.mpr le_rfl) (le_of_lt ht : (0:ℝ) ≤ t) (le_of_lt ht)
    rw [hu0] at this; exact this
  simp only [hu] at hut
  rw [g]
  have he : Real.exp (-t) = 1 / Real.exp t := by rw [Real.exp_neg]; simp
  rw [he]
  have hE : 0 < Real.exp t := Real.exp_pos t
  have : (1 + 1 / Real.exp t) / (2 * t) - (1 - 1 / Real.exp t) / t ^ 2 =
      (t * (Real.exp t + 1) - 2 * (Real.exp t - 1)) / (2 * t ^ 2 * Real.exp t) := by
    field_simp
  rw [this]
  exact div_nonneg hut (by positivity)

lemma g_int (t : ℝ) (ht : 0 < t) :
    ∫ x in (0:ℝ)..1, (1 / 2 - x) * Real.exp (-(x * t)) = g t := by
  have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt
      (fun x => -(1 / 2 - x) * Real.exp (-(x * t)) / t + Real.exp (-(x * t)) / t ^ 2)
      ((1 / 2 - x) * Real.exp (-(x * t))) x := by
    intro x _
    have he : HasDerivAt (fun x => Real.exp (-(x * t))) (Real.exp (-(x * t)) * (-(1 * t))) x :=
      (((hasDerivAt_id x).mul_const t).neg).exp
    have h1 := ((((hasDerivAt_const x (1/2 : ℝ)).sub (hasDerivAt_id x)).neg).mul he).div_const t
    have h2 := he.div_const (t ^ 2)
    have ht0 : t ≠ 0 := ne_of_gt ht
    exact (h1.add h2).congr_deriv
      (by simp only [Pi.neg_apply, Pi.sub_apply, id_eq]; field_simp; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp only [g]
    rw [show -((1:ℝ) * t) = -t by ring]
    simp
    field_simp
    ring
  · apply Continuous.intervalIntegrable; fun_prop

lemma int_inner (c x : ℝ) (hx : 0 < x + c) :
    ∫ t in Ioi (0:ℝ), (1 / 2 - x) * Real.exp (-(x + c) * t) = (1 / 2 - x) / (x + c) := by
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  have hne : x + c ≠ 0 := ne_of_gt hx
  simp only [mul_zero, Real.exp_zero]
  field_simp

lemma int_inner_norm (c x : ℝ) (hx : 0 < x + c) :
    ∫ t in Ioi (0:ℝ), ‖(1 / 2 - x) * Real.exp (-(x + c) * t)‖ = |1 / 2 - x| / (x + c) := by
  simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) 0]
  have hne : x + c ≠ 0 := ne_of_gt hx
  simp only [mul_zero, Real.exp_zero]
  field_simp

lemma integrableOn_exp (c x : ℝ) (hx : 0 < x + c) :
    IntegrableOn (fun t => (1 / 2 - x) * Real.exp (-(x + c) * t)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul _

lemma prod_integrable (c : ℝ) (hc : 0 < c) :
    Integrable (Function.uncurry fun (x t : ℝ) => (1 / 2 - x) * Real.exp (-(x + c) * t))
      ((volume.restrict (uIoc (0:ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
  rw [integrable_prod_iff]
  · constructor
    · rw [ae_restrict_iff' measurableSet_uIoc]
      refine Eventually.of_forall (fun x hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      exact integrableOn_exp c x (by linarith [hx.1])
    · have : IntegrableOn (fun x : ℝ => |1 / 2 - x| / (x + c)) (Icc 0 1) := by
        apply ContinuousOn.integrableOn_Icc
        apply ContinuousOn.div (by fun_prop) (by fun_prop)
        intro x hx; linarith [hx.1]
      rw [uIoc_of_le zero_le_one]
      refine (this.mono_set Ioc_subset_Icc_self).congr_fun (fun x hx => ?_) measurableSet_Ioc
      simp only [Function.uncurry_apply_pair]
      rw [int_inner_norm c x (by linarith [hx.1])]
  · apply Continuous.aestronglyMeasurable
    fun_prop

lemma g_exp_int (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun t => g t * Real.exp (-c * t)) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), g t * Real.exp (-c * t) = (c + 1 / 2) * Real.log (1 + 1 / c) - 1 := by
  have hP := prod_integrable c hc
  have heq : ∀ t ∈ Ioi (0:ℝ), (∫ x in (0:ℝ)..1, (1 / 2 - x) * Real.exp (-(x + c) * t)) =
      g t * Real.exp (-c * t) := by
    intro t ht
    rw [← g_int t ht, ← intervalIntegral.integral_mul_const]
    congr 1; ext x
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  constructor
  · have h1 := hP.integral_prod_right
    -- integrable fun t => ∫ x, f x t ∂(vol|uIoc)
    have h2 : IntegrableOn (fun t => ∫ x in (0:ℝ)..1, (1 / 2 - x) * Real.exp (-(x + c) * t)) (Ioi 0) := by
      refine h1.congr (Eventually.of_forall (fun t => ?_))
      simp only [Function.uncurry_apply_pair]
      rw [intervalIntegral.integral_of_le zero_le_one, uIoc_of_le zero_le_one]
    exact h2.congr_fun heq measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi heq]
    rw [← intervalIntegral_integral_swap hP]
    have h3 : ∀ x ∈ uIcc (0:ℝ) 1, (∫ t in Ioi (0:ℝ), (1 / 2 - x) * Real.exp (-(x + c) * t)) =
        (c + 1 / 2) * (x + c)⁻¹ - 1 := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      rw [int_inner c x (by linarith [hx.1])]
      have hne : x + c ≠ 0 := ne_of_gt (by linarith [hx.1])
      field_simp
      ring
    rw [intervalIntegral.integral_congr h3]
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun x => x⁻¹), integral_inv]
    · simp
      have : (1 + c) / c = 1 + 1 / c := by field_simp; ring
      rw [this]
      left; rw [one_div]
    · simp only [zero_add]
      rw [uIcc_of_le (by linarith)]
      intro h; linarith [h.1]
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ (by fun_prop)
      intro x hx; rw [uIcc_of_le zero_le_one] at hx; exact ne_of_gt (by linarith [hx.1])
    · exact intervalIntegrable_const

lemma stirling_diff (j : ℕ) :
    Real.log (Stirling.stirlingSeq (j + 1)) - Real.log (Stirling.stirlingSeq (j + 2)) =
      ((j : ℝ) + 1 + 1 / 2) * Real.log (1 + 1 / ((j : ℝ) + 1)) - 1 := by
  rw [Stirling.log_stirlingSeq_formula, Stirling.log_stirlingSeq_formula]
  have hn : (0:ℝ) < (j:ℝ) + 1 := by positivity
  have h1 : Real.log ((j + 2).factorial : ℝ) = Real.log ((j + 1).factorial : ℝ) + Real.log ((j:ℝ) + 2) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]
    congr 2; push_cast; ring
  have h2 : (1:ℝ) + 1 / ((j:ℝ) + 1) = ((j:ℝ) + 2) / ((j:ℝ) + 1) := by field_simp; ring
  rw [h1, h2, Real.log_div (by positivity) (by positivity)]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp]
  ring

lemma stirling_hasSum :
    HasSum (fun j : ℕ => ((j : ℝ) + 1 + 1 / 2) * Real.log (1 + 1 / ((j : ℝ) + 1)) - 1)
      (1 - Real.log (Real.sqrt (2 * Real.pi))) := by
  set u : ℕ → ℝ := fun j => Real.log (Stirling.stirlingSeq (j + 1)) with hu
  have hd : ∀ j : ℕ, ((j : ℝ) + 1 + 1 / 2) * Real.log (1 + 1 / ((j : ℝ) + 1)) - 1 = u j - u (j + 1) := by
    intro j; rw [← stirling_diff j]
  simp_rw [hd]
  have hlim : Tendsto u atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have h := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat 1)
    exact h.log (by positivity)
  have hnn : ∀ j, 0 ≤ u j - u (j + 1) := by
    intro j
    have := Stirling.log_stirlingSeq'_antitone (Nat.le_succ j)
    simp only [Function.comp, Nat.succ_eq_add_one] at this
    simp only [hu]; linarith
  have hu0 : u 0 = 1 - Real.log (Real.sqrt 2) := by
    simp only [hu, zero_add, Stirling.stirlingSeq_one]
    rw [Real.log_div (by positivity) (by positivity), Real.log_exp]
  have hval : 1 - Real.log (Real.sqrt (2 * Real.pi)) = u 0 - Real.log (Real.sqrt Real.pi) := by
    rw [hu0, Real.sqrt_mul (by norm_num), Real.log_mul (by positivity) (by positivity)]
    ring
  rw [hval, hasSum_iff_tendsto_nat_of_nonneg hnn]
  have : (fun n => ∑ i ∈ Finset.range n, (u i - u (i + 1))) = fun n => u 0 - u n := by
    funext n; rw [Finset.sum_range_sub']
  rw [this]
  exact tendsto_const_nhds.sub hlim

lemma f1_integral :
    ∫ t in Ioi (0:ℝ), Real.exp (-t) * f1 t = 1 - Real.log (Real.sqrt (2 * Real.pi)) := by
  set F : ℕ → ℝ → ℝ := fun j t => g t * Real.exp (-((j : ℝ) + 1) * t) with hF
  have hcongr : ∀ t ∈ Ioi (0:ℝ), Real.exp (-t) * f1 t = ∑' j, F j t := by
    intro t ht
    exact (g_hasSum t ht).tsum_eq.symm
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
  have hint : ∀ j : ℕ, Integrable (F j) (volume.restrict (Ioi 0)) := by
    intro j
    exact (g_exp_int ((j : ℝ) + 1) (by positivity)).1
  have hval : ∀ j : ℕ, ∫ t in Ioi (0:ℝ), F j t =
      ((j : ℝ) + 1 + 1 / 2) * Real.log (1 + 1 / ((j : ℝ) + 1)) - 1 := by
    intro j
    exact (g_exp_int ((j : ℝ) + 1) (by positivity)).2
  have hnorm : ∀ j : ℕ, ∫ t in Ioi (0:ℝ), ‖F j t‖ = ∫ t in Ioi (0:ℝ), F j t := by
    intro j
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    show ‖F j t‖ = F j t
    rw [Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (g_nonneg t ht) (Real.exp_pos _).le
  have hsum : Summable fun j : ℕ => ∫ t in Ioi (0:ℝ), ‖F j t‖ := by
    simp_rw [hnorm, hval]
    exact stirling_hasSum.summable
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hval]
  exact stirling_hasSum.tsum_eq

end OMA.P_mo_127968

open OMA.P_mo_127968

theorem OMA.solution : type_of% @OMA.S_mo_127968.main := by
  refine ⟨fun m hm k hk => moment m hm k hk, fun m hm t ht ht2 => part2 m hm t ht ht2,
    fun m hm t ht => closedTerm_summable m hm t ht, fun m hm => analytic_B m hm,
    fun m hm => integrable_B m hm, fun t ht => B_neg_one t ht, ?_⟩
  unfold L
  have h : ∫ t in Ioi (0:ℝ), Real.exp (-t) * B (-1) t = ∫ t in Ioi (0:ℝ), Real.exp (-t) * f1 t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => by
      rw [B_neg_one t ht, f1])
  rw [h]
  exact f1_integral
