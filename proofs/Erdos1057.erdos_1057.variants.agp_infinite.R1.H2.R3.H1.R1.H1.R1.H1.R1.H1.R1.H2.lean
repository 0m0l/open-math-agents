import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Step of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1` (the logged zero-density
estimate): `H2`, the mean square of the contour integrals over well-spaced zeros and the logged density for small conductor heights, with the constant `Ctau`.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `LoggedDetector.sum_sq_EctrHalf_le`, `LoggedDensity.logged_density_small` and its dependencies),
used with the author permission; flattened into one file by the submitter.
-/
section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
noncomputable def Rpar (D : ℝ) : ℝ := D ^ (1/100 : ℝ)
lemma posLog_of_le_one {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) : Real.posLog x = 0 := by
  simp only [Real.posLog, max_eq_left_iff]
  exact Real.log_nonpos h0 hx
lemma posLog_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.posLog x = Real.log x := by
  simp only [Real.posLog, max_eq_right_iff]
  exact Real.log_nonneg hx
lemma posLog_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    Real.posLog (x * c) ≤ Real.posLog x + Real.log c := by
  rcases le_or_gt (x * c) 1 with h | h
  · rw [posLog_of_le_one (by positivity) h]
    exact add_nonneg Real.posLog_nonneg (Real.log_nonneg hc)
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h0 | h0
      · exact h0
      · exfalso; rw [← h0, zero_mul] at h; exact absurd h (by norm_num)
    rw [posLog_of_one_le h.le, Real.log_mul (ne_of_gt hx0) (by linarith)]
    have hlx : Real.log x ≤ Real.posLog x := by
      simp only [Real.posLog]
      exact le_max_right _ _
    linarith
noncomputable def bvLam (z1 z2 : ℝ) (δ : ℕ) : ℝ :=
  (μ δ : ℝ) * (Real.posLog (z2 / δ) - Real.posLog (z1 / δ)) / Real.log (z2 / z1)
lemma abs_bvLam_le_one {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (δ : ℕ) :
    |bvLam z1 z2 δ| ≤ 1 := by
  rcases Nat.eq_zero_or_pos δ with rfl | hδpos
  · simp [bvLam]
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδpos
  have hlogpos : 0 < Real.log (z2 / z1) := Real.log_pos ((one_lt_div hz1).mpr hz12)
  have hz1' : z1 ≠ 0 := ne_of_gt hz1
  have hδ' : (δ : ℝ) ≠ 0 := ne_of_gt hδR
  have hmono : Real.posLog (z1 / δ) ≤ Real.posLog (z2 / δ) :=
    Real.posLog_le_posLog (div_nonneg hz1.le hδR.le) (by gcongr)
  have hupper : Real.posLog (z2 / δ) ≤ Real.posLog (z1 / δ) + Real.log (z2 / z1) := by
    have h : z2 / (δ : ℝ) = z1 / δ * (z2 / z1) := by
      field_simp
    rw [h]
    exact posLog_mul_le (div_nonneg hz1.le hδR.le) (le_of_lt ((one_lt_div hz1).mpr hz12))
  rw [bvLam, abs_div, abs_of_pos hlogpos, div_le_one hlogpos, abs_mul]
  have h1 : |(μ δ : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : |Real.posLog (z2 / δ) - Real.posLog (z1 / δ)| ≤ Real.log (z2 / z1) := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |(μ δ : ℝ)| * |Real.posLog (z2 / δ) - Real.posLog (z1 / δ)|
      ≤ 1 * Real.log (z2 / z1) := mul_le_mul h1 h2 (abs_nonneg _) one_pos.le
    _ = Real.log (z2 / z1) := one_mul _
noncomputable def fmp (n : ℕ) : ℝ := (μ n : ℝ) * (n.totient : ℝ)
@[simp] lemma fmp_one : fmp 1 = 1 := by simp [fmp]
noncomputable def tOf (δ r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ δ), p
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
noncomputable def eulerT (χ : DirichletCharacter ℂ N) (s : ℂ) (t : ℕ) : ℂ :=
  ∏ p ∈ t.primeFactors, (1 + ((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s))
noncomputable def Mr (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊,
    ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
      * eulerT χ s (tOf δ r)
end LSeriesFactorisation
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
lemma exp_abs_le_two_mul_cosh (x : ℝ) : Real.exp |x| ≤ 2 * Real.cosh x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h, Real.cosh_eq] <;>
    [linarith [(Real.exp_pos (-x)).le]; linarith [(Real.exp_pos x).le]]
lemma norm_sin_le_exp (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin_eq]
  calc ‖Complex.sin z.re * Complex.cosh z.im + Complex.cos z.re * Complex.sinh z.im * I‖
      ≤ ‖Complex.sin z.re * Complex.cosh z.im‖ +
        ‖Complex.cos z.re * Complex.sinh z.im * I‖ := norm_add_le _ _
    _ = ‖((Real.sin z.re * Real.cosh z.im : ℝ) : ℂ)‖ +
        ‖((Real.cos z.re * Real.sinh z.im : ℝ) : ℂ) * I‖ := by
        rw [← Complex.ofReal_sin, ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
          ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    _ = |Real.sin z.re * Real.cosh z.im| + |Real.cos z.re * Real.sinh z.im| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
    _ = |Real.sin z.re| * |Real.cosh z.im| + |Real.cos z.re| * |Real.sinh z.im| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * Real.cosh |z.im| + 1 * Real.sinh |z.im| := by
        rw [abs_of_pos (Real.cosh_pos _)]
        gcongr
        · exact Real.abs_sin_le_one _
        · rw [Real.cosh_abs]
        · exact Real.abs_cos_le_one _
        · rw [Real.abs_sinh]
    _ = Real.exp |z.im| := by rw [one_mul, one_mul, Real.cosh_add_sinh]
lemma norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]
lemma Real_Gamma_le_two {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 2 := by
  have hint1 : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-t) * t ^ ((1:ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent one_pos
  have hint2 : MeasureTheory.IntegrableOn
      (fun t : ℝ => Real.exp (-t) * t ^ ((2:ℝ) - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent two_pos
  have hx0 : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hx0]
  have step : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ (x - 1) ≤
      ∫ t in Ioi (0:ℝ), (Real.exp (-t) * t ^ ((1:ℝ) - 1) +
        Real.exp (-t) * t ^ ((2:ℝ) - 1)) := by
    refine MeasureTheory.setIntegral_mono_on (Real.GammaIntegral_convergent hx0)
      (hint1.add hint2) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) < t := ht
    have hbound : t ^ (x - 1) ≤ t ^ ((1:ℝ) - 1) + t ^ ((2:ℝ) - 1) := by
      rcases le_or_gt t 1 with h | h
      · have : t ^ (x - 1) ≤ (1:ℝ) := Real.rpow_le_one ht0.le h (by linarith)
        have h0 : t ^ ((1:ℝ) - 1) = 1 := by norm_num
        have h1' : (0:ℝ) ≤ t ^ ((2:ℝ) - 1) := Real.rpow_nonneg ht0.le _
        linarith
      · have : t ^ (x - 1) ≤ t ^ ((2:ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by linarith)
        have h1' : (0:ℝ) ≤ t ^ ((1:ℝ) - 1) := Real.rpow_nonneg ht0.le _
        linarith
    have := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (-t))
    linarith [this]
  calc ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ (x - 1)
      ≤ ∫ t in Ioi (0:ℝ), (Real.exp (-t) * t ^ ((1:ℝ) - 1) +
          Real.exp (-t) * t ^ ((2:ℝ) - 1)) := step
    _ = (∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((1:ℝ) - 1)) +
        ∫ t in Ioi (0:ℝ), Real.exp (-t) * t ^ ((2:ℝ) - 1) :=
      MeasureTheory.integral_add hint1 hint2
    _ = Real.Gamma 1 + Real.Gamma 2 := by
      rw [← Real.Gamma_eq_integral one_pos, ← Real.Gamma_eq_integral two_pos]
    _ = 2 := by rw [Real.Gamma_one, Real.Gamma_two]; norm_num
lemma Real_Gamma_le_four {x : ℝ} (h1 : 1/2 ≤ x) (h2 : x ≤ 3/2) : Real.Gamma x ≤ 4 := by
  rcases le_or_gt 1 x with h | h
  · linarith [Real_Gamma_le_two h (by linarith)]
  · have hx0 : 0 < x := by linarith
    have hΓ1 : Real.Gamma (x + 1) ≤ 2 := Real_Gamma_le_two (by linarith) (by linarith)
    have hΓ2 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
    have hpos : 0 < Real.Gamma x := Real.Gamma_pos_of_pos hx0
    nlinarith
lemma rpow_mvt {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 1 ≤ x) :
    σ * (x + 1) ^ (-σ - 1) ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hderiv : ∀ y ∈ Ioo x (x + 1),
      HasDerivAt (fun y : ℝ => -(y ^ (-σ))) (σ * y ^ (-σ - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    have h0 := (Real.hasDerivAt_rpow_const (p := -σ) (x := y) (Or.inl hy0)).neg
    rw [show -(-σ * y ^ (-σ - 1)) = σ * y ^ (-σ - 1) from by ring] at h0
    exact h0
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ (-σ))) (Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    exact ((Real.hasDerivAt_rpow_const (p := -σ) (Or.inl hy0)).neg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-σ)))
    (fun y => σ * y ^ (-σ - 1)) (by linarith : x < x + 1) hcont hderiv
  have hcx : 0 < c := lt_trans hx0 hc.1
  have hmono : (x + 1) ^ (-σ - 1) ≤ c ^ (-σ - 1) :=
    Real.rpow_le_rpow_of_nonpos hcx hc.2.le (by linarith)
  have heq : σ * c ^ (-σ - 1) = x ^ (-σ) - (x + 1) ^ (-σ) := by
    rw [hc']
    have : x + 1 - x = 1 := by ring
    rw [this, div_one]
    ring
  nlinarith [hmono, hσ.le]
private lemma sum_range_rpow_aux {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 - ((K : ℝ) + 1) ^ (-σ) := by
  induction K with
  | zero =>
      have h0 : ((0:ℕ) : ℝ) ^ (-σ - 1) = 0 := by
        rw [Nat.cast_zero]; exact Real.zero_rpow (ne_of_lt (by linarith))
      have h1 : ((1:ℕ) : ℝ) ^ (-σ - 1) = 1 := by rw [Nat.cast_one]; exact Real.one_rpow _
      rw [show (0:ℕ) + 2 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
      norm_num [Real.one_rpow]
  | succ K ih =>
      rw [show K + 1 + 2 = (K + 2) + 1 from rfl, Finset.sum_range_succ, mul_add]
      have hmvt := rpow_mvt hσ (x := (K : ℝ) + 1)
        (by have := Nat.cast_nonneg (α := ℝ) K; linarith)
      have hcast : ((K + 2 : ℕ) : ℝ) = ((K : ℝ) + 1) + 1 := by push_cast; ring
      have hcast2 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      linarith
lemma sum_range_rpow_le {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have hmono : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤
      ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) := by
    have hsub : range K ⊆ range (K + 2) := fun x hx =>
      Finset.mem_range.mpr (by have := Finset.mem_range.mp hx; omega)
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => Real.rpow_nonneg (Nat.cast_nonneg k) _
  have haux := sum_range_rpow_aux hσ K
  have hpow : (0:ℝ) ≤ ((K : ℝ) + 1) ^ (-σ) := Real.rpow_nonneg (by positivity) _
  have h2 : σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 := by linarith
  have h3 : σ * ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ σ + 1 :=
    le_trans (mul_le_mul_of_nonneg_left hmono hσ.le) h2
  have h4 : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ :=
    (le_div_iff₀' hσ).mpr h3
  calc ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ := h4
    _ = 1 + 1 / σ := by rw [add_div, div_self hσ.ne']
lemma norm_cpow_sub_cpow_le {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  have hk0 : (0:ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hsne : -s ≠ 0 := by
    simp only [ne_eq, neg_eq_zero]
    intro h; rw [h] at hs; simp at hs
  have hIcc : Convex ℝ (Icc (k:ℝ) ((k:ℝ) + 1)) := convex_Icc _ _
  have hderiv : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
        ((-s) * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc (k:ℝ) ((k:ℝ) + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; nlinarith
    exact (hasDerivAt_ofReal_cpow_const hy0 hsne).hasDerivWithinAt
  have hbound : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      ‖(-s) * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hk0 hy.1
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    gcongr ‖s‖ * ?_
    exact Real.rpow_le_rpow_of_nonpos hk0 hy.1 (by linarith)
  have hx : (k:ℝ) ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨le_refl _, by linarith⟩
  have hy : (k:ℝ) + 1 ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨by linarith, le_refl _⟩
  have key := hIcc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy
  have hcast : (((k:ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hcast2 : (((k:ℝ) : ℝ) : ℂ) = ((k : ℕ) : ℂ) := by push_cast; ring
  calc ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
      = ‖(((k:ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((k:ℝ) : ℝ) : ℂ) ^ (-s)‖ := by
        rw [hcast, hcast2, norm_sub_rev]
    _ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) * ‖((k:ℝ) + 1) - (k:ℝ)‖ := key
    _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by norm_num
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
noncomputable def charSum (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ (k : ZMod N)
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine Finset.sum_nbij' (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_range.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := Finset.mem_range.mp ha
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ (n + N) = charSum χ n := by
  unfold charSum
  have hcast : ∀ j : ℕ, ((n + j : ℕ) : ZMod N) = ((n : ℕ) : ZMod N) + ((j : ℕ) : ZMod N) := by
    intro j; push_cast; ring
  have htail : ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) = 0 := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have h1 : ∑ j ∈ range N, χ ((n + j : ℕ) : ZMod N)
        = ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) := by
      rw [← sum_range_zmod (fun x => χ (((n : ℕ) : ZMod N) + x))]
      exact Finset.sum_congr rfl fun j _ => by rw [hcast]
    have h2 : ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) = ∑ x : ZMod N, χ x :=
      Fintype.sum_equiv (Equiv.addLeft ((n : ℕ) : ZMod N)) _ _ fun x => rfl
    rw [h1, h2, χ.sum_eq_zero_of_ne_one hχ]
  have hsplit : ∑ k ∈ range (n + N), χ ((k : ℕ) : ZMod N)
      = (∑ k ∈ range n, χ ((k : ℕ) : ZMod N))
        + ∑ i ∈ Finset.Ico n (n + N), χ ((i : ℕ) : ZMod N) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact (Finset.sum_Ico_consecutive _ (Nat.zero_le n) (Nat.le_add_right n N)).symm
  rw [hsplit, htail, add_zero]
private lemma charSum_mod (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ n = charSum χ (n % N) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [Nat.mod_eq_of_lt h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖charSum χ n‖ ≤ N := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [charSum_mod χ hχ]
  calc ‖∑ k ∈ range (n % N), χ ((k : ℕ) : ZMod N)‖
      ≤ ∑ k ∈ range (n % N), ‖χ ((k : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1:ℝ) := Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt n hN).le
private lemma char_zero_val (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ ((0 : ℕ) : ZMod N) = 0 := by
  have hN1 : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hN : 1 < N := by
    have := NeZero.ne N; omega
  have : Fact (1 < N) := ⟨hN⟩
  have : ¬IsUnit ((0 : ℕ) : ZMod N) := by
    rw [Nat.cast_zero]
    exact not_isUnit_zero
  exact χ.map_nonunit this
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
noncomputable def Aterm (χ : DirichletCharacter ℂ N) (s : ℂ) (k : ℕ) : ℂ :=
  charSum χ (k + 1) * (((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))
noncomputable def Afun (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k, Aterm χ s k
omit [NeZero N] in
private lemma abel_identity (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, Aterm χ s k) + charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp [Aterm, charSum]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := Aterm χ s)]
      have hcs : charSum χ (M + 2) = charSum χ (M + 1) + χ ((M + 1 : ℕ) : ZMod N) := by
        unfold charSum; rw [Finset.sum_range_succ]
      rw [Aterm, hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖Aterm χ s k‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : charSum χ 1 = 0 := by
      unfold charSum; rw [Finset.sum_range_one, char_zero_val χ hχ]
    rw [Aterm, h0, zero_mul, norm_zero, Nat.cast_zero,
      Real.zero_rpow (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [Aterm, norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖charSum χ (k + 1)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (Nat.cast_nonneg N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (Real.summable_nat_rpow.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖Aterm χ s k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖Afun χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖Afun χ s‖ ≤ ∑' k, ‖Aterm χ s k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = Afun χ s := by
  have hs0 : 0 < s.re := lt_trans one_pos hs
  have hsne : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs
  have hterm : ∀ k : ℕ, LSeries.term (χ ·) s k = χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [LSeries.term_zero]
      have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
      rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero]
    · rw [LSeries.term_of_ne_zero hk, Complex.cpow_neg, div_eq_mul_inv]
  have h1 : Tendsto (fun M => ∑ k ∈ range M, LSeries.term (χ ·) s k) atTop
      (𝓝 (LSeries (χ ·) s)) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M => ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (χ ·) s)) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr h1
    refine this.congr fun M => Finset.sum_congr rfl fun k _ => hterm k
  have h3 : Tendsto (fun M => (∑ k ∈ range M, Aterm χ s k) +
      charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, Aterm χ s k) atTop (𝓝 (Afun χ s)) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · have h0 : ((0:ℕ) : ℂ) = 0 := Nat.cast_zero
        rw [h0, Complex.zero_cpow (neg_ne_zero.mpr hsne), mul_zero, norm_zero,
          Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -s.re ≠ 0), mul_zero]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0, Complex.neg_re]
        rw [hnn]
        exact mul_le_mul_of_nonneg_right (norm_charSum_le χ hχ (M + 1))
          (Real.rpow_nonneg hM0.le _)
    have htend : Tendsto (fun M : ℕ => (N : ℝ) * (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      have := (hbase.comp tendsto_natCast_atTop_atTop).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hb htend
  have := h4.add h5
  rw [add_zero] at this
  exact tendsto_nhds_unique h3 this
private lemma differentiableOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (Afun χ) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (Afun χ) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    have := h2.1
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => Aterm χ s 0) = fun _ => 0 := by
        funext w
        have : charSum χ 1 = 0 := by
          unfold charSum; rw [Finset.sum_range_one, char_zero_val χ hχ]
        rw [Aterm, this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => Aterm χ s k) := by
        unfold Aterm
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖Aterm χ w k‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
      _ ≤ (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0),
              Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h1 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have h2 : ‖w‖ ≤ ‖s₀‖ + r := hnorm w hw
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            calc (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1)
                = (N : ℝ) * (‖w‖ * (k : ℝ) ^ (-w.re - 1)) := by ring
              _ ≤ (N : ℝ) * ((‖s₀‖ + r) * (k : ℝ) ^ (-r - 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h2 hrw h3 h4) h1
              _ = (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by ring
private lemma LFunction_eqOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Set.EqOn (DirichletCharacter.LFunction χ) (Afun χ) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = Complex.re ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage Complex.continuous_re
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := Afun χ) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
  · exact ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  · exact (differentiableOn_Afun χ hχ).analyticOnNhd hopen
  · exact (convex_halfSpace_re_gt 0).isPreconnected
  · show (0:ℝ) < (2:ℂ).re
    norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := by
      have : IsOpen {s : ℂ | 1 < s.re} := by
        have : {s : ℂ | 1 < s.re} = Complex.re ⁻¹' (Set.Ioi 1) := rfl
        rw [this]
        exact isOpen_Ioi.preimage Complex.continuous_re
      refine this.mem_nhds ?_
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_Afun χ hχ hz]
theorem norm_LFunction_le_of_re_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  rw [LFunction_eqOn_Afun χ hχ (by exact hs : s ∈ {s : ℂ | 0 < s.re})]
  exact norm_Afun_le χ hχ hs
theorem norm_LFunction_le_of_one_quarter_le_re (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N : ℝ) * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by
      rw [div_le_iff₀ hs0]; linarith
    linarith
  have hN0 : (0:ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) :=
        norm_LFunction_le_of_re_pos χ hχ hs0
    _ ≤ (N : ℝ) * (2 + ‖s‖) * 5 := by
        have hb : (0:ℝ) ≤ 1 + 1 / s.re := by positivity
        have hs2 : ‖s‖ ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
        nlinarith [norm_nonneg s, mul_nonneg hN0 (norm_nonneg s)]
    _ = 5 * (N : ℝ) * (2 + ‖s‖) := by ring
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
private lemma sum_inv_sq_tail_le (K : ℕ) :
    ∑ j ∈ range K, (((j : ℝ) + 2) ^ 2)⁻¹ ≤ 2/3 - ((K : ℝ) + 3/2)⁻¹ := by
  induction K with
  | zero => norm_num
  | succ K ih =>
      rw [Finset.sum_range_succ]
      have h1 : (0:ℝ) < (K : ℝ) + 3/2 := by positivity
      have h2 : (0:ℝ) < (K : ℝ) + 5/2 := by positivity
      have h3 : (0:ℝ) < ((K : ℝ) + 2) ^ 2 := by positivity
      have key : (((K : ℝ) + 2) ^ 2)⁻¹ ≤ ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹ := by
        have heq : ((K : ℝ) + 3/2)⁻¹ - ((K : ℝ) + 5/2)⁻¹
            = (((K : ℝ) + 3/2) * ((K : ℝ) + 5/2))⁻¹ := by
          field_simp
          ring
        rw [heq]
        gcongr
        nlinarith
      have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have : ((K : ℝ) + 1) + 3/2 = (K : ℝ) + 5/2 := by ring
      rw [this]
      linarith
private lemma summable_inv_sq_shift :
    Summable fun j : ℕ => (((j : ℝ) + 2) ^ 2)⁻¹ := by
  have h := (Real.summable_nat_rpow (p := (-2:ℝ))).mpr (by norm_num)
  have h2 := (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ)) ^ ((-2):ℝ)) 2).mpr h
  refine h2.congr fun j => ?_
  have hj : (0:ℝ) < (j : ℝ) + 2 := by positivity
  have hcast : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
  rw [hcast, Real.rpow_neg hj.le, Real.rpow_two]
theorem one_third_le_norm_LFunction_of_two_le_re (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 2 ≤ s.re) : 1/3 ≤ ‖DirichletCharacter.LFunction χ s‖ := by
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs1
  have hsum1 : Summable fun n => LSeries.term (χ ·) s (n + 1) :=
    (summable_nat_add_iff 1).mpr hsum
  have hsum2 : Summable fun n => LSeries.term (χ ·) s (n + 2) := by
    have := (summable_nat_add_iff 2).mpr hsum
    exact this
  have hsplit : LSeries (χ ·) s = LSeries.term (χ ·) s 0 + (LSeries.term (χ ·) s 1 +
      ∑' n, LSeries.term (χ ·) s (n + 2)) := by
    rw [LSeries, hsum.tsum_eq_zero_add, hsum1.tsum_eq_zero_add]
  have hterm0 : LSeries.term (χ ·) s 0 = 0 := LSeries.term_zero _ _
  have hterm1 : LSeries.term (χ ·) s 1 = 1 := by
    rw [LSeries.term_of_ne_zero one_ne_zero]
    norm_num
  have htail : ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ 2/3 := by
    have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) s (n + 2)‖ ≤ (((n : ℝ) + 2) ^ 2)⁻¹ := by
      intro n
      rw [LSeries.term_of_ne_zero (by omega : n + 2 ≠ 0), norm_div]
      have hpos : (0:ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hnorm : ‖((n + 2 : ℕ) : ℂ) ^ s‖ = ((n + 2 : ℕ) : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
      rw [hnorm]
      have hchi : ‖χ (((n + 2 : ℕ)) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
      have hden : (((n : ℝ) + 2) ^ 2) ≤ ((n + 2 : ℕ) : ℝ) ^ s.re := by
        have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        calc ((n : ℝ) + 2) ^ 2 = ((n : ℝ) + 2) ^ ((2:ℕ) : ℝ) := by
              rw [Real.rpow_natCast]
          _ ≤ ((n : ℝ) + 2) ^ s.re := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
              exact_mod_cast hs
      have hden0 : (0:ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
      calc ‖χ (((n + 2 : ℕ)) : ZMod N)‖ / ((n + 2 : ℕ) : ℝ) ^ s.re
          ≤ 1 / (((n : ℝ) + 2) ^ 2) := div_le_div₀ zero_le_one hchi hden0 hden
        _ = (((n : ℝ) + 2) ^ 2)⁻¹ := one_div _
    have hsumnorm : Summable fun n => ‖LSeries.term (χ ·) s (n + 2)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound summable_inv_sq_shift
    calc ‖∑' n, LSeries.term (χ ·) s (n + 2)‖ ≤ ∑' n, ‖LSeries.term (χ ·) s (n + 2)‖ :=
          norm_tsum_le_tsum_norm hsumnorm
      _ ≤ ∑' n : ℕ, (((n : ℝ) + 2) ^ 2)⁻¹ :=
          hsumnorm.tsum_le_tsum hbound summable_inv_sq_shift
      _ ≤ 2/3 := by
          apply Real.tsum_le_of_sum_range_le (fun n => by positivity)
          intro K
          have := sum_inv_sq_tail_le K
          have h0 : (0:ℝ) < ((K : ℝ) + 3/2)⁻¹ := by positivity
          linarith
  rw [hsplit, hterm0, hterm1, zero_add]
  set R := ∑' n, LSeries.term (χ ·) s (n + 2)
  have := norm_add_le (1 + R) (-R)
  simp only [add_neg_cancel_right, norm_neg] at this
  have h1 : ‖(1:ℂ)‖ = 1 := norm_one
  rw [h1] at this
  linarith
end TwoLine
section PLStrip
lemma norm_Gamma_sq_of_re_half {w : ℂ} (hw : w.re = 1/2) :
    ‖Complex.Gamma w‖ ^ 2 = π / Real.cosh (π * w.im) := by
  have hconj : (starRingEnd ℂ) w = 1 - w := by
    apply Complex.ext
    · simp [hw]; norm_num
    · simp
  have h1 : Complex.Gamma w * Complex.Gamma (1 - w) = ↑π / Complex.sin (↑π * w) :=
    Complex.Gamma_mul_Gamma_one_sub w
  rw [← hconj, Complex.Gamma_conj] at h1
  have hsin : Complex.sin (↑π * w) = ↑(Real.cosh (π * w.im)) := by
    have hw' : (↑π * w) = ↑(π/2) + ↑(π * w.im) * I := by
      apply Complex.ext
      · simp [Complex.mul_re, hw]; ring
      · simp [Complex.mul_im, hw]
    rw [hw', Complex.sin_add]
    have h2 : Complex.sin ↑(π/2) = 1 := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one]
    have h3 : Complex.cos ↑(π/2) = 0 := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    rw [h2, h3, Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  rw [hsin] at h1
  have h2 : Complex.Gamma w * (starRingEnd ℂ) (Complex.Gamma w)
      = ↑(‖Complex.Gamma w‖ ^ 2) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h2, ← Complex.ofReal_div] at h1
  exact_mod_cast h1
private lemma im_pi_mul (a : ℝ) (z : ℂ) : (↑π * (z + ↑a) / 2).im = π * z.im / 2 := by
  have h : ↑π * (z + ↑a) / 2 = ↑(π/2) * (z + ↑a) := by
    push_cast; ring
  rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.ofReal_im, add_zero, zero_mul, add_zero]
  ring
private lemma norm_sin_pi_mul_le (a : ℝ) (z : ℂ) :
    ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  rw [im_pi_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
lemma norm_Gamma_one_sub_mul_sin_le (a : ℝ) {s : ℂ}
    (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖Complex.Gamma (1 - s) * Complex.sin (↑π * (s + ↑a) / 2)‖ ≤ 3 * (2 + ‖s‖) := by
  set F : ℂ → ℂ :=
    fun z => Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2) / (2 - z) with hF
  have hden_ne : ∀ z : ℂ, z.re < 1 → (2 : ℂ) - z ≠ 0 := by
    intro z hz h
    have : ((2:ℂ) - z).re = 0 := by rw [h]; simp
    rw [Complex.sub_re] at this
    norm_num at this
    linarith [this]
  have hden_ge : ∀ z : ℂ, z.re ≤ 1/2 → (3/2 : ℝ) ≤ ‖(2:ℂ) - z‖ := by
    intro z hz
    have h1' : ((2:ℂ) - z).re = 2 - z.re := by simp
    calc (3/2 : ℝ) ≤ 2 - z.re := by linarith
      _ ≤ |((2:ℂ) - z).re| := by rw [h1']; exact le_abs_self _
      _ ≤ ‖(2:ℂ) - z‖ := Complex.abs_re_le_norm _
  have hΓbound : ∀ z : ℂ, -(1/2 : ℝ) ≤ z.re → z.re ≤ 1/2 →
      ‖Complex.Gamma (1 - z)‖ ≤ 4 := by
    intro z hza hzb
    have hre : (1 - z : ℂ).re = 1 - z.re := by simp
    have hpos : 0 < (1 - z : ℂ).re := by rw [hre]; linarith
    refine (norm_Gamma_le_Gamma_re hpos).trans ?_
    rw [hre]
    exact Real_Gamma_le_four (by linarith) (by linarith)
  have main : ‖F s‖ ≤ 3 := by
    apply PhragmenLindelof.vertical_strip (a := -(1/2 : ℝ)) (b := (1/2 : ℝ)) (C := 3)
    · have hdiff : DifferentiableOn ℂ F {z : ℂ | z.re < 1} := by
        intro z hz
        have hz1 : z.re < 1 := hz
        have hΓ : DifferentiableAt ℂ (fun w : ℂ => Complex.Gamma (1 - w)) z := by
          have hne : ∀ m : ℕ, 1 - z ≠ -m := by
            intro m h
            have := congrArg Complex.re h
            simp at this
            have hm : (0:ℝ) ≤ (m:ℝ) := Nat.cast_nonneg m
            linarith
          exact (Complex.differentiableAt_Gamma _ hne).comp z (by fun_prop)
        have hsin : DifferentiableAt ℂ (fun w : ℂ => Complex.sin (↑π * (w + ↑a) / 2)) z := by
          apply Complex.differentiable_sin.differentiableAt.comp
          fun_prop
        exact ((hΓ.mul hsin).div (by fun_prop) (hden_ne z hz1)).differentiableWithinAt
      apply DifferentiableOn.diffContOnCl
      refine hdiff.mono ?_
      have hsub : closure (Complex.re ⁻¹' (Set.Ioo (-(1/2:ℝ)) (1/2)))
          ⊆ Complex.re ⁻¹' (Set.Icc (-(1/2:ℝ)) (1/2)) :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      refine hsub.trans ?_
      intro z hz
      have := hz.2
      show z.re < 1
      linarith
    · refine ⟨π/2, ?_, 5, ?_⟩
      · rw [show (1/2 : ℝ) - -(1/2) = 1 by norm_num, div_one]
        linarith [Real.pi_pos]
      · rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        rw [Filter.eventually_inf_principal]
        apply Filter.Eventually.of_forall
        intro z hz
        have hz1 : -(1/2:ℝ) < z.re := hz.1
        have hz2 : z.re < 1/2 := hz.2
        have hFle : ‖F z‖ ≤ 3 * Real.exp (π/2 * |z.im|) := by
          rw [hF]
          simp only []
          rw [norm_div, norm_mul]
          have hd := hden_ge z hz2.le
          have hnum : ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖
              ≤ 4 * Real.exp (π/2 * |z.im|) := by
            have h1' := hΓbound z hz1.le hz2.le
            have h2' := norm_sin_pi_mul_le a z
            have h3' : Real.exp (π * |z.im| / 2) = Real.exp (π/2 * |z.im|) := by ring_nf
            rw [h3'] at h2'
            nlinarith [norm_nonneg (Complex.Gamma (1 - z)),
              norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)), Real.exp_pos (π/2 * |z.im|)]
          rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
          nlinarith [Real.exp_pos (π/2 * |z.im|)]
        have hexp : 3 * Real.exp (π/2 * |z.im|) ≤
            Real.exp (5 * Real.exp (π/2 * |z.im|)) := by
          set y := Real.exp (π/2 * |z.im|) with hy
          have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
          have h3 : (3:ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (2:ℝ)
            linarith
          calc 3 * y ≤ Real.exp 2 * y := by nlinarith
            _ = Real.exp (2 + π/2 * |z.im|) := by
                rw [Real.exp_add, hy]
            _ ≤ Real.exp (5 * y) := by
                apply Real.exp_le_exp.mpr
                have h5 := Real.add_one_le_exp (π/2 * |z.im|)
                rw [← hy] at h5
                linarith [hy1]
        rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hFle.trans hexp
    · intro z hz
      set t := z.im with ht
      have h1z : (1 : ℂ) - z = ((1/2 : ℂ) + (-t : ℝ) * I) + 1 := by
        apply Complex.ext
        · simp [hz]; norm_num
        · simp [ht]
      have hw : ((1/2 : ℂ) + (-t : ℝ) * I).re = 1/2 := by simp
      have hwne : (1/2 : ℂ) + (-t : ℝ) * I ≠ 0 := by
        intro h
        have := congrArg Complex.re h
        rw [hw] at this
        norm_num at this
      have hΓrec : Complex.Gamma (1 - z)
          = ((1/2 : ℂ) + (-t : ℝ) * I) * Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I) := by
        rw [h1z, Complex.Gamma_add_one _ hwne]
      have hΓsq : ‖Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)‖ ^ 2
          = π / Real.cosh (π * t) := by
        rw [norm_Gamma_sq_of_re_half hw]
        have him : ((1/2 : ℂ) + (-t : ℝ) * I).im = -t := by simp
        rw [him, mul_neg, Real.cosh_neg]
      have hwsq : ‖(1/2 : ℂ) + (-t : ℝ) * I‖ ^ 2 = 1/4 + t^2 := by
        rw [← Complex.normSq_eq_norm_sq]
        rw [show (1/2 : ℂ) + (-t : ℝ) * I = ((1/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by push_cast; rfl]
        rw [Complex.normSq_add_mul_I]
        ring
      have hdsq : ‖(2:ℂ) - z‖ ^ 2 = 25/4 + t^2 := by
        rw [← Complex.normSq_eq_norm_sq]
        have : (2:ℂ) - z = ((5/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
          apply Complex.ext
          · simp [hz]; norm_num
          · simp [ht]
        rw [this, Complex.normSq_add_mul_I]
        ring
      have hsin := norm_sin_pi_mul_le a z
      have hcosh := exp_abs_le_two_mul_cosh (π * t)
      have habs : |π * t| = π * |t| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [habs] at hcosh
      have hcoshpos : 0 < Real.cosh (π * t) := Real.cosh_pos _
      have hsinexp : ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ Real.exp (π * |t|) := by
        have h := hsin
        have h2 : Real.exp (π * |t| / 2) ^ 2 = Real.exp (π * |t|) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        nlinarith [norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)), Real.exp_pos (π * |t| / 2)]
      rw [hF]
      simp only []
      rw [norm_div, norm_mul, hΓrec, norm_mul]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge z (by rw [hz]; norm_num)))]
      have hsq : (‖(1/2 : ℂ) + (-t : ℝ) * I‖ * ‖Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)‖ *
          ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2 ≤ (3 * ‖(2:ℂ) - z‖) ^ 2 := by
        have expand : (‖(1/2 : ℂ) + (-t : ℝ) * I‖ * ‖Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)‖ *
            ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
            = (1/4 + t^2) * (π / Real.cosh (π * t)) *
              ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 := by
          rw [mul_pow, mul_pow, hwsq, hΓsq]
        rw [expand, mul_pow, hdsq]
        have hπ4 : π ≤ 4 := Real.pi_le_four
        have hcosh' : Real.exp (π * |t|) / Real.cosh (π * t) ≤ 2 := by
          rw [div_le_iff₀ hcoshpos]; linarith
        have hkey : (π / Real.cosh (π * t)) * ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ 2 * π := by
          have h1' : (π / Real.cosh (π * t)) * ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2
              ≤ (π / Real.cosh (π * t)) * Real.exp (π * |t|) := by
            apply mul_le_mul_of_nonneg_left hsinexp (by positivity)
          have h2' : (π / Real.cosh (π * t)) * Real.exp (π * |t|)
              = π * (Real.exp (π * |t|) / Real.cosh (π * t)) := by ring
          rw [h2'] at h1'
          have h3' : π * (Real.exp (π * |t|) / Real.cosh (π * t)) ≤ π * 2 :=
            mul_le_mul_of_nonneg_left hcosh' Real.pi_pos.le
          linarith
        have hsinsq : 0 ≤ ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 := sq_nonneg _
        nlinarith [Real.pi_pos, sq_nonneg t]
      have h3z : (0:ℝ) ≤ 3 * ‖(2:ℂ) - z‖ := by positivity
      nlinarith [hsq, norm_nonneg ((1/2 : ℂ) + (-t : ℝ) * I),
        norm_nonneg (Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I)),
        norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)),
        mul_nonneg (mul_nonneg (norm_nonneg ((1/2 : ℂ) + (-t : ℝ) * I))
          (norm_nonneg (Complex.Gamma ((1/2 : ℂ) + (-t : ℝ) * I))))
          (norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)))]
    · intro z hz
      set t := z.im with ht
      have h1z : ((1 : ℂ) - z).re = 1/2 := by simp [hz]; norm_num
      have hΓsq : ‖Complex.Gamma (1 - z)‖ ^ 2 = π / Real.cosh (π * t) := by
        rw [norm_Gamma_sq_of_re_half h1z]
        have him : ((1:ℂ) - z).im = -t := by simp [ht]
        rw [him, mul_neg, Real.cosh_neg]
      have hsin := norm_sin_pi_mul_le a z
      have hcosh := exp_abs_le_two_mul_cosh (π * t)
      have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      rw [habs] at hcosh
      have hcoshpos : 0 < Real.cosh (π * t) := Real.cosh_pos _
      have hsinexp : ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ Real.exp (π * |t|) := by
        have h2 : Real.exp (π * |t| / 2) ^ 2 = Real.exp (π * |t|) := by
          rw [sq, ← Real.exp_add]
          congr 1
          ring
        nlinarith [norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)), Real.exp_pos (π * |t| / 2)]
      rw [hF]
      simp only []
      rw [norm_div, norm_mul]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge z (by rw [hz])))]
      have hd := hden_ge z (by rw [hz])
      have hsq : (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
          ≤ 2 * π := by
        rw [mul_pow, hΓsq]
        have hπ4 : π ≤ 4 := Real.pi_le_four
        have h1' : (π / Real.cosh (π * t)) * ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2
            ≤ (π / Real.cosh (π * t)) * Real.exp (π * |t|) :=
          mul_le_mul_of_nonneg_left hsinexp (by positivity)
        have hcosh' : Real.exp (π * |t|) / Real.cosh (π * t) ≤ 2 := by
          rw [div_le_iff₀ hcoshpos]; linarith
        have h2' : (π / Real.cosh (π * t)) * Real.exp (π * |t|)
            = π * (Real.exp (π * |t|) / Real.cosh (π * t)) := by ring
        rw [h2'] at h1'
        have h3' : π * (Real.exp (π * |t|) / Real.cosh (π * t)) ≤ π * 2 :=
          mul_le_mul_of_nonneg_left hcosh' Real.pi_pos.le
        linarith
      have hπ4 : π ≤ 4 := Real.pi_le_four
      nlinarith [norm_nonneg (Complex.Gamma (1 - z)),
        norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)),
        mul_nonneg (norm_nonneg (Complex.Gamma (1 - z)))
          (norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2))), Real.pi_pos]
    · exact h1
    · exact h2
  have hne : (2:ℂ) - s ≠ 0 := hden_ne s (by linarith)
  have hFs : ‖Complex.Gamma (1 - s) * Complex.sin (↑π * (s + ↑a) / 2)‖
      = ‖F s‖ * ‖(2:ℂ) - s‖ := by
    rw [hF]
    simp only []
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  rw [hFs]
  have hle : ‖(2:ℂ) - s‖ ≤ 2 + ‖s‖ := by
    calc ‖(2:ℂ) - s‖ ≤ ‖(2:ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ = 2 + ‖s‖ := by norm_num
  calc ‖F s‖ * ‖(2:ℂ) - s‖ ≤ 3 * ‖(2:ℂ) - s‖ :=
        mul_le_mul_of_nonneg_right main (norm_nonneg _)
    _ ≤ 3 * (2 + ‖s‖) := by linarith
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
private lemma inv_mul_neg_one_m1 (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ⁻¹ (-1) = 1 := by
  have h : (χ * χ⁻¹) (-1) = 1 := by
    rw [mul_inv_cancel]
    exact MulChar.one_apply isUnit_one.neg
  rwa [MulChar.mul_apply] at h
omit [NeZero N] in
private lemma even_inv_m1 {χ : DirichletCharacter ℂ N} (h : χ.Even) : (χ⁻¹).Even := by
  have := inv_mul_neg_one_m1 χ
  rw [h] at this
  rwa [one_mul] at this
omit [NeZero N] in
private lemma odd_inv_m1 {χ : DirichletCharacter ℂ N} (h : χ.Odd) : (χ⁻¹).Odd := by
  have hmul := inv_mul_neg_one_m1 χ
  rw [h] at hmul
  show χ⁻¹ (-1) = -1
  linear_combination -hmul
private lemma norm_gaussSum_le (χ : DirichletCharacter ℂ N) :
    ‖gaussSum χ ZMod.stdAddChar‖ ≤ N := by
  rw [gaussSum]
  calc ‖∑ a : ZMod N, χ a * ZMod.stdAddChar a‖
      ≤ ∑ a : ZMod N, ‖χ a * ZMod.stdAddChar a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod N, (1:ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul]
        have h1 := χ.norm_le_one x
        have h2 : ‖ZMod.stdAddChar (N := N) x‖ = 1 := by
          rw [ZMod.stdAddChar_apply]
          exact Circle.norm_coe _
        rw [h2, mul_one]
        exact h1
    _ = N := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card]
        simp
private lemma norm_rootNumber_le (χ : DirichletCharacter ℂ N) :
    ‖DirichletCharacter.rootNumber χ‖ ≤ N := by
  classical
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  rw [DirichletCharacter.rootNumber]
  rw [norm_div, norm_div]
  have hI : ∀ b : ℕ, ‖(I : ℂ) ^ b‖ = 1 := fun b => by
    rw [norm_pow, Complex.norm_I, one_pow]
  have hNhalf : ‖((N : ℂ)) ^ ((1:ℂ)/2)‖ = (N:ℝ) ^ ((1:ℝ)/2) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    norm_num
  have h1 : (1:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2) := Real.one_le_rpow hN1 (by norm_num)
  rw [hI, div_one, hNhalf]
  calc ‖gaussSum χ ZMod.stdAddChar‖ / (N:ℝ) ^ ((1:ℝ)/2)
      ≤ ‖gaussSum χ ZMod.stdAddChar‖ / 1 := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h1
    _ = ‖gaussSum χ ZMod.stdAddChar‖ := div_one _
    _ ≤ N := norm_gaussSum_le χ
private lemma one_sub_ne_neg_nat_m1 {s : ℂ} (hs : s.re ≤ 1/2) :
    ∀ n : ℕ, (1:ℂ) - s ≠ -n := by
  intro n h
  have := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith
private lemma LFunction_left_even_m1 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hE : χ.Even) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre1s : 0 < (1 - s : ℂ).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hEinv : (χ⁻¹).Even := even_inv_m1 hE
  have hΓne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ (1 - s) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hEinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ s)⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2) * (Complex.Gammaℝ (1 - s))⁻¹ := by
    have h := Complex.inv_Gammaℝ_one_sub (s := 1 - s) (one_sub_ne_neg_nat_m1 hs)
    rw [sub_sub_cancel] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.cos_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hE.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
private lemma LFunction_left_odd_m1 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hO : χ.Odd) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre2s : 0 < ((1 - s : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith
  have hOinv : (χ⁻¹).Odd := odd_inv_m1 hO
  have hΓne : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre2s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ ((1 - s) + 1) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hOinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ (s + 1))⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2) * (Complex.Gammaℝ ((1 - s) + 1))⁻¹ := by
    have h := Complex.inv_Gammaℝ_two_sub (s := 1 - s) (one_sub_ne_neg_nat_m1 hs)
    rw [show (2:ℂ) - (1 - s) = s + 1 from by ring] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.sin_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hO.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
private lemma norm_GammaC_mul_trig_le {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2)
    {T : ℂ} (hT : T = Complex.sin (↑π * s / 2) ∨ T = Complex.cos (↑π * s / 2)) :
    ‖Complex.Gammaℂ (1 - s) * T‖ ≤ 6 * (2 + ‖s‖) := by
  have hstrip : ‖Complex.Gamma (1 - s) * T‖ ≤ 3 * (2 + ‖s‖) := by
    rcases hT with rfl | rfl
    · have := norm_Gamma_one_sub_mul_sin_le 0 h1 h2
      rw [show ((0:ℝ):ℂ) = 0 from by norm_num, add_zero] at this
      exact this
    · have := norm_Gamma_one_sub_mul_sin_le 1 h1 h2
      rw [show ↑π * (s + ((1:ℝ):ℂ)) / 2 = ↑π/2 - -(↑π * s / 2) from by push_cast; ring,
        Complex.sin_pi_div_two_sub, Complex.cos_neg] at this
      exact this
  have hpow : ‖((2:ℂ) * ↑π) ^ (-(1 - s))‖ ≤ 1 := by
    rw [show ((2:ℂ) * ↑π) = (((2 * π : ℝ)):ℂ) from by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.two_le_pi]
    · rw [Complex.neg_re, Complex.sub_re, Complex.one_re]
      linarith
  have hexpand : Complex.Gammaℂ (1 - s) * T
      = 2 * (((2:ℂ) * ↑π) ^ (-(1 - s))) * (Complex.Gamma (1 - s) * T) := by
    rw [Complex.Gammaℂ_def]
    ring
  rw [hexpand, norm_mul, norm_mul]
  have h2' : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2']
  calc 2 * ‖((2:ℂ) * ↑π) ^ (-(1 - s))‖ * ‖Complex.Gamma (1 - s) * T‖
      ≤ 2 * 1 * (3 * (2 + ‖s‖)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left hpow (by norm_num)
        · exact hstrip
        · exact norm_nonneg _
        · norm_num
    _ = 6 * (2 + ‖s‖) := by ring
theorem norm_LFunction_le_left_strip {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hb1 : ‖(N:ℂ) ^ ((1:ℂ)/2 - s)‖ ≤ (N:ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    calc (N:ℝ) ^ ((1:ℂ)/2 - s).re ≤ (N:ℝ) ^ (1:ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le hN1
          rw [Complex.sub_re]
          norm_num
          linarith
      _ = (N:ℝ) := Real.rpow_one _
  have hb2 := norm_rootNumber_le χ
  have hb4 : ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖ ≤ 3 * (N:ℝ) * (2 + ‖s‖) := by
    have hinv1 : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hre : 0 < (1 - s : ℂ).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have hre' : (1 - s : ℂ).re = 1 - s.re := by
      rw [Complex.sub_re, Complex.one_re]
    have h := norm_LFunction_le_of_re_pos χ⁻¹ hinv1 hre
    have hfrac : 1 + 1 / (1 - s : ℂ).re ≤ 3 := by
      rw [hre']
      have hpos : (0:ℝ) < 1 - s.re := by linarith
      have : 1 / (1 - s.re) ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
    have hnorm1s : ‖(1 - s : ℂ)‖ ≤ 2 + ‖s‖ := by
      calc ‖(1 - s : ℂ)‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ := by rw [norm_one]
        _ ≤ 2 + ‖s‖ := by linarith
    calc ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
        ≤ (N:ℝ) * ‖(1 - s : ℂ)‖ * (1 + 1 / (1 - s : ℂ).re) := h
      _ ≤ (N:ℝ) * (2 + ‖s‖) * 3 := by
          have hfr0 : (0:ℝ) ≤ 1 + 1 / (1 - s : ℂ).re := by
            rw [hre']
            have : (0:ℝ) < 1 - s.re := by linarith
            positivity
          have := mul_le_mul (mul_le_mul_of_nonneg_left hnorm1s hNpos.le) hfrac hfr0
            (by positivity : (0:ℝ) ≤ (N:ℝ) * (2 + ‖s‖))
          linarith [this]
      _ = 3 * (N:ℝ) * (2 + ‖s‖) := by ring
  have hfinal : ∀ T : ℂ, (T = Complex.sin (↑π * s / 2) ∨ T = Complex.cos (↑π * s / 2)) →
      ‖(N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * T) * DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
      ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by
    intro T hT
    have hb3 := norm_GammaC_mul_trig_le h1 h2 hT
    rw [norm_mul, norm_mul, norm_mul]
    have hnn : (0:ℝ) ≤ 2 + ‖s‖ := by positivity
    calc ‖(N:ℂ) ^ ((1:ℂ)/2 - s)‖ * ‖DirichletCharacter.rootNumber χ‖ *
        ‖Complex.Gammaℂ (1 - s) * T‖ * ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
        ≤ (N:ℝ) * (N:ℝ) * (6 * (2 + ‖s‖)) * (3 * (N:ℝ) * (2 + ‖s‖)) := by
          gcongr
      _ = 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by ring
  rcases χ.even_or_odd with hE | hO
  · rw [LFunction_left_even_m1 hχp hχ hE h2]
    exact hfinal _ (Or.inl rfl)
  · rw [LFunction_left_odd_m1 hχp hχ hO h2]
    exact hfinal _ (Or.inr rfl)
theorem norm_LFunction_le_of_neg_half_le_re {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hb : (1:ℝ) ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
  have hbN : (1:ℝ) ≤ (N:ℝ) * (2 + ‖s‖) := by nlinarith
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by linarith
  have hb0 : (0:ℝ) ≤ 2 + ‖s‖ := by linarith
  rcases le_or_gt s.re (1/2) with h | h
  · have hstrip := norm_LFunction_le_left_strip hχp hχ hs h
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := hstrip
      _ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^3 := by
          have hle : (2 + ‖s‖)^2 ≤ (2 + ‖s‖)^3 := pow_le_pow_right₀ hb (by norm_num)
          have hN3 : (0:ℝ) ≤ (N:ℝ)^3 := by positivity
          nlinarith
      _ = 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by rw [mul_pow]; ring
  · have h4 : (1/4 : ℝ) ≤ s.re := by linarith
    have hq := norm_LFunction_le_of_one_quarter_le_re χ hχ h4
    have hx1 : (1:ℝ) ≤ ((N:ℝ) * (2 + ‖s‖))^2 := one_le_pow₀ hbN
    have hx0 : (0:ℝ) ≤ (N:ℝ) * (2 + ‖s‖) := by linarith
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N:ℝ) * (2 + ‖s‖) := hq
      _ = 5 * ((N:ℝ) * (2 + ‖s‖)) := by ring
      _ ≤ 18 * (((N:ℝ) * (2 + ‖s‖)) * ((N:ℝ) * (2 + ‖s‖))^2) := by nlinarith
      _ = 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by ring
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
set_option maxHeartbeats 2000000 in
private lemma le_of_sq_le_sq' {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) :
    A ≤ B := by nlinarith
set_option maxHeartbeats 2000000 in
private lemma exp_one_le_three_m2 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
set_option maxHeartbeats 2000000 in
private lemma exp_four_le_m2 : Real.exp 4 ≤ 81 := by
  have h1 : Real.exp 1 ≤ 3 := exp_one_le_three_m2
  have h0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
  have h02 : (0:ℝ) ≤ Real.exp 1 * Real.exp 1 := by positivity
  have h4 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  calc Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := h4
    _ ≤ 9 * 9 := mul_le_mul h2 h2 h02 (by norm_num)
    _ = 81 := by norm_num
set_option maxHeartbeats 2000000 in
private lemma one_add_abs_mul_exp_neg_sq_le_m2 (v : ℝ) : (1 + |v|) * Real.exp (-v ^ 2) ≤ 3 := by
  have h1 : 1 + |v| ≤ Real.exp |v| := by
    have := Real.add_one_le_exp |v|; linarith
  have h2 : (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp |v| * Real.exp (-v ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp |v| * Real.exp (-v ^ 2) = Real.exp (|v| + -v ^ 2) := by
    rw [← Real.exp_add]
  have h4 : |v| + -v ^ 2 ≤ 1 := by
    nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
  calc (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp (|v| + -v ^ 2) := by rw [← h3]; exact h2
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h4
    _ ≤ 3 := exp_one_le_three_m2
set_option maxHeartbeats 2000000 in
private lemma norm_exp_sq_sub_m2 (z w : ℂ) :
    ‖Complex.exp ((z - w) ^ 2)‖ = Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring
set_option maxHeartbeats 2000000 in
private lemma norm_exp_mul_ofReal_m2 (u : ℂ) (c : ℝ) :
    ‖Complex.exp (u * (c : ℂ))‖ = Real.exp (u.re * c) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
set_option maxHeartbeats 2000000 in
private lemma two_add_abs_le_m2 (y y₀ : ℝ) : 2 + |y| ≤ (2 + |y₀|) * (1 + |y - y₀|) := by
  have hy : y = y₀ + (y - y₀) := by ring
  have h1 : |y| ≤ |y₀| + |y - y₀| := by
    calc |y| = |y₀ + (y - y₀)| := by rw [← hy]
      _ ≤ |y₀| + |y - y₀| := abs_add_le _ _
  nlinarith [abs_nonneg y₀, abs_nonneg (y - y₀),
    mul_nonneg (abs_nonneg y₀) (abs_nonneg (y - y₀))]
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
private lemma conj_stdAddChar (x : ZMod N) :
    (starRingEnd ℂ) (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h : ‖ZMod.stdAddChar (N := N) x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.norm_coe _
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj h]
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma char_mul_conj_of_isUnit {χ : DirichletCharacter ℂ N} {x : ZMod N}
    (hx : IsUnit x) : χ x * (starRingEnd ℂ) (χ x) = 1 := by
  have h : ‖χ x‖ = 1 := by
    have := χ.unit_norm_eq_one hx.unit
    rwa [IsUnit.unit_spec] at this
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
  norm_num
set_option maxHeartbeats 2000000 in
private lemma sum_char_mul_conj_eq (χ : DirichletCharacter ℂ N) :
    ∑ x : ZMod N, χ⁻¹ x * (starRingEnd ℂ) (χ⁻¹ x)
      = ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · rw [char_mul_conj_of_isUnit hx, char_mul_conj_of_isUnit hx]
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx]
set_option maxHeartbeats 2000000 in
private lemma sum_char_mul_conj_ne_zero (χ : DirichletCharacter ℂ N) :
    ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) ≠ 0 := by
  have hre : ∀ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) = ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hcast : ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)
      = ((∑ x : ZMod N, ‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => hre x
  rw [hcast]
  have h1 : ‖χ (1 : ZMod N)‖ ^ 2 = 1 := by
    rw [map_one]
    norm_num
  have h2 : ‖χ (1 : ZMod N)‖ ^ 2 ≤ ∑ x : ZMod N, ‖χ x‖ ^ 2 :=
    Finset.single_le_sum (fun x _ => sq_nonneg ‖χ x‖) (Finset.mem_univ 1)
  rw [h1] at h2
  exact Complex.ofReal_ne_zero.mpr (by linarith)
set_option maxHeartbeats 2000000 in
lemma gaussSum_mul_conj {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar) = (N : ℂ) := by
  have hexpand : ∀ a : ZMod N,
      gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = ∑ x : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) := by
    intro a
    simp only [gaussSum]
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [AddChar.mulShift_apply]
    rw [map_mul (starRingEnd ℂ) (χ y) (ZMod.stdAddChar (a * y)), conj_stdAddChar]
    have he : ZMod.stdAddChar (a * x) * ZMod.stdAddChar (-(a * y))
        = ZMod.stdAddChar (a * (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc χ x * ZMod.stdAddChar (a * x) *
          ((starRingEnd ℂ) (χ y) * ZMod.stdAddChar (-(a * y)))
        = χ x * (starRingEnd ℂ) (χ y) *
            (ZMod.stdAddChar (a * x) * ZMod.stdAddChar (-(a * y))) := by ring
      _ = χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) := by rw [he]
  have hway2 : ∑ a : ZMod N,
      gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = (N : ℂ) * ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
    have horth : ∀ w : ZMod N,
        ∑ a : ZMod N, ZMod.stdAddChar (a * w) = if w = 0 then (N : ℂ) else 0 := by
      intro w
      have h := AddChar.sum_mulShift w (ZMod.isPrimitive_stdAddChar N)
      rw [ZMod.card] at h
      push_cast at h
      exact h
    have hswap : ∀ x : ZMod N,
        ∑ a : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y))
          = ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
              ∑ a : ZMod N, ZMod.stdAddChar (a * (x - y)) := by
      intro x
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
    have hcollapse : ∀ x : ZMod N,
        ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            (if x - y = 0 then (N : ℂ) else 0)
          = χ x * (starRingEnd ℂ) (χ x) * (N : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · rw [if_pos (sub_self x)]
      · intro y _ hyx
        rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ x) h
    calc ∑ a : ZMod N,
        gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = ∑ a : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) :=
          Finset.sum_congr rfl fun a _ => hexpand a
      _ = ∑ x : ZMod N, ∑ a : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * ZMod.stdAddChar (a * (x - y)) :=
          Finset.sum_comm
      _ = ∑ x : ZMod N, ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            ∑ a : ZMod N, ZMod.stdAddChar (a * (x - y)) :=
          Finset.sum_congr rfl fun x _ => hswap x
      _ = ∑ x : ZMod N, ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            (if x - y = 0 then (N : ℂ) else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
            rw [horth (x - y)]
      _ = ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) * (N : ℂ) :=
          Finset.sum_congr rfl fun x _ => hcollapse x
      _ = (N : ℂ) * ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
          rw [← Finset.sum_mul]
          ring
  have hway1 : ∑ a : ZMod N,
      gaussSum χ (ZMod.stdAddChar.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (ZMod.stdAddChar.mulShift a))
        = (∑ a : ZMod N, χ⁻¹ a * (starRingEnd ℂ) (χ⁻¹ a)) *
            (gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχp a, map_mul]
    ring
  have hkey : (∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)) *
      (gaussSum χ ZMod.stdAddChar * (starRingEnd ℂ) (gaussSum χ ZMod.stdAddChar))
      = (∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)) * (N : ℂ) := by
    rw [← sum_char_mul_conj_eq χ, ← hway1, hway2, sum_char_mul_conj_eq χ]
    ring
  exact mul_left_cancel₀ (sum_char_mul_conj_ne_zero χ) hkey
set_option maxHeartbeats 2000000 in
lemma norm_gaussSum_sq {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (N : ℝ) := by
  have h := gaussSum_mul_conj hχp
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h
set_option maxHeartbeats 2000000 in
lemma norm_rootNumber_eq_one {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  classical
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ = (N : ℝ) ^ ((1:ℝ)/2) := by
    have hsq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = ((N:ℝ) ^ ((1:ℝ)/2)) ^ 2 := by
      rw [norm_gaussSum_sq hχp]
      rw [← Real.rpow_natCast ((N:ℝ) ^ ((1:ℝ)/2)) 2, ← Real.rpow_mul hNpos.le]
      norm_num
    have h1 : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2) := Real.rpow_nonneg hNpos.le _
    exact le_antisymm (le_of_sq_le_sq' (norm_nonneg _) h1 hsq.le)
      (le_of_sq_le_sq' h1 (norm_nonneg _) hsq.ge)
  rw [DirichletCharacter.rootNumber, norm_div, norm_div]
  have hI : ∀ b : ℕ, ‖(I : ℂ) ^ b‖ = 1 := fun b => by
    rw [norm_pow, Complex.norm_I, one_pow]
  have hNhalf : ‖((N : ℂ)) ^ ((1:ℂ)/2)‖ = (N:ℝ) ^ ((1:ℝ)/2) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    norm_num
  have hpos : (0:ℝ) < (N:ℝ) ^ ((1:ℝ)/2) := Real.rpow_pos_of_pos hNpos _
  rw [hI, div_one, hNhalf, hg, div_self hpos.ne']
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
lemma norm_LFunction_le_of_one_lt_re (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + 1 / (z.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) z n‖ ≤ (n : ℝ) ^ (-z.re) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [LSeries.term_zero, norm_zero, Nat.cast_zero,
        Real.zero_rpow (ne_of_lt (by linarith : -z.re < 0))]
    · rw [LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp hn), norm_div]
      have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnorm : ‖((n : ℕ) : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      rw [hnorm, Real.rpow_neg hn0.le, div_eq_mul_inv]
      have h1 := χ.norm_le_one ((n : ℕ) : ZMod N)
      have h2 : (0:ℝ) ≤ ((n : ℝ) ^ z.re)⁻¹ := by positivity
      calc ‖χ ((n : ℕ) : ZMod N)‖ * ((n : ℝ) ^ z.re)⁻¹
          ≤ 1 * ((n : ℝ) ^ z.re)⁻¹ := mul_le_mul_of_nonneg_right h1 h2
        _ = ((n : ℝ) ^ z.re)⁻¹ := one_mul _
  have hmaj : Summable (fun n : ℕ => (n : ℝ) ^ (-z.re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hsumnorm : Summable fun n : ℕ => ‖LSeries.term (χ ·) z n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  have htsum : ∑' n : ℕ, (n : ℝ) ^ (-z.re) ≤ 1 + 1 / (z.re - 1) := by
    apply Real.tsum_le_of_sum_range_le (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    intro K
    have h := sum_range_rpow_le (σ := z.re - 1) (by linarith) K
    calc ∑ k ∈ range K, (k : ℝ) ^ (-z.re)
        = ∑ k ∈ range K, (k : ℝ) ^ (-(z.re - 1) - 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          ring
      _ ≤ 1 + 1 / (z.re - 1) := h
  calc ‖LSeries (χ ·) z‖ ≤ ∑' n, ‖LSeries.term (χ ·) z n‖ := norm_tsum_le_tsum_norm hsumnorm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-z.re) := hsumnorm.tsum_le_tsum hbound hmaj
    _ ≤ 1 + 1 / (z.re - 1) := htsum
end RightEdge
section GammaLineOne
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_sq_of_re_one {v : ℝ} (hv : v ≠ 0) :
    ‖Complex.Gamma (1 + (v : ℂ) * I)‖ ^ 2 = π * v / Real.sinh (π * v) := by
  have hvC : (v : ℂ) * I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hv) Complex.I_ne_zero
  have hconj : (starRingEnd ℂ) (1 + (v : ℂ) * I) = 1 - (v : ℂ) * I := by
    rw [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hmul : Complex.Gamma (1 + (v : ℂ) * I) *
      (starRingEnd ℂ) (Complex.Gamma (1 + (v : ℂ) * I))
      = ((‖Complex.Gamma (1 + (v : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hGconj : (starRingEnd ℂ) (Complex.Gamma (1 + (v : ℂ) * I))
      = Complex.Gamma (1 - (v : ℂ) * I) := by
    rw [← Complex.Gamma_conj, hconj]
  have hΓ1 : Complex.Gamma (1 + (v : ℂ) * I)
      = ((v : ℂ) * I) * Complex.Gamma ((v : ℂ) * I) := by
    rw [show (1 : ℂ) + (v : ℂ) * I = ((v : ℂ) * I) + 1 from by ring,
      Complex.Gamma_add_one _ hvC]
  have hrefl : Complex.Gamma ((v : ℂ) * I) * Complex.Gamma (1 - (v : ℂ) * I)
      = ↑π / Complex.sin (↑π * ((v : ℂ) * I)) := Complex.Gamma_mul_Gamma_one_sub _
  have hsin : Complex.sin (↑π * ((v : ℂ) * I)) = ((Real.sinh (π * v) : ℝ) : ℂ) * I := by
    rw [show ↑π * ((v : ℂ) * I) = ((π * v : ℝ) : ℂ) * I from by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have hsinh0 : Real.sinh (π * v) ≠ 0 := by
    intro h
    have h2 : π * v = 0 := Real.sinh_eq_zero.mp h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Real.pi_ne_zero h3
    · exact hv h3
  have hchain : ((‖Complex.Gamma (1 + (v : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ((π * v / Real.sinh (π * v) : ℝ) : ℂ) := by
    rw [← hmul, hGconj, hΓ1, mul_assoc, hrefl, hsin]
    have hI : (I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hs : ((Real.sinh (π * v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsinh0
    push_cast
    field_simp
  exact_mod_cast hchain
set_option maxHeartbeats 2000000 in
private lemma norm_sin_pi_shift_le (a : ℝ) (z : ℂ) :
    ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ≤ Real.exp (π * |z.im| / 2) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  congr 1
  have h2 : ↑π * (z + ↑a) / 2 = ↑(π / 2) * (z + ↑a) := by push_cast; ring
  rw [h2, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
    Complex.ofReal_im, add_zero, zero_mul, add_zero]
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < π / 2)]
  ring
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_one_sub_mul_sin_line_zero (a : ℝ) {z : ℂ} (hz : z.re = 0) :
    ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
      ≤ 3 * (2 + |z.im|) ^ ((1:ℝ)/2) := by
  have hy0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hrpow1 : (1:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hrpow0 : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2) := by linarith
  rcases eq_or_ne z.im 0 with hy | hy
  ·
    have h1z : (1 : ℂ) - z = 1 := by
      apply Complex.ext
      · simp [hz]
      · simp [hy]
    rw [h1z, Complex.Gamma_one, one_mul]
    calc ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ≤ Real.exp (π * |z.im| / 2) :=
          norm_sin_pi_shift_le a z
      _ = 1 := by rw [hy]; simp
      _ ≤ 3 * (2 + |z.im|) ^ ((1:ℝ)/2) := by nlinarith
  ·
    have h1z : (1 : ℂ) - z = 1 + ((-z.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hz]
      · simp
    have hΓsq : ‖Complex.Gamma (1 - z)‖ ^ 2 = π * z.im / Real.sinh (π * z.im) := by
      rw [h1z, norm_Gamma_sq_of_re_one (neg_ne_zero.mpr hy)]
      rw [mul_neg, Real.sinh_neg, neg_div_neg_eq]
    have hu0 : 0 < |z.im| := abs_pos.mpr hy
    have huval : π * z.im / Real.sinh (π * z.im) = π * |z.im| / Real.sinh (π * |z.im|) := by
      rcases abs_cases z.im with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, mul_neg, Real.sinh_neg, neg_div_neg_eq]
    have hkey : π * |z.im| * Real.exp (π * |z.im|)
        ≤ (1 + 2 * (π * |z.im|)) * Real.sinh (π * |z.im|) := by
      set X : ℝ := π * |z.im| with hX
      have hX0 : 0 < X := by positivity
      set A : ℝ := Real.exp X with hA
      have hA0 : 0 < A := Real.exp_pos X
      have hE : 1 + 2 * X ≤ A * A := by
        have h1 : 1 + 2 * X ≤ Real.exp (2 * X) := by
          have := Real.add_one_le_exp (2 * X); linarith
        have h2 : Real.exp (2 * X) = A * A := by
          rw [hA, ← Real.exp_add]; congr 1; ring
        rw [h2] at h1
        exact h1
      have hgoal2 : 2 * X * (A * A) ≤ (1 + 2 * X) * (A * A - 1) := by nlinarith
      have hsinh' : Real.sinh X = (A * A - 1) / (2 * A) := by
        rw [Real.sinh_eq, Real.exp_neg, ← hA]
        field_simp
      rw [hsinh']
      rw [show X * A = (2 * X * (A * A)) / (2 * A) from by field_simp]
      calc (2 * X * (A * A)) / (2 * A) ≤ ((1 + 2 * X) * (A * A - 1)) / (2 * A) := by
            gcongr
      _ = (1 + 2 * X) * ((A * A - 1) / (2 * A)) := by ring
    have hsinh0 : 0 < Real.sinh (π * |z.im|) := by
      rw [Real.sinh_pos_iff]
      positivity
    have hsin := norm_sin_pi_shift_le a z
    have hsin2 : ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ Real.exp (π * |z.im|) := by
      have h2 : Real.exp (π * |z.im| / 2) ^ 2 = Real.exp (π * |z.im|) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      nlinarith [norm_nonneg (Complex.sin (↑π * (z + ↑a) / 2)),
        Real.exp_pos (π * |z.im| / 2)]
    have hsq : (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
        ≤ 1 + 2 * (π * |z.im|) := by
      rw [mul_pow, hΓsq, huval]
      have h1 : π * |z.im| / Real.sinh (π * |z.im|) *
          ‖Complex.sin (↑π * (z + ↑a) / 2)‖ ^ 2
          ≤ π * |z.im| / Real.sinh (π * |z.im|) * Real.exp (π * |z.im|) :=
        mul_le_mul_of_nonneg_left hsin2 (by positivity)
      have h2 : π * |z.im| / Real.sinh (π * |z.im|) * Real.exp (π * |z.im|)
          ≤ 1 + 2 * (π * |z.im|) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hsinh0]
        linarith [hkey]
      linarith
    have hfin : (3 * (2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 = 9 * (2 + |z.im|) := by
      rw [mul_pow]
      have h1 : ((2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 = 2 + |z.im| := by
        rw [← Real.rpow_natCast ((2 + |z.im|) ^ ((1:ℝ)/2)) 2,
          ← Real.rpow_mul (by linarith : (0:ℝ) ≤ 2 + |z.im|)]
        norm_num
      rw [h1]
      norm_num
    have hle : 1 + 2 * (π * |z.im|) ≤ 9 * (2 + |z.im|) := by
      nlinarith [Real.pi_le_four, hu0]
    rw [norm_mul]
    apply le_of_sq_le_sq' (by positivity) (by positivity)
    calc (‖Complex.Gamma (1 - z)‖ * ‖Complex.sin (↑π * (z + ↑a) / 2)‖) ^ 2
        ≤ 1 + 2 * (π * |z.im|) := hsq
      _ ≤ 9 * (2 + |z.im|) := hle
      _ = (3 * (2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 := hfin.symm
end GammaLineOne
section Growth
set_option maxHeartbeats 2000000 in
private lemma isBigO_double_exp_m2 {P : ℝ} (hP : 1 ≤ P) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ S, ‖f z‖ ≤ P * (4 + |z.im|) ^ 3) :
    f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 S]
      (fun z : ℂ => Real.exp ((Real.log P + 12) * Real.exp |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [Filter.eventually_inf_principal]
  apply Filter.Eventually.of_forall
  intro z hz
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (hf z hz).trans ?_
  have hu0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
  have h4u : (0:ℝ) < 4 + |z.im| := by linarith
  have hlog : Real.log (4 + |z.im|) ≤ 3 + |z.im| := by
    have := Real.log_le_sub_one_of_pos h4u
    linarith
  have hexpu : 1 ≤ Real.exp |z.im| := Real.one_le_exp hu0
  have huexp : |z.im| ≤ Real.exp |z.im| := by
    have := Real.add_one_le_exp |z.im|
    linarith
  have heq : P * (4 + |z.im|) ^ 3
      = Real.exp (Real.log P + 3 * Real.log (4 + |z.im|)) := by
    rw [Real.exp_add, Real.exp_log hP0]
    congr 1
    rw [show (3:ℝ) * Real.log (4 + |z.im|) = ((3:ℕ) : ℝ) * Real.log (4 + |z.im|) from
      by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [heq]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hlogP (sub_nonneg.mpr hexpu)]
end Growth
section GammaInterp
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_one_sub_mul_sin_interp (a : ℝ) {w : ℂ}
    (h1 : -(1/2 : ℝ) ≤ w.re) (h2 : w.re ≤ 0) :
    ‖Complex.Gamma (1 - w) * Complex.sin (↑π * (w + ↑a) / 2)‖
      ≤ 34 * (2 + |w.im|) ^ ((1:ℝ)/2 - w.re) := by
  set q : ℝ := 2 + |w.im| with hqdef
  have hq2 : (2:ℝ) ≤ q := by
    rw [hqdef]
    linarith [abs_nonneg w.im]
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hlogq : (0:ℝ) ≤ Real.log q := Real.log_nonneg hq1
  have hqq : q * q ^ (-(1/2 : ℝ)) = q ^ ((1:ℝ)/2) := by
    nth_rewrite 1 [← Real.rpow_one q]
    rw [← Real.rpow_add hq0]
    norm_num
  set G : ℂ → ℂ := fun z => Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2) *
    (Complex.exp ((z - w) ^ 2) * Complex.exp (z * (Real.log q : ℂ))) with hG
  have hnormG : ∀ z : ℂ, ‖G z‖
      = ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
        (Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) *
          Real.exp (z.re * Real.log q)) := by
    intro z
    rw [hG]
    simp only []
    rw [norm_mul,
      norm_mul (Complex.exp ((z - w) ^ 2)) (Complex.exp (z * (Real.log q : ℂ))),
      norm_exp_sq_sub_m2, norm_exp_mul_ofReal_m2]
  have hgaussE : ∀ x y : ℝ, (x - w.re) ^ 2 ≤ 1 →
      Real.exp ((x - w.re) ^ 2 - (y - w.im) ^ 2)
        ≤ 3 * Real.exp (-(y - w.im) ^ 2) := by
    intro x y hre
    rw [show (x - w.re) ^ 2 - (y - w.im) ^ 2
        = (x - w.re) ^ 2 + -(y - w.im) ^ 2 from by ring, Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    calc Real.exp ((x - w.re) ^ 2) ≤ Real.exp 1 := Real.exp_le_exp.mpr hre
      _ ≤ 3 := exp_one_le_three_m2
  have main : ‖G w‖ ≤ 34 * q ^ ((1:ℝ)/2) := by
    apply PhragmenLindelof.vertical_strip (a := -(1/2 : ℝ)) (b := (0:ℝ))
      (C := 34 * q ^ ((1:ℝ)/2))
    · have hdiff : DifferentiableOn ℂ G {z : ℂ | z.re < 1} := by
        intro z hz
        have hz1 : z.re < 1 := hz
        have hΓ : DifferentiableAt ℂ (fun x : ℂ => Complex.Gamma (1 - x)) z := by
          have hne : ∀ m : ℕ, 1 - z ≠ -m := by
            intro m h
            have := congrArg Complex.re h
            simp at this
            have hm : (0:ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
            linarith
          exact (Complex.differentiableAt_Gamma _ hne).comp z (by fun_prop)
        have hsin : DifferentiableAt ℂ (fun x : ℂ => Complex.sin (↑π * (x + ↑a) / 2)) z := by
          apply Complex.differentiable_sin.differentiableAt.comp
          fun_prop
        have hexp1 : DifferentiableAt ℂ (fun x : ℂ => Complex.exp ((x - w) ^ 2)) z := by
          apply Complex.differentiable_exp.differentiableAt.comp
          fun_prop
        have hexp2 : DifferentiableAt ℂ
            (fun x : ℂ => Complex.exp (x * (Real.log q : ℂ))) z := by
          apply Complex.differentiable_exp.differentiableAt.comp
          fun_prop
        exact ((hΓ.mul hsin).mul (hexp1.mul hexp2)).differentiableWithinAt
      apply DifferentiableOn.diffContOnCl
      refine hdiff.mono ?_
      have hsub : closure (Complex.re ⁻¹' (Set.Ioo (-(1/2:ℝ)) 0))
          ⊆ Complex.re ⁻¹' (Set.Icc (-(1/2:ℝ)) 0) :=
        closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
          (isClosed_Icc.preimage Complex.continuous_re)
      refine hsub.trans ?_
      intro z hz
      have := hz.2
      show z.re < 1
      linarith
    · refine ⟨1, ?_, Real.log 9 + 12, ?_⟩
      · rw [show (0:ℝ) - -(1/2) = 1/2 from by norm_num, lt_div_iff₀ (by norm_num : (0:ℝ) < 1/2)]
        nlinarith [Real.pi_gt_three]
      · have hb : ∀ z ∈ Complex.re ⁻¹' (Set.Ioo (-(1/2:ℝ)) 0),
            ‖G z‖ ≤ 9 * (4 + |z.im|) ^ 3 := by
          intro z hz
          have hz1 : -(1/2:ℝ) < z.re := hz.1
          have hz2 : z.re < 0 := hz.2
          rw [hnormG z]
          have hF : ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
              ≤ 3 * (2 + ‖z‖) := norm_Gamma_one_sub_mul_sin_le a hz1.le (by linarith)
          have hE1 : Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) ≤ 3 := by
            calc Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) ≤ Real.exp 1 := by
                  apply Real.exp_le_exp.mpr
                  nlinarith [sq_nonneg (z.im - w.im)]
              _ ≤ 3 := exp_one_le_three_m2
          have hE2 : Real.exp (z.re * Real.log q) ≤ 1 := by
            rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
            apply Real.exp_le_exp.mpr
            exact mul_nonpos_iff.mpr (Or.inr ⟨hz2.le, hlogq⟩)
          have hzn : 2 + ‖z‖ ≤ 4 + |z.im| := by
            have h := Complex.norm_le_abs_re_add_abs_im z
            have h2 : |z.re| ≤ 2 := by
              rw [abs_le]
              constructor <;> linarith
            linarith
          have hcube : (4:ℝ) + |z.im| ≤ (4 + |z.im|) ^ 3 := by
            have h1 : (1:ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
            calc (4:ℝ) + |z.im| = (4 + |z.im|) ^ 1 := (pow_one _).symm
              _ ≤ (4 + |z.im|) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
          calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
              (Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) *
                Real.exp (z.re * Real.log q))
              ≤ (3 * (2 + ‖z‖)) * (3 * 1) := by
                apply mul_le_mul hF _ (by positivity) (by positivity)
                exact mul_le_mul hE1 hE2 (Real.exp_pos _).le (by norm_num)
            _ = 9 * (2 + ‖z‖) := by ring
            _ ≤ 9 * (4 + |z.im|) := by linarith
            _ ≤ 9 * (4 + |z.im|) ^ 3 := by linarith
        simpa only [one_mul] using isBigO_double_exp_m2 (by norm_num : (1:ℝ) ≤ 9) hb
    · intro z hz
      rw [hnormG z, hz]
      have hpow : Real.exp (-(1/2) * Real.log q) = q ^ (-(1/2 : ℝ)) := by
        rw [Real.rpow_def_of_pos hq0, mul_comm]
      rw [hpow]
      have hF : ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
          ≤ (15/4) * (q * (1 + |z.im - w.im|)) := by
        have hFs := norm_Gamma_one_sub_mul_sin_le a hz.symm.le
          (by rw [hz]; norm_num : z.re ≤ 1/2)
        have hzn : ‖z‖ ≤ 1/2 + |z.im| := by
          have h := Complex.norm_le_abs_re_add_abs_im z
          rw [hz] at h
          have h2 : |(-(1/2) : ℝ)| = 1/2 := by norm_num
          rw [h2] at h
          exact h
        calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖
            ≤ 3 * (2 + ‖z‖) := hFs
          _ ≤ 3 * (2 + (1/2 + |z.im|)) := by linarith
          _ ≤ (15/4) * (2 + |z.im|) := by nlinarith [abs_nonneg z.im]
          _ ≤ (15/4) * (q * (1 + |z.im - w.im|)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [hqdef]
              exact two_add_abs_le_m2 z.im w.im
      have hE1 : Real.exp ((-(1/2) - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ 3 * Real.exp (-(z.im - w.im) ^ 2) :=
        hgaussE (-(1/2)) z.im (by nlinarith)
      calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
          (Real.exp ((-(1/2) - w.re) ^ 2 - (z.im - w.im) ^ 2) * q ^ (-(1/2 : ℝ)))
          ≤ ((15/4) * (q * (1 + |z.im - w.im|))) *
              ((3 * Real.exp (-(z.im - w.im) ^ 2)) * q ^ (-(1/2 : ℝ))) := by
            apply mul_le_mul hF _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hE1 (Real.rpow_nonneg hq0.le _)
        _ = (45/4) * ((1 + |z.im - w.im|) * Real.exp (-(z.im - w.im) ^ 2)) *
              (q * q ^ (-(1/2 : ℝ))) := by ring
        _ ≤ (45/4) * 3 * (q * q ^ (-(1/2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (one_add_abs_mul_exp_neg_sq_le_m2 _) (by norm_num)
        _ = (135/4) * q ^ ((1:ℝ)/2) := by rw [hqq]; ring
        _ ≤ 34 * q ^ ((1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq0.le _)
    · intro z hz
      rw [hnormG z, hz, zero_mul, Real.exp_zero, mul_one]
      have hF := norm_Gamma_one_sub_mul_sin_line_zero a hz
      have hchain : (2 + |z.im|) ^ ((1:ℝ)/2)
          ≤ q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) := by
        calc (2 + |z.im|) ^ ((1:ℝ)/2)
            ≤ (q * (1 + |z.im - w.im|)) ^ ((1:ℝ)/2) := by
              apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
              rw [hqdef]
              exact two_add_abs_le_m2 z.im w.im
          _ = q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) ^ ((1:ℝ)/2) :=
              Real.mul_rpow hq0.le (by positivity)
          _ ≤ q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) := by
              have h1v : (1:ℝ) ≤ 1 + |z.im - w.im| := by linarith [abs_nonneg (z.im - w.im)]
              have h2v : (1 + |z.im - w.im|) ^ ((1:ℝ)/2) ≤ (1 + |z.im - w.im|) ^ (1:ℝ) :=
                Real.rpow_le_rpow_of_exponent_le h1v (by norm_num)
              rw [Real.rpow_one] at h2v
              exact mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hq0.le _)
      have hE1 : Real.exp ((0 - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ 3 * Real.exp (-(z.im - w.im) ^ 2) :=
        hgaussE 0 z.im (by nlinarith)
      calc ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + ↑a) / 2)‖ *
          Real.exp ((0 - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ (3 * (q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|))) *
              (3 * Real.exp (-(z.im - w.im) ^ 2)) := by
            apply mul_le_mul _ hE1 (Real.exp_pos _).le (by positivity)
            exact hF.trans (mul_le_mul_of_nonneg_left hchain (by norm_num))
        _ = 9 * q ^ ((1:ℝ)/2) *
              ((1 + |z.im - w.im|) * Real.exp (-(z.im - w.im) ^ 2)) := by ring
        _ ≤ 9 * q ^ ((1:ℝ)/2) * 3 := by
            apply mul_le_mul_of_nonneg_left (one_add_abs_mul_exp_neg_sq_le_m2 _) (by positivity)
        _ = 27 * q ^ ((1:ℝ)/2) := by ring
        _ ≤ 34 * q ^ ((1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hq0.le _)
    · exact h1
    · exact h2
  have hqw : Real.exp (w.re * Real.log q) = q ^ w.re := by
    rw [Real.rpow_def_of_pos hq0, mul_comm]
  have hGw : ‖G w‖ = ‖Complex.Gamma (1 - w) * Complex.sin (↑π * (w + ↑a) / 2)‖ *
      q ^ w.re := by
    rw [hnormG w, show (w.re - w.re) ^ 2 - (w.im - w.im) ^ 2 = 0 from by ring,
      Real.exp_zero, one_mul, hqw]
  rw [hGw] at main
  have hqw0 : (0:ℝ) < q ^ w.re := Real.rpow_pos_of_pos hq0 _
  have hle : ‖Complex.Gamma (1 - w) * Complex.sin (↑π * (w + ↑a) / 2)‖ * q ^ w.re
      ≤ (34 * (2 + |w.im|) ^ ((1:ℝ)/2 - w.re)) * q ^ w.re := by
    rw [mul_assoc, ← hqdef, ← Real.rpow_add hq0,
      show (1:ℝ)/2 - w.re + w.re = 1/2 from by ring]
    exact main
  exact le_of_mul_le_mul_right hle hqw0
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
private lemma norm_GammaC_mul_trig_interp {z : ℂ} (h1 : -(1/2 : ℝ) ≤ z.re) (h2 : z.re ≤ 0)
    {T : ℂ} (hT : T = Complex.sin (↑π * z / 2) ∨ T = Complex.cos (↑π * z / 2)) :
    ‖Complex.Gammaℂ (1 - z) * T‖ ≤ 12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
  have hπ : (0:ℝ) < π := Real.pi_pos
  have hrp : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) :=
    Real.rpow_nonneg (by positivity) _
  have hstrip : ‖Complex.Gamma (1 - z) * T‖ ≤ 34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
    rcases hT with rfl | rfl
    · have h := norm_Gamma_one_sub_mul_sin_interp 0 h1 h2
      rw [show ((0:ℝ) : ℂ) = 0 from by norm_num, add_zero] at h
      exact h
    · have h := norm_Gamma_one_sub_mul_sin_interp 1 h1 h2
      rw [show ↑π * (z + ((1:ℝ) : ℂ)) / 2 = ↑π/2 - -(↑π * z / 2) from by push_cast; ring,
        Complex.sin_pi_div_two_sub, Complex.cos_neg] at h
      exact h
  have hpow : ‖((2:ℂ) * ↑π) ^ (-(1 - z))‖ ≤ (2*π)⁻¹ := by
    rw [show ((2:ℂ) * ↑π) = (((2 * π : ℝ)) : ℂ) from by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have h2π : (1:ℝ) ≤ 2*π := by nlinarith [Real.two_le_pi]
    have hre : (-(1-z)).re ≤ -1 := by
      simp only [Complex.neg_re, Complex.sub_re, Complex.one_re]
      linarith
    calc (2*π) ^ (-(1-z)).re ≤ (2*π) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h2π hre
      _ = (2*π)⁻¹ := Real.rpow_neg_one _
  have hexpand : Complex.Gammaℂ (1 - z) * T
      = 2 * (((2:ℂ) * ↑π) ^ (-(1 - z))) * (Complex.Gamma (1 - z) * T) := by
    rw [Complex.Gammaℂ_def]
    ring
  rw [hexpand, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 from by norm_num]
  calc 2 * ‖((2:ℂ) * ↑π) ^ (-(1 - z))‖ * ‖Complex.Gamma (1 - z) * T‖
      ≤ 2 * (2*π)⁻¹ * (34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) := by
        apply mul_le_mul _ hstrip (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (34/π) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        field_simp
    _ ≤ 12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        apply mul_le_mul_of_nonneg_right _ hrp
        rw [div_le_iff₀ hπ]
        nlinarith [Real.pi_gt_three]
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma inv_mul_neg_one_m2 (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ⁻¹ (-1) = 1 := by
  have h : (χ * χ⁻¹) (-1) = 1 := by
    rw [mul_inv_cancel]
    exact MulChar.one_apply isUnit_one.neg
  rwa [MulChar.mul_apply] at h
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma even_inv_m2 {χ : DirichletCharacter ℂ N} (h : χ.Even) : (χ⁻¹).Even := by
  have := inv_mul_neg_one_m2 χ
  rw [h] at this
  rwa [one_mul] at this
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma odd_inv_m2 {χ : DirichletCharacter ℂ N} (h : χ.Odd) : (χ⁻¹).Odd := by
  have hmul := inv_mul_neg_one_m2 χ
  rw [h] at hmul
  show χ⁻¹ (-1) = -1
  linear_combination -hmul
set_option maxHeartbeats 2000000 in
private lemma one_sub_ne_neg_nat_m2 {s : ℂ} (hs : s.re ≤ 1/2) :
    ∀ n : ℕ, (1:ℂ) - s ≠ -n := by
  intro n h
  have := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at this
  have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith
set_option maxHeartbeats 2000000 in
private lemma LFunction_left_even_m2 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hE : χ.Even) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre1s : 0 < (1 - s : ℂ).re := by
    rw [Complex.sub_re, Complex.one_re]; linarith
  have hEinv : (χ⁻¹).Even := even_inv_m2 hE
  have hΓne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ (1 - s) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hEinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ s)⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.sin (↑π * s / 2) * (Complex.Gammaℝ (1 - s))⁻¹ := by
    have h := Complex.inv_Gammaℝ_one_sub (s := 1 - s) (one_sub_ne_neg_nat_m2 hs)
    rw [sub_sub_cancel] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.cos_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hE.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
set_option maxHeartbeats 2000000 in
private lemma LFunction_left_odd_m2 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hO : χ.Odd) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre2s : 0 < ((1 - s : ℂ) + 1).re := by
    rw [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith
  have hOinv : (χ⁻¹).Odd := odd_inv_m2 hO
  have hΓne : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre2s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ ((1 - s) + 1) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hOinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ (s + 1))⁻¹
      = Complex.Gammaℂ (1 - s) * Complex.cos (↑π * s / 2) *
        (Complex.Gammaℝ ((1 - s) + 1))⁻¹ := by
    have h := Complex.inv_Gammaℝ_two_sub (s := 1 - s) (one_sub_ne_neg_nat_m2 hs)
    rw [show (2:ℂ) - (1 - s) = s + 1 from by ring] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, Complex.sin_pi_div_two_sub]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hO.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
set_option maxHeartbeats 2000000 in
lemma norm_LFunction_le_left_edge {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {z : ℂ} (h1 : -(1/2 : ℝ) ≤ z.re) (h2 : z.re < 0) :
    ‖DirichletCharacter.LFunction χ z‖
      ≤ 12 * (1 + 1/(-z.re)) * ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hb1 : ‖(N:ℂ) ^ ((1:ℂ)/2 - z)‖ = (N:ℝ) ^ ((1:ℝ)/2 - z.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    congr 1
    rw [show ((1:ℂ)/2) = (((1:ℝ)/2 : ℝ) : ℂ) from by norm_num,
      Complex.sub_re, Complex.ofReal_re]
  have hb2 : ‖DirichletCharacter.rootNumber χ‖ = 1 := norm_rootNumber_eq_one hχp
  have hb4 : ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ ≤ 1 + 1/(-z.re) := by
    have hinv1 : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hre : 1 < (1 - z : ℂ).re := by
      rw [Complex.sub_re, Complex.one_re]; linarith
    have h := norm_LFunction_le_of_one_lt_re χ⁻¹ hre
    have heq : (1 - z : ℂ).re - 1 = -z.re := by
      rw [Complex.sub_re, Complex.one_re]; ring
    rwa [heq] at h
  have hfrac0 : (0:ℝ) ≤ 1 + 1/(-z.re) := by
    have hpos : 0 < -z.re := by linarith
    positivity
  have hmulrp : ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re)
      = (N:ℝ) ^ ((1:ℝ)/2 - z.re) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) :=
    Real.mul_rpow hNpos.le (by positivity)
  have hNrp0 : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2 - z.re) := Real.rpow_nonneg hNpos.le _
  have hfinal : ∀ T : ℂ, (T = Complex.sin (↑π * z / 2) ∨ T = Complex.cos (↑π * z / 2)) →
      ‖(N:ℂ) ^ ((1:ℂ)/2 - z) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - z) * T) * DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
      ≤ 12 * (1 + 1/(-z.re)) * ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re) := by
    intro T hT
    have hb3 := norm_GammaC_mul_trig_interp h1 h2.le hT
    rw [norm_mul, norm_mul, norm_mul, hb1, hb2, mul_one, hmulrp]
    calc (N:ℝ) ^ ((1:ℝ)/2 - z.re) * ‖Complex.Gammaℂ (1 - z) * T‖ *
        ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
        ≤ (N:ℝ) ^ ((1:ℝ)/2 - z.re) * (12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) *
            (1 + 1/(-z.re)) := by
          apply mul_le_mul _ hb4 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hb3 hNrp0
      _ = 12 * (1 + 1/(-z.re)) *
            ((N:ℝ) ^ ((1:ℝ)/2 - z.re) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) := by ring
  rcases χ.even_or_odd with hE | hO
  · rw [LFunction_left_even_m2 hχp hχ hE (by linarith : z.re ≤ 1/2)]
    exact hfinal _ (Or.inl rfl)
  · rw [LFunction_left_odd_m2 hχp hχ hO (by linarith : z.re ≤ 1/2)]
    exact hfinal _ (Or.inr rfl)
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
theorem norm_LFunction_le_convexity' {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ}
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  set D : ℝ := (N:ℝ) * (|s.im| + 2) with hDdef
  set M : ℝ := (N:ℝ) * (|s.im| + 3) with hMdef
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; nlinarith
  have hD0 : (0:ℝ) < D := by linarith
  have hM3 : (3:ℝ) ≤ M := by rw [hMdef]; nlinarith
  have hM0 : (0:ℝ) < M := by linarith
  have hDM : D ≤ M := by rw [hDdef, hMdef]; nlinarith
  have hlogM1 : (1:ℝ) ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    linarith [exp_one_le_three_m2]
  set L : ℝ := 1 + Real.log M with hLdef
  have hL2 : (2:ℝ) ≤ L := by rw [hLdef]; linarith
  have hL0 : (0:ℝ) < L := by linarith
  have h1L0 : (0:ℝ) < 1 + L := by linarith
  have hiL : (1:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hiL0 : (0:ℝ) < 1/L := by positivity
  have hlogD : Real.log D ≤ L := by
    have h := Real.log_le_log hD0 hDM
    rw [hLdef]
    linarith
  have hD3 : D ^ ((1:ℝ)/L) ≤ 3 := by
    rw [Real.rpow_def_of_pos hD0]
    calc Real.exp (Real.log D * (1/L)) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hL0]
          exact hlogD
      _ ≤ 3 := exp_one_le_three_m2
  have hmaxE0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDmax0 : (0:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.rpow_nonneg hD0.le _
  have hDmax1 : (1:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.one_le_rpow hD1 hmaxE0
  set σR : ℝ := 1 + 1/L with hσRdef
  have hσR1 : 1 < σR := by rw [hσRdef]; linarith
  have hσR32 : σR ≤ 3/2 := by rw [hσRdef]; linarith
  set σL : ℝ := -(1/L) with hσLdef
  have hσLhalf : -(1/2 : ℝ) ≤ σL := by rw [hσLdef]; linarith
  have hσL0 : σL < 0 := by rw [hσLdef]; linarith
  set W : ℝ := σR - σL with hWdef
  have hW : W = 1 + 2/L := by
    rw [hWdef, hσRdef, hσLdef]
    ring
  have hiL2 : (2:ℝ)/L ≤ 1 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hW1 : 1 ≤ W := by
    have h2L0 : (0:ℝ) < 2/L := div_pos two_pos hL0
    rw [hW]
    linarith
  have hW2 : W ≤ 2 := by rw [hW]; linarith
  have hW0 : (0:ℝ) < W := by linarith
  have h1L3logM : 1 + L ≤ 3 * Real.log M := by rw [hLdef]; linarith
  rcases le_or_gt s.re σR with hcase | hcase
  ·
    set b : ℝ := 108 * D ^ ((1:ℝ)/2) with hbdef
    have hDhalf1 : (1:ℝ) ≤ D ^ ((1:ℝ)/2) := Real.one_le_rpow hD1 (by norm_num)
    have hDhalf0 : (0:ℝ) < D ^ ((1:ℝ)/2) := by linarith
    have hb1 : (1:ℝ) ≤ b := by rw [hbdef]; nlinarith
    have hb0 : (0:ℝ) < b := by linarith
    set c : ℝ := Real.log b / W with hcdef
    have hc0 : (0:ℝ) ≤ c := div_nonneg (Real.log_nonneg hb1) hW0.le
    set K : ℂ → ℂ := fun z =>
      DirichletCharacter.LFunction χ z * Complex.exp ((z - s) ^ 2) *
        Complex.exp ((z - (σR : ℂ)) * (c : ℂ)) with hKdef
    have hnormK : ∀ z : ℂ, ‖K z‖ = ‖DirichletCharacter.LFunction χ z‖ *
        Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
        Real.exp ((z.re - σR) * c) := by
      intro z
      rw [hKdef]
      simp only []
      rw [norm_mul, norm_mul, norm_exp_sq_sub_m2, norm_exp_mul_ofReal_m2,
        Complex.sub_re, Complex.ofReal_re]
    have hright : ∀ z : ℂ, z.re = σR → ‖K z‖ ≤ 81 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz, sub_self, zero_mul, Real.exp_zero, mul_one]
      have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + L := by
        have h := norm_LFunction_le_of_one_lt_re χ (z := z) (by rw [hz]; exact hσR1)
        rw [hz, show σR - 1 = 1/L from by rw [hσRdef]; ring, one_div_one_div] at h
        exact h
      have hgauss : Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m2
      calc ‖DirichletCharacter.LFunction χ z‖ *
          Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ (1 + L) * 81 := mul_le_mul hLz hgauss (Real.exp_pos _).le h1L0.le
        _ = 81 * (1 + L) := by ring
    have hcancel : 108 * D ^ ((1:ℝ)/2) * b⁻¹ = 1 := by
      rw [← hbdef]
      exact mul_inv_cancel₀ hb0.ne'
    have hleft : ∀ z : ℂ, z.re = σL → ‖K z‖ ≤ 81 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz]
      have hnorm2 : Real.exp ((σL - σR) * c) = b⁻¹ := by
        have h1 : (σL - σR) * c = -Real.log b := by
          rw [hcdef, show σL - σR = -W from by rw [hWdef]; ring]
          field_simp
        rw [h1, Real.exp_neg, Real.exp_log hb0]
      rw [hnorm2]
      have hL1b : ‖DirichletCharacter.LFunction χ z‖
          ≤ 12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
        have h := norm_LFunction_le_left_edge hχp hχ (z := z)
          (by rw [hz]; exact hσLhalf) (by rw [hz]; exact hσL0)
        rw [hz, show 1 + 1/(-σL) = 1 + L from by
          rw [hσLdef, neg_neg, one_div_one_div, hLdef]] at h
        have hE : (1:ℝ)/2 - σL = 1/2 + 1/L := by rw [hσLdef]; ring
        have hbase : ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)
            ≤ D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
          have hstep1 : (N:ℝ) * (2 + |z.im|) ≤ D * (1 + |z.im - s.im|) := by
            have h3 := mul_le_mul_of_nonneg_left (two_add_abs_le_m2 z.im s.im)
              (by linarith : (0:ℝ) ≤ (N:ℝ))
            calc (N:ℝ) * (2 + |z.im|)
                ≤ (N:ℝ) * ((2 + |s.im|) * (1 + |z.im - s.im|)) := h3
              _ = D * (1 + |z.im - s.im|) := by rw [hDdef]; ring
          have hexp0 : (0:ℝ) ≤ (1:ℝ)/2 - σL := by rw [hE]; positivity
          have hexple : (1:ℝ)/2 - σL ≤ 1 := by rw [hE]; linarith
          calc ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)
              ≤ (D * (1 + |z.im - s.im|)) ^ ((1:ℝ)/2 - σL) :=
                Real.rpow_le_rpow (by positivity) hstep1 hexp0
            _ = D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL) :=
                Real.mul_rpow hD0.le (by positivity)
            _ ≤ D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) := by
                have h1v : (1:ℝ) ≤ 1 + |z.im - s.im| := by
                  linarith [abs_nonneg (z.im - s.im)]
                have h2v : (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL)
                    ≤ (1 + |z.im - s.im|) ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1v hexple
                rw [Real.rpow_one] at h2v
                exact mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hD0.le _)
            _ = D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
                rw [hE, Real.rpow_add hD0]
        calc ‖DirichletCharacter.LFunction χ z‖
            ≤ 12 * (1 + L) * (((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)) := h
          _ ≤ 12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
              apply mul_le_mul_of_nonneg_left hbase
              nlinarith
      have hgauss : Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ 81 * Real.exp (-(z.im - s.im) ^ 2) := by
        rw [show (σL - s.re) ^ 2 - (z.im - s.im) ^ 2
            = (σL - s.re) ^ 2 + -(z.im - s.im) ^ 2 from by ring, Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        calc Real.exp ((σL - s.re) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith
          _ ≤ 81 := exp_four_le_m2
      have hA0 : (0:ℝ) ≤ 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) := by
        have := hDhalf0.le
        nlinarith
      calc ‖DirichletCharacter.LFunction χ z‖ *
          Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2) * b⁻¹
          ≤ (12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|))) *
              (81 * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul hL1b hgauss (Real.exp_pos _).le
            have h0a : (0:ℝ) ≤ D ^ ((1:ℝ)/L) := Real.rpow_nonneg hD0.le _
            have h0b : (0:ℝ) ≤ 1 + |z.im - s.im| := by
              linarith [abs_nonneg (z.im - s.im)]
            nlinarith [hDhalf0.le, mul_nonneg (mul_nonneg hDhalf0.le h0a) h0b]
        _ = 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * (D ^ ((1:ℝ)/L)) *
              ((1 + |z.im - s.im|) * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by ring
        _ ≤ 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * 3 * 3 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD3 hA0)
              (one_add_abs_mul_exp_neg_sq_le_m2 _) (by positivity)
            nlinarith
        _ = 81 * (1 + L) * (108 * D ^ ((1:ℝ)/2) * b⁻¹) := by ring
        _ = 81 * (1 + L) := by rw [hcancel, mul_one]
    have hN3 : (1:ℝ) ≤ (N:ℝ) ^ 3 := one_le_pow₀ hN1
    have hP1 : (1:ℝ) ≤ 1458 * (N:ℝ) ^ 3 := by nlinarith
    have hgrowth : ∀ z ∈ Complex.re ⁻¹' (Set.Ioo σL σR),
        ‖K z‖ ≤ (1458 * (N:ℝ) ^ 3) * (4 + |z.im|) ^ 3 := by
      intro z hz
      have hz1 : σL < z.re := hz.1
      have hz2 : z.re < σR := hz.2
      rw [hnormK z]
      have hLb : ‖DirichletCharacter.LFunction χ z‖ ≤ 18 * ((N:ℝ) * (2 + ‖z‖)) ^ 3 :=
        norm_LFunction_le_of_neg_half_le_re hχp hχ (by linarith)
      have hgauss : Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m2
      have hnorm1 : Real.exp ((z.re - σR) * c) ≤ 1 := by
        rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hc0⟩)
      have hzb : (N:ℝ) * (2 + ‖z‖) ≤ (N:ℝ) * (4 + |z.im|) := by
        have h := Complex.norm_le_abs_re_add_abs_im z
        have h2 : |z.re| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith
        have h3 : 2 + ‖z‖ ≤ 4 + |z.im| := by linarith
        exact mul_le_mul_of_nonneg_left h3 (by linarith)
      have hcube : ((N:ℝ) * (2 + ‖z‖)) ^ 3 ≤ ((N:ℝ) * (4 + |z.im|)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hzb 3
      calc ‖DirichletCharacter.LFunction χ z‖ *
          Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
          Real.exp ((z.re - σR) * c)
          ≤ (18 * ((N:ℝ) * (2 + ‖z‖)) ^ 3) * 81 * 1 := by
            apply mul_le_mul _ hnorm1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul hLb hgauss (Real.exp_pos _).le (by positivity)
        _ = 1458 * ((N:ℝ) * (2 + ‖z‖)) ^ 3 := by ring
        _ ≤ 1458 * ((N:ℝ) * (4 + |z.im|)) ^ 3 := by linarith
        _ = (1458 * (N:ℝ) ^ 3) * (4 + |z.im|) ^ 3 := by rw [mul_pow]; ring
    have main : ‖K s‖ ≤ 81 * (1 + L) := by
      apply PhragmenLindelof.vertical_strip (a := σL) (b := σR) (C := 81 * (1 + L))
      · have hKd : Differentiable ℂ K := by
          apply Differentiable.mul
          · apply Differentiable.mul
            · exact DirichletCharacter.differentiable_LFunction hχ
            · apply Complex.differentiable_exp.comp
              fun_prop
          · apply Complex.differentiable_exp.comp
            fun_prop
        exact hKd.diffContOnCl
      · refine ⟨1, ?_, Real.log (1458 * (N:ℝ) ^ 3) + 12, ?_⟩
        · rw [← hWdef, lt_div_iff₀ hW0]
          nlinarith [Real.pi_gt_three]
        · simpa only [one_mul] using isBigO_double_exp_m2 hP1 hgrowth
      · exact hleft
      · exact hright
      · linarith
      · exact hcase
    have hKs : ‖K s‖ = ‖DirichletCharacter.LFunction χ s‖ *
        Real.exp ((s.re - σR) * c) := by
      rw [hnormK s, show (s.re - s.re) ^ 2 - (s.im - s.im) ^ 2 = 0 from by ring,
        Real.exp_zero, mul_one]
    have hLs : ‖DirichletCharacter.LFunction χ s‖
        = ‖K s‖ * Real.exp ((σR - s.re) * c) := by
      rw [hKs, mul_assoc, ← Real.exp_add,
        show (s.re - σR) * c + (σR - s.re) * c = 0 from by ring,
        Real.exp_zero, mul_one]
    set θ : ℝ := (σR - s.re) / W with hθdef
    have hθ0 : (0:ℝ) ≤ θ := div_nonneg (by linarith) hW0.le
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one hW0]
      linarith
    have hbθ : Real.exp ((σR - s.re) * c) = b ^ θ := by
      rw [Real.rpow_def_of_pos hb0]
      congr 1
      rw [hcdef, hθdef]
      ring
    have hθhalf : θ/2 ≤ max ((1 - s.re)/2) 0 + 1/L := by
      have hexpand : θ/2 = (σR - s.re) / (W * 2) := by
        rw [hθdef, div_div]
      rcases le_total s.re 1 with hσle | hσge
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ (1 - s.re)/2), hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [mul_nonneg hiL0.le (by linarith : (0:ℝ) ≤ 1 - s.re),
          sq_nonneg (1/L)]
      · rw [max_eq_right (by linarith : (1 - s.re)/2 ≤ 0), zero_add, hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [sq_nonneg (1/L)]
    have hbθle : b ^ θ ≤ 324 * D ^ (max ((1 - s.re)/2) 0) := by
      have h108 : (108:ℝ) ^ θ ≤ 108 := by
        calc (108:ℝ) ^ θ ≤ (108:ℝ) ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
          _ = 108 := Real.rpow_one _
      have hsplit : b ^ θ = 108 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := by
        rw [hbdef, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD0.le _)]
      have hDθ : (D ^ ((1:ℝ)/2)) ^ θ = D ^ (θ/2) := by
        rw [← Real.rpow_mul hD0.le]
        congr 1
        ring
      calc b ^ θ = 108 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := hsplit
        _ ≤ 108 * D ^ (θ/2) := by
            rw [hDθ]
            exact mul_le_mul_of_nonneg_right h108 (Real.rpow_nonneg hD0.le _)
        _ ≤ 108 * D ^ (max ((1 - s.re)/2) 0 + 1/L) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hD1 hθhalf
        _ = 108 * (D ^ (max ((1 - s.re)/2) 0) * D ^ ((1:ℝ)/L)) := by
            rw [Real.rpow_add hD0]
        _ ≤ 108 * (D ^ (max ((1 - s.re)/2) 0) * 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hD3 hDmax0
        _ = 324 * D ^ (max ((1 - s.re)/2) 0) := by ring
    calc ‖DirichletCharacter.LFunction χ s‖
        = ‖K s‖ * Real.exp ((σR - s.re) * c) := hLs
      _ ≤ (81 * (1 + L)) * (324 * D ^ (max ((1 - s.re)/2) 0)) := by
          apply mul_le_mul main _ (Real.exp_pos _).le (by positivity)
          rw [hbθ]
          exact hbθle
      _ = 26244 * (1 + L) * D ^ (max ((1 - s.re)/2) 0) := by ring
      _ ≤ 26244 * (3 * Real.log M) * D ^ (max ((1 - s.re)/2) 0) := by
          apply mul_le_mul_of_nonneg_right _ hDmax0
          apply mul_le_mul_of_nonneg_left h1L3logM (by norm_num)
      _ = 78732 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
      _ ≤ 100000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by
          nlinarith [mul_nonneg hDmax0 (by linarith : (0:ℝ) ≤ Real.log M)]
  ·
    have hσgt1 : 1 < s.re := lt_trans hσR1 hcase
    have h := norm_LFunction_le_of_one_lt_re χ hσgt1
    have h2 : 1/(s.re - 1) ≤ L := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re - 1)]
      have h3 : 1/L ≤ s.re - 1 := by
        have : σR - 1 = 1/L := by rw [hσRdef]; ring
        linarith
      calc (1:ℝ) = L * (1/L) := by field_simp
        _ ≤ L * (s.re - 1) := mul_le_mul_of_nonneg_left h3 hL0.le
    have hDlog : Real.log M ≤ D ^ (max ((1 - s.re)/2) 0) * Real.log M := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hDmax1)
        (by linarith : (0:ℝ) ≤ Real.log M)]
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1/(s.re - 1) := h
      _ ≤ 1 + L := by linarith
      _ ≤ 3 * Real.log M := h1L3logM
      _ ≤ 100000 * (D ^ (max ((1 - s.re)/2) 0) * Real.log M) := by nlinarith
      _ = 100000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
def CGamma : ℝ := 5184
private lemma le_of_sq_le_sq₀ {A B : ℝ} (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) : A ≤ B := by
  nlinarith
lemma norm_sin_sq (w : ℂ) :
    ‖Complex.sin w‖ ^ 2 = Real.sin w.re ^ 2 + Real.sinh w.im ^ 2 := by
  have hre : (Complex.sin w).re = Real.sin w.re * Real.cosh w.im := by
    rw [Complex.sin_eq]
    simp [Complex.add_re, Complex.mul_re, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
  have him : (Complex.sin w).im = Real.cos w.re * Real.sinh w.im := by
    rw [Complex.sin_eq]
    simp [Complex.add_im, Complex.mul_im, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh]
  have hn : ‖Complex.sin w‖ ^ 2 = (Complex.sin w).re ^ 2 + (Complex.sin w).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hn, hre, him]
  linear_combination (Real.sin w.re ^ 2) * Real.cosh_sq_sub_sinh_sq w.im
    + (Real.sinh w.im ^ 2) * Real.sin_sq_add_cos_sq w.re
lemma abs_sin_re_le_norm_sin (w : ℂ) : |Real.sin w.re| ≤ ‖Complex.sin w‖ :=
  le_of_sq_le_sq₀ (norm_nonneg _) (by
    rw [sq_abs, norm_sin_sq]; nlinarith [sq_nonneg (Real.sinh w.im)])
lemma abs_sinh_im_le_norm_sin (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.sin w‖ :=
  le_of_sq_le_sq₀ (norm_nonneg _) (by
    rw [sq_abs, norm_sin_sq]; nlinarith [sq_nonneg (Real.sin w.re)])
private lemma cos_eq_sin_sub (w : ℂ) :
    Complex.cos w = Complex.sin ((↑π / 2 : ℂ) - w) := (Complex.sin_pi_div_two_sub w).symm
lemma abs_cos_re_le_norm_cos (w : ℂ) : |Real.cos w.re| ≤ ‖Complex.cos w‖ := by
  have h := abs_sin_re_le_norm_sin ((↑π / 2 : ℂ) - w)
  rw [← cos_eq_sin_sub w] at h
  have hre : ((↑π / 2 : ℂ) - w).re = π / 2 - w.re := by
    simp [Complex.sub_re]
  rw [hre, Real.sin_pi_div_two_sub] at h
  exact h
lemma abs_sinh_im_le_norm_cos (w : ℂ) : |Real.sinh w.im| ≤ ‖Complex.cos w‖ := by
  have h := abs_sinh_im_le_norm_sin ((↑π / 2 : ℂ) - w)
  rw [← cos_eq_sin_sub w] at h
  have him : ((↑π / 2 : ℂ) - w).im = -w.im := by
    simp [Complex.sub_im]
  rw [him, Real.sinh_neg, abs_neg] at h
  exact h
lemma norm_Gamma_one_sub_mul_cos_le {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖Complex.Gamma (1 - s) * Complex.cos (↑π * s / 2)‖ ≤ 3 * (2 + ‖s‖) := by
  have h := Carmichael.norm_Gamma_one_sub_mul_sin_le 1 h1 h2
  rw [show (↑π * (s + ((1:ℝ):ℂ)) / 2) = ↑π/2 - -(↑π * s / 2) from by push_cast; ring,
    Complex.sin_pi_div_two_sub, Complex.cos_neg] at h
  exact h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_mid (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3/2) :
    ‖Complex.Gamma z‖ ≤ 12 * (5/2 + |z.im|) * Real.exp (-(3/2) * |z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (0:ℝ) ≤ u := abs_nonneg _
  have hpi1 : (3:ℝ) ≤ π := by linarith [Real.pi_gt_three]
  have hpi2 : π ≤ 3.15 := by linarith [Real.pi_lt_d2]
  set s : ℂ := 1 - z with hsdef
  have hsre : s.re = 1 - z.re := by rw [hsdef]; simp [Complex.sub_re]
  have hsim : s.im = -z.im := by rw [hsdef]; simp [Complex.sub_im]
  have hs1 : -(1/2 : ℝ) ≤ s.re := by rw [hsre]; linarith
  have hs2 : s.re ≤ 1/2 := by rw [hsre]; linarith
  have hstrip := norm_Gamma_one_sub_mul_cos_le hs1 hs2
  rw [show (1:ℂ) - s = z from by rw [hsdef]; ring] at hstrip
  set w : ℂ := (↑π * s / 2) with hwdef
  have hwval : w = ((π/2 : ℝ) : ℂ) * s := by rw [hwdef]; push_cast; ring
  have hwre : w.re = (π/2) * s.re := by
    rw [hwval, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hwim : w.im = (π/2) * s.im := by
    rw [hwval, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hwre_abs : |w.re| ≤ 0.7875 := by
    rw [hwre, abs_mul, abs_of_pos (by linarith : (0:ℝ) < π/2)]
    have : |s.re| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg s.re]
  have hcosre : (0.68 : ℝ) ≤ Real.cos w.re := by
    have hb := Real.one_sub_sq_div_two_le_cos (x := w.re)
    nlinarith [abs_nonneg w.re, sq_abs w.re]
  have hA : (0.68 : ℝ) ≤ ‖Complex.cos w‖ := by
    have h := abs_cos_re_le_norm_cos w
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ Real.cos w.re)] at h
    linarith
  have hwim_abs : |w.im| = π * u / 2 := by
    rw [hwim, hsim, abs_mul, abs_neg, abs_of_pos (by linarith : (0:ℝ) < π/2), ← hu]
    ring
  have hB : Real.sinh (π * u / 2) ≤ ‖Complex.cos w‖ := by
    have h := abs_sinh_im_le_norm_cos w
    rwa [Real.abs_sinh, hwim_abs] at h
  have hB' : Real.sinh (3 * u / 2) ≤ ‖Complex.cos w‖ := by
    refine le_trans (Real.sinh_le_sinh.mpr ?_) hB
    nlinarith
  have hsinh_low : (Real.exp (3 * u / 2) - 1) / 2 ≤ Real.sinh (3 * u / 2) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-(3 * u / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; linarith
    linarith
  have hE : (0:ℝ) < Real.exp (3 * u / 2) := Real.exp_pos _
  have hcos_low : Real.exp (3 * u / 2) / 4 ≤ ‖Complex.cos w‖ := by
    linarith [hA, hB', hsinh_low]
  have hnorm_s : ‖s‖ ≤ 1/2 + u := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : |s.re| ≤ 1/2 := by rw [hsre, abs_le]; constructor <;> linarith
    have him : |s.im| = u := by rw [hsim, abs_neg, hu]
    linarith
  have hG0 : (0:ℝ) ≤ ‖Complex.Gamma z‖ := norm_nonneg _
  have hkey : ‖Complex.Gamma z‖ * ‖Complex.cos w‖ ≤ 3 * (5/2 + u) := by
    rw [← norm_mul]
    exact hstrip.trans (by linarith)
  have hfinal : ‖Complex.Gamma z‖ * Real.exp (3 * u / 2) ≤ 12 * (5/2 + u) := by
    nlinarith [hkey, hcos_low, hG0]
  calc ‖Complex.Gamma z‖
      = (‖Complex.Gamma z‖ * Real.exp (3 * u / 2)) * (Real.exp (3 * u / 2))⁻¹ := by
        field_simp
    _ ≤ (12 * (5/2 + u)) * (Real.exp (3 * u / 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hfinal (by positivity)
    _ = 12 * (5/2 + u) * Real.exp (-(3/2) * u) := by
        rw [← Real.exp_neg]; ring_nf
private lemma poly_le_exp_half (u : ℝ) (hu : 0 ≤ u) :
    12 * (2 + u) * (1 + u) * (5/2 + u) ≤ 2592 * Real.exp (u/2) := by
  have h6 : (1:ℝ) + u/6 ≤ Real.exp (u/6) := by linarith [Real.add_one_le_exp (u/6)]
  have hpos : (0:ℝ) ≤ 1 + u/6 := by linarith
  have hE : (0:ℝ) < Real.exp (u/6) := Real.exp_pos _
  have hsq : (1 + u/6) * (1 + u/6) ≤ Real.exp (u/6) * Real.exp (u/6) :=
    mul_le_mul h6 h6 hpos hE.le
  have hcube : (1 + u/6) * (1 + u/6) * (1 + u/6)
      ≤ Real.exp (u/6) * Real.exp (u/6) * Real.exp (u/6) :=
    mul_le_mul hsq h6 hpos (by positivity)
  have hexp : Real.exp (u/6) * Real.exp (u/6) * Real.exp (u/6) = Real.exp (u/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [← hexp]
  nlinarith [hcube, hu]
private lemma norm_Gamma_mid_at (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3/2)
    (u : ℝ) (hueq : |z.im| = u) :
    ‖Complex.Gamma z‖ ≤ 12 * (5/2 + u) * Real.exp (-(3/2) * u) := by
  rw [← hueq]; exact norm_Gamma_mid z h1 h2
private lemma Gamma_eq_shift (z : ℂ) (hz : z - 1 ≠ 0) :
    Complex.Gamma z = (z - 1) * Complex.Gamma (z - 1) := by
  have h := Complex.Gamma_add_one (z - 1) hz
  rwa [sub_add_cancel] at h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_right (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3) :
    ‖Complex.Gamma z‖ ≤ 2592 * Real.exp (-|z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (0:ℝ) ≤ u := abs_nonneg _
  have hu2 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hu3 : (0:ℝ) ≤ u ^ 3 := by positivity
  have hE0 : (0:ℝ) < Real.exp (-(3/2) * u) := Real.exp_pos _
  set P : ℝ := 12 * (2 + u) * (1 + u) * (5/2 + u) with hPdef
  have hP0 : (0:ℝ) ≤ P := by rw [hPdef]; positivity
  have hmain : ‖Complex.Gamma z‖ ≤ P * Real.exp (-(3/2) * u) := by
    rcases le_or_gt z.re (3/2 : ℝ) with hA | hA
    · have h := norm_Gamma_mid_at z h1 hA u rfl
      have hfac : 12 * (5/2 + u) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      calc ‖Complex.Gamma z‖ ≤ 12 * (5/2 + u) * Real.exp (-(3/2) * u) := h
        _ ≤ P * Real.exp (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
    rcases le_or_gt z.re (5/2 : ℝ) with hB | hB
    ·
      have hre1 : (z - 1).re = z.re - 1 := by simp [Complex.sub_re]
      have him1 : (z - 1).im = z.im := by simp [Complex.sub_im]
      have hne : z - 1 ≠ 0 := by
        intro h
        rw [h] at hre1
        simp at hre1
        linarith
      have hb := norm_Gamma_mid_at (z - 1) (by rw [hre1]; linarith) (by rw [hre1]; linarith)
        u (by rw [him1, hu])
      have hnz : ‖z - 1‖ ≤ 3/2 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hr : |(z - 1).re| ≤ 3/2 := by rw [hre1, abs_le]; constructor <;> linarith
        have hi : |(z - 1).im| = u := by rw [him1, hu]
        linarith
      have hfac : (3/2 + u) * (12 * (5/2 + u)) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      calc ‖Complex.Gamma z‖ = ‖z - 1‖ * ‖Complex.Gamma (z - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift z hne]
        _ ≤ (3/2 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u)) := by
            refine mul_le_mul hnz hb (norm_nonneg _) (by linarith)
        _ = ((3/2 + u) * (12 * (5/2 + u))) * Real.exp (-(3/2) * u) := by ring
        _ ≤ P * Real.exp (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
    ·
      have hre1 : (z - 1).re = z.re - 1 := by simp [Complex.sub_re]
      have him1 : (z - 1).im = z.im := by simp [Complex.sub_im]
      have hre2 : (z - 1 - 1).re = z.re - 2 := by simp [Complex.sub_re]; ring
      have him2 : (z - 1 - 1).im = z.im := by simp [Complex.sub_im]
      have hne1 : z - 1 ≠ 0 := by
        intro h; rw [h] at hre1; simp at hre1; linarith
      have hne2 : (z - 1) - 1 ≠ 0 := by
        intro h; rw [h] at hre2; simp at hre2; linarith
      have hb := norm_Gamma_mid_at (z - 1 - 1) (by rw [hre2]; linarith)
        (by rw [hre2]; linarith) u (by rw [him2, hu])
      have hn1 : ‖z - 1‖ ≤ 2 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hr : |(z - 1).re| ≤ 2 := by rw [hre1, abs_le]; constructor <;> linarith
        have hi : |(z - 1).im| = u := by rw [him1, hu]
        linarith
      have hn2 : ‖z - 1 - 1‖ ≤ 1 + u := by
        refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
        have hr : |(z - 1 - 1).re| ≤ 1 := by rw [hre2, abs_le]; constructor <;> linarith
        have hi : |(z - 1 - 1).im| = u := by rw [him2, hu]
        linarith
      have hfac : (2 + u) * ((1 + u) * (12 * (5/2 + u))) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      have hstep : ‖Complex.Gamma (z - 1)‖
          ≤ (1 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u)) := by
        calc ‖Complex.Gamma (z - 1)‖ = ‖z - 1 - 1‖ * ‖Complex.Gamma (z - 1 - 1)‖ := by
              rw [← norm_mul, ← Gamma_eq_shift (z - 1) hne2]
          _ ≤ (1 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u)) :=
              mul_le_mul hn2 hb (norm_nonneg _) (by linarith)
      calc ‖Complex.Gamma z‖ = ‖z - 1‖ * ‖Complex.Gamma (z - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift z hne1]
        _ ≤ (2 + u) * ((1 + u) * (12 * (5/2 + u) * Real.exp (-(3/2) * u))) := by
            refine mul_le_mul hn1 hstep (norm_nonneg _) (by linarith)
        _ = ((2 + u) * ((1 + u) * (12 * (5/2 + u)))) * Real.exp (-(3/2) * u) := by ring
        _ ≤ P * Real.exp (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
  have hEh : (0:ℝ) < Real.exp (u/2) := Real.exp_pos _
  have hEn : (0:ℝ) < Real.exp (-(u/2)) := Real.exp_pos _
  have heq : Real.exp (-(u/2)) * Real.exp (u/2) = 1 := by
    rw [← Real.exp_add]; simp
  have hPabs : P * Real.exp (-(u/2)) ≤ 2592 := by
    have hpoly : P ≤ 2592 * Real.exp (u/2) := by rw [hPdef]; exact poly_le_exp_half u hu0
    nlinarith [hpoly, hEn, heq]
  have hsplit : Real.exp (-(3/2) * u) = Real.exp (-(u/2)) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  calc ‖Complex.Gamma z‖ ≤ P * Real.exp (-(3/2) * u) := hmain
    _ = (P * Real.exp (-(u/2))) * Real.exp (-u) := by rw [hsplit]; ring
    _ ≤ 2592 * Real.exp (-u) := mul_le_mul_of_nonneg_right hPabs (Real.exp_pos _).le
lemma CGamma_def : CGamma = 5184 := rfl
lemma CGamma_pos : 0 < CGamma := by rw [CGamma_def]; norm_num
private lemma inv_mul_le_two_mul_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 ≤ a + b) : (a * b)⁻¹ ≤ 2 * (a⁻¹ + b⁻¹) := by
  have hai : (0:ℝ) < a⁻¹ := by positivity
  have hbi : (0:ℝ) < b⁻¹ := by positivity
  rw [mul_inv]
  rcases le_or_gt (1/2 : ℝ) a with h | h
  · have h2 : a⁻¹ ≤ 2 := by
      have hc : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
      nlinarith
    nlinarith
  · have hb2 : (1:ℝ)/2 ≤ b := by linarith
    have h2 : b⁻¹ ≤ 2 := by
      have hc : b⁻¹ * b = 1 := inv_mul_cancel₀ hb.ne'
      nlinarith
    nlinarith
private lemma Gamma_zero' : Complex.Gamma 0 = 0 := by simp
private lemma Gamma_neg_one' : Complex.Gamma (-1) = 0 := by
  have h := Complex.Gamma_neg_nat_eq_zero 1
  norm_num at h
  exact h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_strip (z : ℂ) (h1 : -(101/100 : ℝ) ≤ z.re) (h2 : z.re ≤ 3) :
    ‖Complex.Gamma z‖ ≤ CGamma * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * Real.exp (-|z.im|) := by
  rw [CGamma_def]
  have hia : (0:ℝ) ≤ ‖z‖⁻¹ := by positivity
  have hib : (0:ℝ) ≤ ‖z + 1‖⁻¹ := by positivity
  have hexp0 : (0:ℝ) < Real.exp (-|z.im|) := Real.exp_pos _
  rcases le_or_gt (1/2 : ℝ) z.re with hR | hL
  · calc ‖Complex.Gamma z‖ ≤ 2592 * Real.exp (-|z.im|) := norm_Gamma_right z hR h2
      _ ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * Real.exp (-|z.im|) := by
          have hc : (2592:ℝ) ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) := by linarith
          exact mul_le_mul_of_nonneg_right hc hexp0.le
  · by_cases hz0 : z = 0
    · rw [hz0, Gamma_zero', norm_zero]
      positivity
    by_cases hz1 : z = -1
    · rw [hz1, Gamma_neg_one', norm_zero]
      positivity
    have hz1ne : z + 1 ≠ 0 := fun h => hz1 (by linear_combination h)
    have hnz : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
    have hnz1 : (0:ℝ) < ‖z + 1‖ := norm_pos_iff.mpr hz1ne
    have hstep1 : Complex.Gamma (z + 1) = z * Complex.Gamma z := Complex.Gamma_add_one z hz0
    have hstep2 : Complex.Gamma (z + 2) = (z + 1) * Complex.Gamma (z + 1) := by
      have h := Complex.Gamma_add_one (z + 1) hz1ne
      rw [show z + 1 + 1 = z + 2 from by ring] at h
      exact h
    have hprod : Complex.Gamma (z + 2) = (z + 1) * z * Complex.Gamma z := by
      rw [hstep2, hstep1]; ring
    have hre2 : (z + 2).re = z.re + 2 := by simp [Complex.add_re]
    have him2 : (z + 2).im = z.im := by simp [Complex.add_im]
    have hb := norm_Gamma_right (z + 2) (by rw [hre2]; linarith) (by rw [hre2]; linarith)
    rw [him2] at hb
    have hG : ‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖) ≤ 2592 * Real.exp (-|z.im|) := by
      calc ‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖)
          = ‖(z + 1) * z * Complex.Gamma z‖ := by
            rw [norm_mul, norm_mul]; ring
        _ = ‖Complex.Gamma (z + 2)‖ := by rw [hprod]
        _ ≤ 2592 * Real.exp (-|z.im|) := hb
    have hsum : (1:ℝ) ≤ ‖z‖ + ‖z + 1‖ := by
      have h := norm_sub_le (z + 1) z
      rw [show z + 1 - z = (1:ℂ) from by ring, norm_one] at h
      linarith
    have hkey := inv_mul_le_two_mul_add_inv hnz hnz1 hsum
    have hA0 : (0:ℝ) < ‖z‖ * ‖z + 1‖ := by positivity
    calc ‖Complex.Gamma z‖
        = (‖Complex.Gamma z‖ * (‖z‖ * ‖z + 1‖)) * (‖z‖ * ‖z + 1‖)⁻¹ := by
          field_simp
      _ ≤ (2592 * Real.exp (-|z.im|)) * (‖z‖ * ‖z + 1‖)⁻¹ :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ (2592 * Real.exp (-|z.im|)) * (2 * (‖z‖⁻¹ + ‖z + 1‖⁻¹)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * Real.exp (-|z.im|) := by
          nlinarith [hexp0.le, hia, hib]
theorem norm_Gamma_le_of_dist (z : ℂ) (h1 : -(101/100 : ℝ) ≤ z.re) (h2 : z.re ≤ 3)
    (h3 : 1/100 ≤ ‖z‖) (h4 : 1/100 ≤ ‖z + 1‖) :
    ‖Complex.Gamma z‖ ≤ 201 * CGamma * Real.exp (-|z.im|) := by
  have hnz : (0:ℝ) < ‖z‖ := by linarith
  have hnz1 : (0:ℝ) < ‖z + 1‖ := by linarith
  have hia : ‖z‖⁻¹ ≤ 100 := by
    have hc : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hnz.ne'
    have : (0:ℝ) < ‖z‖⁻¹ := by positivity
    nlinarith
  have hib : ‖z + 1‖⁻¹ ≤ 100 := by
    have hc : ‖z + 1‖⁻¹ * ‖z + 1‖ = 1 := inv_mul_cancel₀ hnz1.ne'
    have : (0:ℝ) < ‖z + 1‖⁻¹ := by positivity
    nlinarith
  have hexp0 : (0:ℝ) < Real.exp (-|z.im|) := Real.exp_pos _
  refine (norm_Gamma_strip z h1 h2).trans ?_
  have hc : CGamma * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) ≤ 201 * CGamma := by
    have := CGamma_pos
    nlinarith
  exact mul_le_mul_of_nonneg_right hc hexp0.le
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
end Helpers
section RectInt
end RectInt
section Winding
end Winding
section CauchyFormula
end CauchyFormula
section PerronKernel
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma norm_prod_euler_factors_le {N : ℕ} {s : ℂ} (hσ : 0 ≤ s.re) (c : ℕ → ℂ)
    (hc : ∀ p ∈ N.primeFactors, ‖c p‖ ≤ 1) :
    ‖∏ p ∈ N.primeFactors, (1 - c p * (p : ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
  rw [norm_prod]
  have hterm : ∀ p ∈ N.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ 2 := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : 0 < p := by omega
    have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.neg_re]
    have hple : (p : ℝ) ^ (-s.re) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos
      · exact_mod_cast Nat.one_le_of_lt hp2
      · linarith
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-s)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * 1 := by
          have h1 := hc p hp
          have h2 : ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * 1 := by
            apply mul_le_mul h1 _ (norm_nonneg _) zero_le_one
            rw [hcpow]
            exact hple
          linarith
      _ = 2 := by norm_num
  calc ∏ p ∈ N.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖
      ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) :=
        Finset.prod_le_prod (fun p _ => norm_nonneg _) hterm
    _ = 2 ^ N.primeFactors.card := Finset.prod_const 2
end EulerFactors
section DivisorBound
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma two_le_rpow_inv_800 {p : ℕ} (hp : 2 ^ 800 ≤ p) :
    (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 800) := by
  have hcast : ((2 : ℝ)) ^ (800 : ℕ) ≤ (p : ℝ) := by
    exact_mod_cast hp
  have hbase : ((2 : ℝ) ^ (800 : ℕ)) ^ ((1 : ℝ) / 800) = 2 := by
    rw [← Real.rpow_natCast (2 : ℝ) 800, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  calc (2 : ℝ) = ((2 : ℝ) ^ (800 : ℕ)) ^ ((1 : ℝ) / 800) := hbase.symm
    _ ≤ (p : ℝ) ^ ((1 : ℝ) / 800) :=
        Real.rpow_le_rpow (by positivity) hcast (by norm_num)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma two_pow_card_primeFactors_le_rpow {m : ℕ} (hm : m ≠ 0) :
    (2 : ℝ) ^ m.primeFactors.card
      ≤ (2 : ℝ) ^ (2 ^ 800 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 800) := by
  classical
  set S := m.primeFactors with hS
  set Sb := S.filter (fun p => 2 ^ 800 ≤ p) with hSb
  set Ss := S.filter (fun p => ¬ 2 ^ 800 ≤ p) with hSs
  have hcard : Sb.card + Ss.card = S.card := by
    rw [hSs, hSb]
    exact Finset.card_filter_add_card_filter_not (fun p => 2 ^ 800 ≤ p)
  have hsmall : Ss.card ≤ 2 ^ 800 := by
    have hsub : Ss ⊆ Finset.range (2 ^ 800) := by
      intro p hp
      rw [hSs, Finset.mem_filter] at hp
      exact Finset.mem_range.mpr (not_le.mp hp.2)
    calc Ss.card ≤ (Finset.range (2 ^ 800)).card := Finset.card_le_card hsub
      _ = 2 ^ 800 := Finset.card_range _
  have hsmallpow : (2 : ℝ) ^ Ss.card ≤ (2 : ℝ) ^ (2 ^ 800 : ℕ) :=
    pow_le_pow_right₀ (by norm_num) hsmall
  have hbigpow : (2 : ℝ) ^ Sb.card ≤ (m : ℝ) ^ ((1 : ℝ) / 800) := by
    have hterm : (2 : ℝ) ^ Sb.card ≤ ∏ p ∈ Sb, (p : ℝ) ^ ((1 : ℝ) / 800) := by
      rw [← Finset.prod_const (2 : ℝ)]
      apply Finset.prod_le_prod (fun p _ => by norm_num)
      intro p hp
      rw [hSb, Finset.mem_filter] at hp
      exact two_le_rpow_inv_800 hp.2
    have hprodrw : ∏ p ∈ Sb, (p : ℝ) ^ ((1 : ℝ) / 800)
        = ((∏ p ∈ Sb, p : ℕ) : ℝ) ^ ((1 : ℝ) / 800) := by
      rw [Nat.cast_prod]
      exact (Real.finsetProd_rpow Sb _ (fun p _ => by positivity) _)
    have hdvd : (∏ p ∈ Sb, p) ∣ m := by
      have h1 : (∏ p ∈ Sb, p) ∣ ∏ p ∈ S, p :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd m)
    have hle : ((∏ p ∈ Sb, p : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd
    calc (2 : ℝ) ^ Sb.card ≤ ∏ p ∈ Sb, (p : ℝ) ^ ((1 : ℝ) / 800) := hterm
      _ = ((∏ p ∈ Sb, p : ℕ) : ℝ) ^ ((1 : ℝ) / 800) := hprodrw
      _ ≤ (m : ℝ) ^ ((1 : ℝ) / 800) :=
          Real.rpow_le_rpow (by positivity) hle (by norm_num)
  calc (2 : ℝ) ^ S.card = (2 : ℝ) ^ Ss.card * (2 : ℝ) ^ Sb.card := by
        rw [← pow_add, add_comm, hcard]
    _ ≤ (2 : ℝ) ^ (2 ^ 800 : ℕ) * (m : ℝ) ^ ((1 : ℝ) / 800) := by
        apply mul_le_mul hsmallpow hbigpow (by positivity) (by positivity)
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma LFunction_eq_primitive_mul_prod {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s
      = DirichletCharacter.LFunction χ.primitiveCharacter s *
          ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inl hχ') (s := s)
  rwa [χ.changeLevel_primitiveCharacter] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunction_le_convexity_nonprincipal {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 100000 * 2 ^ N.primeFactors.card
          * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNpos
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hdN : (χ.conductor : ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.le_of_dvd hNpos χ.conductor_dvd_level
  have hd1 : (1:ℝ) ≤ (χ.conductor : ℝ) := by
    have := Nat.pos_of_ne_zero χ.conductor_ne_zero
    exact_mod_cast this
  have hprim := norm_LFunction_le_convexity' χ.primitiveCharacter_isPrimitive hχ' hσ1 hσ2
  have hmax0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hbase2 : (0:ℝ) < (χ.conductor : ℝ) * (|s.im| + 2) := by positivity
  have hbase2' : (χ.conductor : ℝ) * (|s.im| + 2) ≤ (N:ℝ) * (|s.im| + 2) := by
    apply mul_le_mul_of_nonneg_right hdN (by linarith)
  have hDpow : ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
      ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_le_rpow hbase2.le hbase2' hmax0
  have hlog : Real.log ((χ.conductor : ℝ) * (|s.im| + 3))
      ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := by
    apply Real.log_le_log (by positivity)
    apply mul_le_mul_of_nonneg_right hdN (by linarith)
  have hlog0 : (0:ℝ) ≤ Real.log ((χ.conductor : ℝ) * (|s.im| + 3)) := by
    apply Real.log_nonneg
    nlinarith
  have hDpow0 : (0:ℝ) ≤ ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_nonneg hbase2.le _
  have hDpowN0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_nonneg (by positivity) _
  have hlogN0 : (0:ℝ) ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := hlog0.trans hlog
  have hprimN : ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖
      ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by
    calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖
        ≤ 100000 * ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((χ.conductor : ℝ) * (|s.im| + 3)) := hprim
      _ ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hDpow (by norm_num)
          · exact hlog
          · exact hlog0
          · positivity
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ 2 ^ N.primeFactors.card := by
    apply norm_prod_euler_factors_le (by linarith : (0:ℝ) ≤ s.re)
    intro p _
    exact χ.primitiveCharacter.norm_le_one _
  rw [LFunction_eq_primitive_mul_prod hχ s, norm_mul]
  calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ *
      ‖∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ (100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3))) * 2 ^ N.primeFactors.card := by
        apply mul_le_mul hprimN hprod (norm_nonneg _) (by positivity)
    _ = 100000 * 2 ^ N.primeFactors.card
          * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) := by ring
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def saw (t : ℝ) : ℝ := Int.fract t - 1/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def qpoly (y : ℝ) : ℝ := (y^2 - y)/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def sawInt (t : ℝ) : ℝ := qpoly (Int.fract t)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma abs_saw_le (t : ℝ) : |saw t| ≤ 1/2 := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  rw [saw, abs_le]
  constructor <;> nlinarith
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma abs_sawInt_le (t : ℝ) : |sawInt t| ≤ 1/8 := by
  have h1 := Int.fract_nonneg t
  have h2 := Int.fract_lt_one t
  rw [sawInt, qpoly, abs_le]
  constructor <;> nlinarith [sq_nonneg (Int.fract t - 1/2)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma sawInt_intCast (n : ℤ) : sawInt (n : ℝ) = 0 := by
  rw [sawInt, Int.fract_intCast, qpoly]
  norm_num
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma continuous_qpoly : Continuous qpoly := by
  unfold qpoly
  fun_prop
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma continuous_sawInt : Continuous sawInt := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne ((⌊x⌋ : ℤ) : ℝ) x with hx | hx
  ·
    set n : ℤ := ⌊x⌋ with hn
    have hleft : Tendsto sawInt (𝓝[<] ((n : ℤ) : ℝ)) (𝓝 0) := by
      have h1 : Tendsto Int.fract (𝓝[<] ((n : ℤ) : ℝ)) (𝓝 1) := tendsto_fract_left' n
      have h2 := (continuous_qpoly.tendsto 1).comp h1
      have h3 : qpoly 1 = 0 := by rw [qpoly]; norm_num
      rw [h3] at h2
      exact h2.congr (fun y => rfl)
    have hright : Tendsto sawInt (𝓝[≥] ((n : ℤ) : ℝ)) (𝓝 0) := by
      have h1 : Tendsto Int.fract (𝓝[≥] ((n : ℤ) : ℝ)) (𝓝 0) := tendsto_fract_right' n
      have h2 := (continuous_qpoly.tendsto 0).comp h1
      have h3 : qpoly 0 = 0 := by rw [qpoly]; norm_num
      rw [h3] at h2
      exact h2.congr (fun y => rfl)
    have hcomb : Tendsto sawInt (𝓝 ((n : ℤ) : ℝ)) (𝓝 0) := by
      rw [← nhdsLT_sup_nhdsGE ((n : ℤ) : ℝ)]
      exact hleft.sup hright
    rw [← hx]
    show Tendsto sawInt (𝓝 ((n : ℤ) : ℝ)) (𝓝 (sawInt ((n : ℤ) : ℝ)))
    rw [sawInt_intCast n]
    exact hcomb
  ·
    have h1 : ContinuousAt Int.fract x := continuousAt_fract (Ne.symm hx)
    exact continuous_qpoly.continuousAt.comp h1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma hasDerivWithinAt_sawInt (x : ℝ) :
    HasDerivWithinAt sawInt (saw x) (Ioi x) x := by
  set n : ℤ := ⌊x⌋ with hn
  set q : ℝ → ℝ := fun t => ((t - (n : ℝ))^2 - (t - (n : ℝ)))/2 with hq
  have hqd : HasDerivAt q (x - (n : ℝ) - 1/2) x := by
    rw [hq]
    have h1 : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h3 := ((h1.pow 2).sub h1).div_const 2
    have hv : ((2:ℕ) * (x - (n : ℝ)) ^ 1 * 1 - 1) / 2 = x - (n : ℝ) - 1/2 := by
      push_cast
      ring
    rw [← hv]
    exact h3
  have hev : sawInt =ᶠ[𝓝[>] x] q := by
    have hmem : Iio ((n : ℝ) + 1) ∈ 𝓝[>] x :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Int.lt_floor_add_one x))
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht1 ht2
    have hfloor : ⌊t⌋ = n := by
      rw [Int.floor_eq_iff]
      exact ⟨le_trans (Int.floor_le x) (le_of_lt ht2), by exact_mod_cast ht1⟩
    rw [sawInt, qpoly, ← Int.self_sub_floor, hfloor, hq]
  have hx0 : sawInt x = q x := by
    rw [sawInt, qpoly, ← Int.self_sub_floor, ← hn, hq]
  have hval : saw x = x - (n : ℝ) - 1/2 := by
    rw [saw, ← Int.self_sub_floor, ← hn]
  rw [hval]
  exact (hqd.hasDerivWithinAt).congr_of_eventuallyEq hev hx0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_cpow_Ioi (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [Complex.cpow_zero]
    exact continuousWithinAt_const
  · exact ((hasDerivAt_ofReal_cpow_const ht0.ne' hc).differentiableAt.continuousAt).continuousWithinAt
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_ofReal_mul_cpow {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ‖((f t : ℝ) : ℂ) * (t : ℂ) ^ c‖ = |f t| * t ^ c.re := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_saw_mul (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply AEStronglyMeasurable.mul _ (aestronglyMeasurable_cpow_Ioi c)
  apply Measurable.aestronglyMeasurable
  apply Complex.measurable_ofReal.comp
  exact (measurable_fract.sub measurable_const)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_sawInt_mul (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply AEStronglyMeasurable.mul _ (aestronglyMeasurable_cpow_Ioi c)
  exact (Complex.continuous_ofReal.comp continuous_sawInt).aestronglyMeasurable
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma integrableOn_saw_mul {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) := by
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
    (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul (1/2 : ℝ))
    (aestronglyMeasurable_saw_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_ofReal_mul_cpow ht0]
  have hre : (-s-1).re = -s.re - 1 := by
    simp [Complex.sub_re, Complex.neg_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (abs_saw_le t) (Real.rpow_nonneg ht0.le _)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma integrableOn_sawInt_mul {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)) (Ioi 1) := by
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
    (by linarith : -s.re - 2 < -1) zero_lt_one).const_mul (1/8 : ℝ))
    (aestronglyMeasurable_sawInt_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_ofReal_mul_cpow ht0]
  have hre : (-s-2).re = -s.re - 2 := by
    simp [Complex.sub_re, Complex.neg_re]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (abs_sawInt_le t) (Real.rpow_nonneg ht0.le _)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma zeta_eq_sub_saw_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s/(s-1) - 1/2
      - s * ∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at hs
    simp at hs
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    have h1 : ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖ = (n : ℝ) := by
      simp [Nat.card_Icc]
    rw [h1, Real.rpow_one]
  have base := LSeries_eq_mul_integral' (1 : ℕ → ℂ) (by norm_num : (0:ℝ) ≤ 1) hs hO
  rw [← LSeries_one_eq_riemannZeta hs, base]
  have hptwise : ∀ t ∈ Ioi (1:ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s+1))
        = (t : ℂ) ^ (-s) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have htC : (t : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt ht0
    have hsum2 : (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℕ) : ℂ) := by
      simp [Nat.card_Icc]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) = t - Int.fract t := by
      have h1 : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor (le_of_lt ht0)
      have h2 : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h1
      rw [h2, ← Int.self_sub_fract]
    have hflC : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - (1/2 : ℂ) - ((saw t : ℝ) : ℂ) := by
      have h3 : ((⌊t⌋₊ : ℕ) : ℂ) = (((⌊t⌋₊ : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, hfl, saw]
      push_cast
      ring
    have hexp : -(s+1) = -s-1 := by ring
    have hcpow : (t : ℂ) * (t : ℂ) ^ (-s-1) = (t : ℂ) ^ (-s) := by
      have h4 : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s-1) * (t : ℂ) ^ (1:ℂ) := by
        rw [← Complex.cpow_add _ _ htC]
        congr 1
        ring
      rw [h4, Complex.cpow_one]
      exact mul_comm ((t : ℂ)) ((t : ℂ) ^ (-s-1))
    rw [hsum2, hexp, hflC]
    calc ((t : ℂ) - 1/2 - ((saw t : ℝ) : ℂ)) * (t : ℂ) ^ (-s-1)
        = (t : ℂ) * (t : ℂ) ^ (-s-1) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by ring
      _ = (t : ℂ) ^ (-s) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by rw [hcpow]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hptwise]
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [Complex.neg_re]; linarith) zero_lt_one
  have hI2 : IntegrableOn (fun t : ℝ => (1/2 : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) := by
    apply Integrable.const_mul
    exact integrableOn_Ioi_cpow_of_lt
      (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one
  have hI3 : IntegrableOn (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) :=
    integrableOn_saw_mul (by linarith)
  have hsubint : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)) (Ioi 1) := hI1.sub hI2
  have hsplit1 : (∫ x in Ioi (1:ℝ),
        ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1) - ((saw x : ℝ) : ℂ) * (x : ℂ) ^ (-s-1)))
      = (∫ x in Ioi (1:ℝ), ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)))
        - ∫ x in Ioi (1:ℝ), ((saw x : ℝ) : ℂ) * (x : ℂ) ^ (-s-1) :=
    MeasureTheory.integral_sub hsubint hI3
  have hsplit2 : (∫ x in Ioi (1:ℝ), ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)))
      = (∫ x in Ioi (1:ℝ), (x : ℂ) ^ (-s))
        - ∫ x in Ioi (1:ℝ), (1/2 : ℂ) * (x : ℂ) ^ (-s-1) :=
    MeasureTheory.integral_sub hI1 hI2
  rw [hsplit1, hsplit2, MeasureTheory.integral_const_mul]
  have hval1 : (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simp only [Complex.neg_re]; linarith) zero_lt_one]
    rw [Complex.ofReal_one, Complex.one_cpow]
    have h5 : -s + 1 ≠ 0 := by
      intro h
      apply hs1
      linear_combination -h
    field_simp
    ring
  have hval2 : (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s-1)) = 1/s := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith) zero_lt_one]
    rw [Complex.ofReal_one, Complex.one_cpow]
    have h6 : -s - 1 + 1 = -s := by ring
    rw [h6]
    field_simp
  rw [hval1, hval2]
  field_simp
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma saw_integral_eq_sawInt {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1))
      = (s+1) * ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2) := by
  set g : ℝ → ℂ := fun t => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) with hg
  set g' : ℝ → ℂ := fun t => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)
    + ((sawInt t : ℝ) : ℂ) * ((-s-1) * (t : ℂ) ^ (-s-2)) with hg'
  have hr0 : (-s-1 : ℂ) ≠ 0 := by
    intro h
    have : (-s-1 : ℂ).re = 0 := by rw [h]; simp
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re] at this
    linarith
  have hIoi : IntegrableOn g' (Ioi (1:ℝ)) := by
    apply MeasureTheory.Integrable.add
    · exact integrableOn_saw_mul (by linarith)
    · have h7 : IntegrableOn
          (fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)))
          (Ioi (1:ℝ)) := (integrableOn_sawInt_mul (by linarith)).const_mul _
      apply h7.congr_fun _ measurableSet_Ioi
      intro t _
      ring
  have hFTC : ∀ T : ℝ, 1 ≤ T → (∫ t in (1:ℝ)..T, g' t) = g T := by
    intro T hT
    have hcont : ContinuousOn g (Icc 1 T) := by
      apply ContinuousOn.mul
      · exact (Complex.continuous_ofReal.comp continuous_sawInt).continuousOn
      · intro t ht
        have ht0 : (0:ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
        exact ((hasDerivAt_ofReal_cpow_const ht0.ne' hr0).differentiableAt.continuousAt).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo (1:ℝ) T, HasDerivWithinAt g (g' t) (Ioi t) t := by
      intro t ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht.1
      have h1 : HasDerivWithinAt (fun u : ℝ => ((sawInt u : ℝ) : ℂ)) ((saw t : ℝ) : ℂ)
          (Ioi t) t := (hasDerivWithinAt_sawInt t).ofReal_comp
      have h2 : HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ (-s-1))
          ((-s-1) * (t : ℂ) ^ (-s-2)) (Ioi t) t := by
        have h3 := (hasDerivAt_ofReal_cpow_const ht0.ne' hr0).hasDerivWithinAt
          (s := Ioi t)
        have h4 : (-s-1-1 : ℂ) = -s-2 := by ring
        rwa [h4] at h3
      exact h1.mul h2
    have hint : IntervalIntegrable g' MeasureTheory.volume 1 T := by
      apply MeasureTheory.IntegrableOn.intervalIntegrable
      rw [uIcc_of_le hT]
      apply hIoi.mono_set_ae
      rw [MeasureTheory.ae_le_set]
      have h8 : Icc (1:ℝ) T \ Ioi 1 ⊆ {1} := by
        intro x hx
        have h8a : (1:ℝ) ≤ x := hx.1.1
        have h8b : ¬ (1:ℝ) < x := hx.2
        have h8c : x = 1 := le_antisymm (not_lt.mp h8b) h8a
        simp [h8c]
      exact MeasureTheory.measure_mono_null h8 (MeasureTheory.measure_singleton 1)
    have h9 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont hderiv hint
    rw [h9]
    have h10 : g 1 = 0 := by
      rw [hg]
      have h11 : sawInt (1:ℝ) = 0 := by
        have := sawInt_intCast 1
        simpa using this
      simp [h11]
    rw [h10, sub_zero]
  have hglim : Tendsto (fun T : ℝ => g T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T => (1/8 : ℝ) * T ^ (-s.re - 1))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      have hT0 : (0:ℝ) < T := lt_of_lt_of_le zero_lt_one hT
      rw [hg]
      have h12 := norm_ofReal_mul_cpow (f := sawInt) hT0 (-s-1)
      simp only [] at h12 ⊢
      rw [h12]
      have hre : (-s-1 : ℂ).re = -s.re - 1 := by
        simp [Complex.sub_re, Complex.neg_re]
      rw [hre]
      exact mul_le_mul_of_nonneg_right (abs_sawInt_le T) (Real.rpow_nonneg hT0.le _)
    · have h13 : Tendsto (fun T : ℝ => T ^ (-(s.re + 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h14 := h13.const_mul (1/8 : ℝ)
      rw [mul_zero] at h14
      apply h14.congr
      intro T
      congr 1
      ring_nf
  have hlim1 : Tendsto (fun T : ℝ => ∫ t in (1:ℝ)..T, g' t) atTop
      (𝓝 (∫ t in Ioi (1:ℝ), g' t)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi 1 hIoi tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ t in (1:ℝ)..T, g' t) atTop (𝓝 0) := by
    apply hglim.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    exact (hFTC T hT).symm
  have hzero : (∫ t in Ioi (1:ℝ), g' t) = 0 := tendsto_nhds_unique hlim1 hlim2
  have hsplit : (∫ t in Ioi (1:ℝ), g' t)
      = (∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1))
        + (-s-1) * ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2) := by
    rw [hg']
    rw [MeasureTheory.integral_add (integrableOn_saw_mul (by linarith)) _]
    · congr 1
      have h15 : (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * ((-s-1) * (t : ℂ) ^ (-s-2)))
          = fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)) := by
        funext t
        ring
      rw [h15, MeasureTheory.integral_const_mul]
    · have h7 : IntegrableOn
          (fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)))
          (Ioi (1:ℝ)) := (integrableOn_sawInt_mul (by linarith)).const_mul _
      apply h7.congr_fun _ measurableSet_Ioi
      intro t _
      ring
  rw [hsplit] at hzero
  linear_combination hzero
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def Kint (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma differentiableAt_Kint {s₀ : ℂ} (hs₀ : -1 < s₀.re) :
    DifferentiableAt ℂ Kint s₀ := by
  set r : ℝ := (s₀.re + 1)/2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := s₀.re - r with hρ
  have hρ1 : -1 < ρ := by rw [hρ, hr]; linarith
  set δ : ℝ := (ρ + 1)/2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hexp : δ - ρ - 2 < -1 := by rw [hδ]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (t : ℝ) => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2))
    (F' := fun (z : ℂ) (t : ℝ) =>
      ((sawInt t : ℝ) : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)))
    (μ := MeasureTheory.volume.restrict (Ioi (1:ℝ)))
    (x₀ := s₀)
    (bound := fun t => (1/(8*δ)) * t ^ (δ - ρ - 2))
    (s := Metric.ball s₀ r)
    (Metric.ball_mem_nhds s₀ hr0)
    (Eventually.of_forall (fun z => aestronglyMeasurable_sawInt_mul _))
    (integrableOn_sawInt_mul hs₀)
    ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt
  ·
    apply AEStronglyMeasurable.mul
      ((Complex.continuous_ofReal.comp continuous_sawInt).aestronglyMeasurable)
    apply AEStronglyMeasurable.mul
    · exact ((Complex.measurable_ofReal.comp Real.measurable_log).neg).aestronglyMeasurable
    · exact aestronglyMeasurable_cpow_Ioi _
  ·
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    intro z hz
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have hzre : ρ ≤ z.re := by
      have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
        rw [show z.re - s₀.re = (z - s₀).re from by simp [Complex.sub_re]]
        exact Complex.abs_re_le_norm _
      have h2 : ‖z - s₀‖ < r := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hz
      have h3 := abs_le.mp (le_of_lt (lt_of_le_of_lt h1 h2))
      rw [hρ]
      linarith [h3.1]
    have hlogpos : (0:ℝ) ≤ Real.log t := Real.log_nonneg ht1.le
    have hnorm : ‖((sawInt t : ℝ) : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2))‖
        = |sawInt t| * (Real.log t * t ^ ((-z-2).re)) := by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        abs_of_nonneg hlogpos]
    rw [hnorm]
    have hre2 : (-z-2 : ℂ).re = -z.re - 2 := by
      simp [Complex.sub_re, Complex.neg_re]
    rw [hre2]
    have hb1 : t ^ (-z.re - 2) ≤ t ^ (-ρ - 2) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hb2 : Real.log t ≤ t ^ δ / δ := by
      have h4 : Real.log (t ^ δ) ≤ t ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 _)
      rw [Real.log_rpow ht0] at h4
      have h5 : δ * Real.log t ≤ t ^ δ := by linarith
      rw [le_div_iff₀ hδ0, mul_comm]
      exact h5
    calc |sawInt t| * (Real.log t * t ^ (-z.re - 2))
        ≤ (1/8) * (Real.log t * t ^ (-z.re - 2)) := by
          apply mul_le_mul_of_nonneg_right (abs_sawInt_le t)
          exact mul_nonneg hlogpos (Real.rpow_nonneg ht0.le _)
      _ ≤ (1/8) * ((t ^ δ / δ) * t ^ (-ρ - 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul hb2 hb1 (Real.rpow_nonneg ht0.le _)
          positivity
      _ = (1/(8*δ)) * t ^ (δ - ρ - 2) := by
          rw [show δ - ρ - 2 = δ + (-ρ - 2) from by ring, Real.rpow_add ht0]
          field_simp
  ·
    exact (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  ·
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    intro z _
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    have h1 : HasDerivAt (fun w : ℂ => -w-2) (-1) z := by
      have := ((hasDerivAt_id z).neg).sub_const (2:ℂ)
      simpa using this
    have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w)
        ((t : ℂ) ^ (-z-2) * Complex.log (t : ℂ) * 1) (-z-2) :=
      (hasDerivAt_id (-z-2)).const_cpow (Or.inl htC)
    have h3 := (h2.comp z h1)
    have h4 := h3.const_mul ((sawInt t : ℝ) : ℂ)
    have hlog : Complex.log ((t : ℝ) : ℂ) = ((Real.log t : ℝ) : ℂ) :=
      (Complex.ofReal_log ht0.le).symm
    have h5 : HasDerivAt (fun w : ℂ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-w-2))
        (((sawInt t : ℝ) : ℂ) * ((t : ℂ) ^ (-z-2) * Complex.log ((t : ℝ) : ℂ) * 1 * -1))
        z := h4
    rw [hlog] at h5
    have hval : ((sawInt t : ℝ) : ℂ) * ((t : ℂ) ^ (-z-2) * ((Real.log t : ℝ) : ℂ) * 1 * -1)
        = ((sawInt t : ℝ) : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)) := by
      ring
    rw [hval] at h5
    exact h5
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma zeta0_eq_Kint {s : ℂ} (hs : -1 < s.re) :
    riemannZeta₀ s = 1/2 - s*(s+1)*Kint s := by
  set U : Set ℂ := {z : ℂ | -1 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt (-1)).isPreconnected
  have h2U : (2:ℂ) ∈ U := by
    show (-1:ℝ) < (2:ℂ).re
    norm_num
  have hf : AnalyticOnNhd ℂ riemannZeta₀ U :=
    DifferentiableOn.analyticOnNhd differentiable_riemannZeta₀.differentiableOn hUopen
  have hg : AnalyticOnNhd ℂ (fun z => 1/2 - z*(z+1)*Kint z) U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_sub
    exact (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
      (differentiableAt_Kint hz)
  have hev : riemannZeta₀ =ᶠ[𝓝 (2:ℂ)] (fun z => 1/2 - z*(z+1)*Kint z) := by
    have hopen2 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := by
      apply (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      norm_num
    filter_upwards [hopen2] with z hz
    have hz1 : z ≠ 1 := by
      intro h
      have h1 : (1:ℝ) < (1:ℂ).re := by rw [← h]; exact hz
      rw [Complex.one_re] at h1
      linarith
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzeta0 : riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ := by
      rw [riemannZeta_eq_inv_sub_add hz1]
      ring
    rw [hzeta0, zeta_eq_sub_saw_integral hz, saw_integral_eq_sawInt hz]
    simp only [Kint]
    field_simp
    ring
  exact (hf.eqOn_of_preconnected_of_eventuallyEq hg hUpre h2U hev) hs
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma norm_riemannZeta₀_le {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) :
    ‖riemannZeta₀ z‖ ≤ 1/2 + ‖z‖ * ‖z+1‖ / 4 := by
  have h1 : -1 < z.re := by linarith
  rw [zeta0_eq_Kint h1]
  have hK : ‖Kint z‖ ≤ 1/4 := by
    have hb : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Ioi (1:ℝ))),
        ‖((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)‖ ≤ (1/8) * t ^ (-(3/2) : ℝ) := by
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
      rw [norm_ofReal_mul_cpow ht0]
      have hre2 : (-z-2 : ℂ).re = -z.re - 2 := by
        simp [Complex.sub_re, Complex.neg_re]
      rw [hre2]
      have hb1 : t ^ (-z.re - 2) ≤ t ^ (-(3/2) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      calc |sawInt t| * t ^ (-z.re - 2)
          ≤ (1/8) * t ^ (-z.re - 2) :=
            mul_le_mul_of_nonneg_right (abs_sawInt_le t) (Real.rpow_nonneg ht0.le _)
        _ ≤ (1/8) * t ^ (-(3/2) : ℝ) := by
            apply mul_le_mul_of_nonneg_left hb1 (by norm_num)
    have hint : MeasureTheory.Integrable (fun t : ℝ => (1/8 : ℝ) * t ^ (-(3/2) : ℝ))
        (MeasureTheory.volume.restrict (Ioi (1:ℝ))) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    have h2 := MeasureTheory.norm_integral_le_of_norm_le hint hb
    have h3 : (∫ t in Ioi (1:ℝ), (1/8 : ℝ) * t ^ (-(3/2) : ℝ)) = 1/4 := by
      rw [MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    rw [Kint]
    calc ‖∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)‖
        ≤ ∫ t in Ioi (1:ℝ), (1/8 : ℝ) * t ^ (-(3/2) : ℝ) := h2
      _ = 1/4 := h3
  have hhalf : ‖(1/2 : ℂ)‖ = 1/2 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) from by norm_num, Complex.norm_real]
    norm_num
  calc ‖(1/2 : ℂ) - z*(z+1)*Kint z‖
      ≤ ‖(1/2 : ℂ)‖ + ‖z*(z+1)*Kint z‖ := norm_sub_le _ _
    _ = 1/2 + ‖z‖ * ‖z+1‖ * ‖Kint z‖ := by
        rw [hhalf, norm_mul, norm_mul]
    _ ≤ 1/2 + ‖z‖ * ‖z+1‖ * (1/4) := by
        have h4 : ‖z‖ * ‖z+1‖ * ‖Kint z‖ ≤ ‖z‖ * ‖z+1‖ * (1/4) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        linarith
    _ = 1/2 + ‖z‖ * ‖z+1‖ / 4 := by ring
end ZetaRep
section ZetaHelpers
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma exp_one_le_three_m6 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma exp_four_le_m6 : Real.exp 4 ≤ 81 := by
  have h1 : Real.exp 1 ≤ 3 := exp_one_le_three_m6
  have h0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 1 * Real.exp 1 ≤ 9 := by nlinarith
  have h02 : (0:ℝ) ≤ Real.exp 1 * Real.exp 1 := by positivity
  have h4 : Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  calc Real.exp 4 = Real.exp 1 * Real.exp 1 * (Real.exp 1 * Real.exp 1) := h4
    _ ≤ 9 * 9 := mul_le_mul h2 h2 h02 (by norm_num)
    _ = 81 := by norm_num
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma one_add_abs_mul_exp_neg_sq_le_m6 (v : ℝ) : (1 + |v|) * Real.exp (-v ^ 2) ≤ 3 := by
  have h1 : 1 + |v| ≤ Real.exp |v| := by
    have := Real.add_one_le_exp |v|; linarith
  have h2 : (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp |v| * Real.exp (-v ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h3 : Real.exp |v| * Real.exp (-v ^ 2) = Real.exp (|v| + -v ^ 2) := by
    rw [← Real.exp_add]
  have h4 : |v| + -v ^ 2 ≤ 1 := by
    nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
  calc (1 + |v|) * Real.exp (-v ^ 2) ≤ Real.exp (|v| + -v ^ 2) := by rw [← h3]; exact h2
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr h4
    _ ≤ 3 := exp_one_le_three_m6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_exp_sq_sub_m6 (z w : ℂ) :
    ‖Complex.exp ((z - w) ^ 2)‖ = Real.exp ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  rw [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_exp_mul_ofReal_m6 (u : ℂ) (c : ℝ) :
    ‖Complex.exp (u * (c : ℂ))‖ = Real.exp (u.re * c) := by
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma two_add_abs_le_m6 (y y₀ : ℝ) : 2 + |y| ≤ (2 + |y₀|) * (1 + |y - y₀|) := by
  have hy : y = y₀ + (y - y₀) := by ring
  have h1 : |y| ≤ |y₀| + |y - y₀| := by
    calc |y| = |y₀ + (y - y₀)| := by rw [← hy]
      _ ≤ |y₀| + |y - y₀| := abs_add_le _ _
  nlinarith [abs_nonneg y₀, abs_nonneg (y - y₀),
    mul_nonneg (abs_nonneg y₀) (abs_nonneg (y - y₀))]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma isBigO_double_exp_m6 {P : ℝ} (hP : 1 ≤ P) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ S, ‖f z‖ ≤ P * (4 + |z.im|) ^ 3) :
    f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 S]
      (fun z : ℂ => Real.exp ((Real.log P + 12) * Real.exp |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [Filter.eventually_inf_principal]
  apply Filter.Eventually.of_forall
  intro z hz
  rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (hf z hz).trans ?_
  have hu0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP
  have h4u : (0:ℝ) < 4 + |z.im| := by linarith
  have hlog : Real.log (4 + |z.im|) ≤ 3 + |z.im| := by
    have := Real.log_le_sub_one_of_pos h4u
    linarith
  have hexpu : 1 ≤ Real.exp |z.im| := Real.one_le_exp hu0
  have huexp : |z.im| ≤ Real.exp |z.im| := by
    have := Real.add_one_le_exp |z.im|
    linarith
  have heq : P * (4 + |z.im|) ^ 3
      = Real.exp (Real.log P + 3 * Real.log (4 + |z.im|)) := by
    rw [Real.exp_add, Real.exp_log hP0]
    congr 1
    rw [show (3:ℝ) * Real.log (4 + |z.im|) = ((3:ℕ) : ℝ) * Real.log (4 + |z.im|) from
      by norm_num, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [heq]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hlogP (sub_nonneg.mpr hexpu)]
end ZetaHelpers
section ZetaEdges
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_zeta_le_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    ‖riemannZeta z‖ ≤ 1 + 1 / (z.re - 1) := by
  have h := norm_LFunction_le_of_one_lt_re (N := 1) (1 : DirichletCharacter ℂ 1) hz
  rwa [DirichletCharacter.LFunction_modOne_eq] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_zeta_le_left_edge {z : ℂ} (h1 : -(1/2:ℝ) ≤ z.re) (h2 : z.re < 0) :
    ‖riemannZeta z‖ ≤ 12 * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  have hs1 : ∀ n : ℕ, (1 - z : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.natCast_re] at hre
    have hn : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hs2 : (1 - z : ℂ) ≠ 1 := by
    intro h
    apply hz0
    linear_combination -h
  have hFE := riemannZeta_one_sub hs1 hs2
  have hz' : (1 : ℂ) - (1 - z) = z := by ring
  rw [hz'] at hFE
  have hcos : Complex.cos (↑π * (1 - z) / 2) = Complex.sin (↑π * (z + (0:ℝ)) / 2) := by
    rw [show (↑π * (1 - z) / 2 : ℂ) = ↑π/2 - ↑π * (z + (0:ℝ))/2 from by push_cast; ring]
    exact Complex.cos_pi_div_two_sub _
  rw [hcos] at hFE
  rw [hFE]
  have hnorm : ‖(2 : ℂ) * (2 * ↑π) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
      Complex.sin (↑π * (z + (0:ℝ)) / 2) * riemannZeta (1 - z)‖
      = 2 * ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ *
          ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + (0:ℝ)) / 2)‖ *
          ‖riemannZeta (1 - z)‖ := by
    simp only [norm_mul, Complex.norm_ofNat]
    ring
  rw [hnorm]
  have hpi0 : (0:ℝ) < 2 * π := by positivity
  have h2pi : ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ ≤ 1/6 := by
    have hbase : (2 * (π:ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos hpi0]
    have hre : (-(1 - z)).re = z.re - 1 := by
      simp [Complex.sub_re]
    rw [hre]
    have hexple : z.re - 1 ≤ -1 := by linarith
    have h6pi : (6:ℝ) ≤ 2 * π := by nlinarith [Real.pi_gt_three]
    calc (2*π) ^ (z.re - 1) ≤ (2*π) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hexple
      _ = 1/(2*π) := by
          rw [Real.rpow_neg_one]
          ring
      _ ≤ 1/6 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6pi
  have hΓ := norm_Gamma_one_sub_mul_sin_interp (0:ℝ) h1 h2.le
  have hζ : ‖riemannZeta (1 - z)‖ ≤ 1 + 1/(-z.re) := by
    have hre1 : (1:ℝ) < (1 - z).re := by
      simp only [Complex.sub_re, Complex.one_re]
      linarith
    have h := norm_zeta_le_of_one_lt_re hre1
    have hre2 : (1 - z).re - 1 = -z.re := by
      simp [Complex.sub_re, Complex.one_re]
    rwa [hre2] at h
  have hq0 : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) :=
    Real.rpow_nonneg (by linarith [abs_nonneg z.im]) _
  have hL0 : (0:ℝ) ≤ 1 + 1/(-z.re) := by
    have : (0:ℝ) < -z.re := by linarith
    positivity
  calc 2 * ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ *
      ‖Complex.Gamma (1 - z) * Complex.sin (↑π * (z + (0:ℝ)) / 2)‖ *
      ‖riemannZeta (1 - z)‖
      ≤ 2 * (1/6) * (34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) * (1 + 1/(-z.re)) := by
        apply mul_le_mul _ hζ (norm_nonneg _) (by positivity)
        apply mul_le_mul _ hΓ (norm_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left h2pi (by norm_num)
    _ = (34/3) * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by ring
    _ ≤ 12 * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        apply mul_le_mul_of_nonneg_right _ hq0
        apply mul_le_mul_of_nonneg_right (by norm_num) hL0
end ZetaEdges
section ZetaConvexity
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_riemannZeta₀_le_convexity {s : ℂ}
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖riemannZeta₀ s‖
      ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3) := by
  set D : ℝ := |s.im| + 2 with hDdef
  set M : ℝ := |s.im| + 3 with hMdef
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; linarith
  have hD0 : (0:ℝ) < D := by linarith
  have hM3 : (3:ℝ) ≤ M := by rw [hMdef]; linarith
  have hM0 : (0:ℝ) < M := by linarith
  have hDM : D ≤ M := by rw [hDdef, hMdef]; linarith
  have hlogM1 : (1:ℝ) ≤ Real.log M := by
    rw [Real.le_log_iff_exp_le hM0]
    linarith [exp_one_le_three_m6]
  set L : ℝ := 1 + Real.log M with hLdef
  have hL2 : (2:ℝ) ≤ L := by rw [hLdef]; linarith
  have hL0 : (0:ℝ) < L := by linarith
  have h1L0 : (0:ℝ) < 1 + L := by linarith
  have hiL : (1:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hiL0 : (0:ℝ) < 1/L := by positivity
  have hlogD : Real.log D ≤ L := by
    have h := Real.log_le_log hD0 hDM
    rw [hLdef]
    linarith
  have hD3 : D ^ ((1:ℝ)/L) ≤ 3 := by
    rw [Real.rpow_def_of_pos hD0]
    calc Real.exp (Real.log D * (1/L)) ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          rw [mul_one_div, div_le_one hL0]
          exact hlogD
      _ ≤ 3 := exp_one_le_three_m6
  have hmaxE0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDmax0 : (0:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.rpow_nonneg hD0.le _
  have hDmax1 : (1:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := Real.one_le_rpow hD1 hmaxE0
  set σR : ℝ := 1 + 1/L with hσRdef
  have hσR1 : 1 < σR := by rw [hσRdef]; linarith
  have hσR32 : σR ≤ 3/2 := by rw [hσRdef]; linarith
  set σL : ℝ := -(1/L) with hσLdef
  have hσLhalf : -(1/2 : ℝ) ≤ σL := by rw [hσLdef]; linarith
  have hσL0 : σL < 0 := by rw [hσLdef]; linarith
  set W : ℝ := σR - σL with hWdef
  have hW : W = 1 + 2/L := by
    rw [hWdef, hσRdef, hσLdef]
    ring
  have hiL2 : (2:ℝ)/L ≤ 1 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hW1 : 1 ≤ W := by
    have h2L0 : (0:ℝ) < 2/L := div_pos two_pos hL0
    rw [hW]
    linarith
  have hW2 : W ≤ 2 := by rw [hW]; linarith
  have hW0 : (0:ℝ) < W := by linarith
  have h1L3logM : 1 + L ≤ 3 * Real.log M := by rw [hLdef]; linarith
  have hpole : ∀ z : ℂ, z.re ≠ 1 → riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hz
      rw [h, Complex.one_re]
    rw [riemannZeta_eq_inv_sub_add hz1]
    ring
  rcases le_or_gt s.re σR with hcase | hcase
  ·
    set b : ℝ := 117 * D ^ ((1:ℝ)/2) with hbdef
    have hDhalf1 : (1:ℝ) ≤ D ^ ((1:ℝ)/2) := Real.one_le_rpow hD1 (by norm_num)
    have hDhalf0 : (0:ℝ) < D ^ ((1:ℝ)/2) := by linarith
    have hb1 : (1:ℝ) ≤ b := by rw [hbdef]; nlinarith
    have hb0 : (0:ℝ) < b := by linarith
    set c : ℝ := Real.log b / W with hcdef
    have hc0 : (0:ℝ) ≤ c := div_nonneg (Real.log_nonneg hb1) hW0.le
    set K : ℂ → ℂ := fun z =>
      riemannZeta₀ z * Complex.exp ((z - s) ^ 2) *
        Complex.exp ((z - (σR : ℂ)) * (c : ℂ)) with hKdef
    have hnormK : ∀ z : ℂ, ‖K z‖ = ‖riemannZeta₀ z‖ *
        Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
        Real.exp ((z.re - σR) * c) := by
      intro z
      rw [hKdef]
      simp only []
      rw [norm_mul, norm_mul, norm_exp_sq_sub_m6, norm_exp_mul_ofReal_m6,
        Complex.sub_re, Complex.ofReal_re]
    have hright : ∀ z : ℂ, z.re = σR → ‖K z‖ ≤ 162 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz, sub_self, zero_mul, Real.exp_zero, mul_one]
      have hζ0z : ‖riemannZeta₀ z‖ ≤ 1 + 2*L := by
        rw [hpole z (by rw [hz]; linarith)]
        have hζz : ‖riemannZeta z‖ ≤ 1 + L := by
          have h := norm_zeta_le_of_one_lt_re (z := z) (by rw [hz]; exact hσR1)
          rw [hz, show σR - 1 = 1/L from by rw [hσRdef]; ring, one_div_one_div] at h
          exact h
        have hinv : ‖(z-1)⁻¹‖ ≤ L := by
          rw [norm_inv]
          have hre : (z-1).re = 1/L := by
            rw [Complex.sub_re, Complex.one_re, hz, hσRdef]
            ring
          have hn : 1/L ≤ ‖z-1‖ := by
            calc 1/L = (z-1).re := hre.symm
              _ ≤ |(z-1).re| := le_abs_self _
              _ ≤ ‖z-1‖ := Complex.abs_re_le_norm _
          have hn0 : (0:ℝ) < ‖z-1‖ := lt_of_lt_of_le hiL0 hn
          rw [inv_le_comm₀ hn0 hL0] at *
          · calc L⁻¹ = 1/L := (one_div L).symm
              _ ≤ ‖z-1‖ := hn
        calc ‖riemannZeta z - (z-1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖(z-1)⁻¹‖ := norm_sub_le _ _
          _ ≤ (1 + L) + L := add_le_add hζz hinv
          _ = 1 + 2*L := by ring
      have hgauss : Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m6
      calc ‖riemannZeta₀ z‖ * Real.exp ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ (1 + 2*L) * 81 := by
            apply mul_le_mul hζ0z hgauss (Real.exp_pos _).le
            linarith
        _ ≤ 162 * (1 + L) := by nlinarith
    have hcancel : 117 * D ^ ((1:ℝ)/2) * b⁻¹ = 1 := by
      rw [← hbdef]
      exact mul_inv_cancel₀ hb0.ne'
    have hleft : ∀ z : ℂ, z.re = σL → ‖K z‖ ≤ 162 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz]
      have hnorm2 : Real.exp ((σL - σR) * c) = b⁻¹ := by
        have h1 : (σL - σR) * c = -Real.log b := by
          rw [hcdef, show σL - σR = -W from by rw [hWdef]; ring]
          field_simp
        rw [h1, Real.exp_neg, Real.exp_log hb0]
      rw [hnorm2]
      have hζ0b : ‖riemannZeta₀ z‖
          ≤ 13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
        have hq1 : (1:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          apply Real.one_le_rpow (by linarith [abs_nonneg z.im])
          rw [hσLdef]
          linarith [hiL0]
        have hζz : ‖riemannZeta z‖ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          have h := norm_zeta_le_left_edge (z := z)
            (by rw [hz]; exact hσLhalf) (by rw [hz]; exact hσL0)
          rw [hz, show 1 + 1/(-σL) = 1 + L from by
            rw [hσLdef, neg_neg, one_div_one_div, hLdef]] at h
          exact h
        have hinv : ‖(z-1)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have hre : (z-1).re = σL - 1 := by
            rw [Complex.sub_re, Complex.one_re, hz]
          have hn : (1:ℝ) ≤ ‖z-1‖ := by
            calc (1:ℝ) ≤ 1 - σL := by linarith
              _ = |(z-1).re| := by
                  rw [hre, abs_of_nonpos (by linarith)]
                  ring
              _ ≤ ‖z-1‖ := Complex.abs_re_le_norm _
          exact inv_le_one_of_one_le₀ hn
        have hζ0z : ‖riemannZeta₀ z‖ ≤ 13 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          rw [hpole z (by rw [hz]; linarith)]
          calc ‖riemannZeta z - (z-1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖(z-1)⁻¹‖ := norm_sub_le _ _
            _ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) + 1 := add_le_add hζz hinv
            _ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
                + (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
                nlinarith [hq1, h1L0]
            _ = 13 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by ring
        have hE : (1:ℝ)/2 - σL = 1/2 + 1/L := by rw [hσLdef]; ring
        have hbase : (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
            ≤ D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
          have hstep1 : 2 + |z.im| ≤ D * (1 + |z.im - s.im|) := by
            calc 2 + |z.im| ≤ (2 + |s.im|) * (1 + |z.im - s.im|) := two_add_abs_le_m6 z.im s.im
              _ = D * (1 + |z.im - s.im|) := by rw [hDdef]; ring
          have hexp0 : (0:ℝ) ≤ (1:ℝ)/2 - σL := by rw [hE]; positivity
          have hexple : (1:ℝ)/2 - σL ≤ 1 := by rw [hE]; linarith
          calc (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
              ≤ (D * (1 + |z.im - s.im|)) ^ ((1:ℝ)/2 - σL) :=
                Real.rpow_le_rpow (by positivity) hstep1 hexp0
            _ = D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL) :=
                Real.mul_rpow hD0.le (by positivity)
            _ ≤ D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) := by
                have h1v : (1:ℝ) ≤ 1 + |z.im - s.im| := by
                  linarith [abs_nonneg (z.im - s.im)]
                have h2v : (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL)
                    ≤ (1 + |z.im - s.im|) ^ (1:ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le h1v hexple
                rw [Real.rpow_one] at h2v
                exact mul_le_mul_of_nonneg_left h2v (Real.rpow_nonneg hD0.le _)
            _ = D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
                rw [hE, Real.rpow_add hD0]
        calc ‖riemannZeta₀ z‖
            ≤ 13 * (1 + L) * ((2 + |z.im|) ^ ((1:ℝ)/2 - σL)) := hζ0z
          _ ≤ 13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
              apply mul_le_mul_of_nonneg_left hbase
              nlinarith
      have hgauss : Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ 81 * Real.exp (-(z.im - s.im) ^ 2) := by
        rw [show (σL - s.re) ^ 2 - (z.im - s.im) ^ 2
            = (σL - s.re) ^ 2 + -(z.im - s.im) ^ 2 from by ring, Real.exp_add]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        calc Real.exp ((σL - s.re) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith
          _ ≤ 81 := exp_four_le_m6
      have hA0 : (0:ℝ) ≤ 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) := by
        nlinarith
      calc ‖riemannZeta₀ z‖ *
          Real.exp ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2) * b⁻¹
          ≤ (13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|))) *
              (81 * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul hζ0b hgauss (Real.exp_pos _).le
            have h0a : (0:ℝ) ≤ D ^ ((1:ℝ)/L) := Real.rpow_nonneg hD0.le _
            have h0b : (0:ℝ) ≤ 1 + |z.im - s.im| := by
              linarith [abs_nonneg (z.im - s.im)]
            nlinarith [hDhalf0.le, mul_nonneg (mul_nonneg hDhalf0.le h0a) h0b]
        _ = 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * (D ^ ((1:ℝ)/L)) *
              ((1 + |z.im - s.im|) * Real.exp (-(z.im - s.im) ^ 2)) * b⁻¹ := by ring
        _ ≤ 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * 3 * 3 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD3 hA0)
              (one_add_abs_mul_exp_neg_sq_le_m6 _) (by positivity)
            nlinarith
        _ = 81 * (1 + L) * (117 * D ^ ((1:ℝ)/2) * b⁻¹) := by ring
        _ = 81 * (1 + L) := by rw [hcancel, mul_one]
        _ ≤ 162 * (1 + L) := by nlinarith
    have hgrowth : ∀ z ∈ Complex.re ⁻¹' (Set.Ioo σL σR),
        ‖K z‖ ≤ (81 : ℝ) * (4 + |z.im|) ^ 3 := by
      intro z hz
      have hz1 : σL < z.re := hz.1
      have hz2 : z.re < σR := hz.2
      rw [hnormK z]
      have hζ0z : ‖riemannZeta₀ z‖ ≤ (4 + |z.im|) ^ 3 := by
        have h := norm_riemannZeta₀_le (z := z) (by linarith)
        have hz3 : ‖z‖ ≤ 4 + |z.im| := by
          have h1 := Complex.norm_le_abs_re_add_abs_im z
          have h2 : |z.re| ≤ 2 := by
            rw [abs_le]
            constructor <;> linarith
          linarith
        have hz4 : ‖z+1‖ ≤ 4 + |z.im| := by
          have h1 := Complex.norm_le_abs_re_add_abs_im (z+1)
          have h2 : |(z+1).re| ≤ 3 := by
            rw [Complex.add_re, Complex.one_re, abs_le]
            constructor <;> linarith
          have h3 : (z+1).im = z.im := by
            rw [Complex.add_im, Complex.one_im, add_zero]
          rw [h3] at h1
          linarith
        have h4u : (0:ℝ) < 4 + |z.im| := by positivity
        have hsq : ‖z‖ * ‖z+1‖ ≤ (4 + |z.im|)^2 := by
          calc ‖z‖ * ‖z+1‖ ≤ (4 + |z.im|) * (4 + |z.im|) :=
                mul_le_mul hz3 hz4 (norm_nonneg _) h4u.le
            _ = (4 + |z.im|)^2 := (sq _).symm
        have hcube : (4 + |z.im|)^2 ≤ (4 + |z.im|)^3 := by
          have h1 : (1:ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
          calc (4 + |z.im|)^2 = (4 + |z.im|)^2 * 1 := (mul_one _).symm
            _ ≤ (4 + |z.im|)^2 * (4 + |z.im|) := by nlinarith
            _ = (4 + |z.im|)^3 := by ring
        calc ‖riemannZeta₀ z‖ ≤ 1/2 + ‖z‖ * ‖z+1‖ / 4 := h
          _ ≤ 1/2 + (4 + |z.im|)^2 / 4 := by linarith
          _ ≤ (4 + |z.im|)^2 := by nlinarith [sq_nonneg (4 + |z.im|), h4u]
          _ ≤ (4 + |z.im|)^3 := hcube
      have hgauss : Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ Real.exp 4 := by
              apply Real.exp_le_exp.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m6
      have hnorm1 : Real.exp ((z.re - σR) * c) ≤ 1 := by
        rw [show (1:ℝ) = Real.exp 0 from Real.exp_zero.symm]
        apply Real.exp_le_exp.mpr
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hc0⟩)
      calc ‖riemannZeta₀ z‖ *
          Real.exp ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) *
          Real.exp ((z.re - σR) * c)
          ≤ ((4 + |z.im|) ^ 3) * 81 * 1 := by
            apply mul_le_mul _ hnorm1 (Real.exp_pos _).le (by positivity)
            exact mul_le_mul hζ0z hgauss (Real.exp_pos _).le (by positivity)
        _ = 81 * (4 + |z.im|) ^ 3 := by ring
    have main : ‖K s‖ ≤ 162 * (1 + L) := by
      apply PhragmenLindelof.vertical_strip (a := σL) (b := σR) (C := 162 * (1 + L))
      · have hKd : Differentiable ℂ K := by
          apply Differentiable.mul
          · apply Differentiable.mul
            · exact differentiable_riemannZeta₀
            · apply Complex.differentiable_exp.comp
              fun_prop
          · apply Complex.differentiable_exp.comp
            fun_prop
        exact hKd.diffContOnCl
      · refine ⟨1, ?_, Real.log 81 + 12, ?_⟩
        · rw [← hWdef, lt_div_iff₀ hW0]
          nlinarith [Real.pi_gt_three]
        · simpa only [one_mul] using isBigO_double_exp_m6 (by norm_num : (1:ℝ) ≤ 81) hgrowth
      · exact hleft
      · exact hright
      · linarith
      · exact hcase
    have hKs : ‖K s‖ = ‖riemannZeta₀ s‖ * Real.exp ((s.re - σR) * c) := by
      rw [hnormK s, show (s.re - s.re) ^ 2 - (s.im - s.im) ^ 2 = 0 from by ring,
        Real.exp_zero, mul_one]
    have hζ0s : ‖riemannZeta₀ s‖ = ‖K s‖ * Real.exp ((σR - s.re) * c) := by
      rw [hKs, mul_assoc, ← Real.exp_add,
        show (s.re - σR) * c + (σR - s.re) * c = 0 from by ring,
        Real.exp_zero, mul_one]
    set θ : ℝ := (σR - s.re) / W with hθdef
    have hθ0 : (0:ℝ) ≤ θ := div_nonneg (by linarith) hW0.le
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one hW0]
      linarith
    have hbθ : Real.exp ((σR - s.re) * c) = b ^ θ := by
      rw [Real.rpow_def_of_pos hb0]
      congr 1
      rw [hcdef, hθdef]
      ring
    have hθhalf : θ/2 ≤ max ((1 - s.re)/2) 0 + 1/L := by
      have hexpand : θ/2 = (σR - s.re) / (W * 2) := by
        rw [hθdef, div_div]
      rcases le_total s.re 1 with hσle | hσge
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ (1 - s.re)/2), hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [mul_nonneg hiL0.le (by linarith : (0:ℝ) ≤ 1 - s.re),
          sq_nonneg (1/L)]
      · rw [max_eq_right (by linarith : (1 - s.re)/2 ≤ 0), zero_add, hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [sq_nonneg (1/L)]
    have hbθle : b ^ θ ≤ 351 * D ^ (max ((1 - s.re)/2) 0) := by
      have h117 : (117:ℝ) ^ θ ≤ 117 := by
        calc (117:ℝ) ^ θ ≤ (117:ℝ) ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ1
          _ = 117 := Real.rpow_one _
      have hsplit : b ^ θ = 117 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := by
        rw [hbdef, Real.mul_rpow (by norm_num) (Real.rpow_nonneg hD0.le _)]
      have hDθ : (D ^ ((1:ℝ)/2)) ^ θ = D ^ (θ/2) := by
        rw [← Real.rpow_mul hD0.le]
        congr 1
        ring
      calc b ^ θ = 117 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := hsplit
        _ ≤ 117 * D ^ (θ/2) := by
            rw [hDθ]
            exact mul_le_mul_of_nonneg_right h117 (Real.rpow_nonneg hD0.le _)
        _ ≤ 117 * D ^ (max ((1 - s.re)/2) 0 + 1/L) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact Real.rpow_le_rpow_of_exponent_le hD1 hθhalf
        _ = 117 * (D ^ (max ((1 - s.re)/2) 0) * D ^ ((1:ℝ)/L)) := by
            rw [Real.rpow_add hD0]
        _ ≤ 117 * (D ^ (max ((1 - s.re)/2) 0) * 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hD3 hDmax0
        _ = 351 * D ^ (max ((1 - s.re)/2) 0) := by ring
    calc ‖riemannZeta₀ s‖
        = ‖K s‖ * Real.exp ((σR - s.re) * c) := hζ0s
      _ ≤ (162 * (1 + L)) * (351 * D ^ (max ((1 - s.re)/2) 0)) := by
          apply mul_le_mul main _ (Real.exp_pos _).le (by positivity)
          rw [hbθ]
          exact hbθle
      _ = 56862 * (1 + L) * D ^ (max ((1 - s.re)/2) 0) := by ring
      _ ≤ 56862 * (3 * Real.log M) * D ^ (max ((1 - s.re)/2) 0) := by
          apply mul_le_mul_of_nonneg_right _ hDmax0
          apply mul_le_mul_of_nonneg_left h1L3logM (by norm_num)
      _ = 170586 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
      _ ≤ 200000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by
          nlinarith [mul_nonneg hDmax0 (by linarith : (0:ℝ) ≤ Real.log M)]
  ·
    have hσgt1 : 1 < s.re := lt_trans hσR1 hcase
    have hζ0s : ‖riemannZeta₀ s‖ ≤ 1 + 2*L := by
      rw [hpole s (by linarith)]
      have hζs : ‖riemannZeta s‖ ≤ 1 + L := by
        have h := norm_zeta_le_of_one_lt_re hσgt1
        have h2 : 1/(s.re - 1) ≤ L := by
          rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re - 1)]
          have h3 : 1/L ≤ s.re - 1 := by
            have h4 : σR - 1 = 1/L := by rw [hσRdef]; ring
            linarith
          calc (1:ℝ) = L * (1/L) := by field_simp
            _ ≤ L * (s.re - 1) := mul_le_mul_of_nonneg_left h3 hL0.le
        linarith
      have hinv : ‖(s-1)⁻¹‖ ≤ L := by
        rw [norm_inv]
        have hre : 1/L ≤ (s-1).re := by
          rw [Complex.sub_re, Complex.one_re]
          have h4 : σR - 1 = 1/L := by rw [hσRdef]; ring
          linarith
        have hn : 1/L ≤ ‖s-1‖ := by
          calc 1/L ≤ (s-1).re := hre
            _ ≤ |(s-1).re| := le_abs_self _
            _ ≤ ‖s-1‖ := Complex.abs_re_le_norm _
        have hn0 : (0:ℝ) < ‖s-1‖ := lt_of_lt_of_le hiL0 hn
        rw [inv_le_comm₀ hn0 hL0]
        calc L⁻¹ = 1/L := (one_div L).symm
          _ ≤ ‖s-1‖ := hn
      calc ‖riemannZeta s - (s-1)⁻¹‖ ≤ ‖riemannZeta s‖ + ‖(s-1)⁻¹‖ := norm_sub_le _ _
        _ ≤ (1 + L) + L := add_le_add hζs hinv
        _ = 1 + 2*L := by ring
    have hlogm0 : (0:ℝ) ≤ Real.log M := by linarith
    calc ‖riemannZeta₀ s‖ ≤ 1 + 2*L := hζ0s
      _ ≤ 6 * Real.log M := by rw [hLdef]; linarith
      _ ≤ 200000 * (D ^ (max ((1 - s.re)/2) 0) * Real.log M) := by nlinarith
      _ = 200000 * D ^ (max ((1 - s.re)/2) 0) * Real.log M := by ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_riemannZeta_le_convexity {s : ℂ} (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖riemannZeta s‖
      ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
        + 200000 / ‖s - 1‖ := by
  rcases eq_or_ne s 1 with rfl | hs1
  ·
    have hLHS : ‖riemannZeta 1‖ ≤ 8 := by
      have hlogC : Complex.log (4 * (π:ℂ)) = ((Real.log (4*π) : ℝ) : ℂ) := by
        rw [show (4 * (π:ℂ)) = ((4*π : ℝ) : ℂ) from by push_cast; ring]
        exact (Complex.ofReal_log (by positivity)).symm
      rw [riemannZeta_one, hlogC, ← Complex.ofReal_sub, norm_div, Complex.norm_real,
        Real.norm_eq_abs]
      have hγu : Real.eulerMascheroniConstant < 2/3 :=
        Real.eulerMascheroniConstant_lt_two_thirds
      have hγl : (1:ℝ)/2 < Real.eulerMascheroniConstant :=
        Real.one_half_lt_eulerMascheroniConstant
      have hπ4 : π ≤ 4 := Real.pi_le_four
      have hπ3 : 3 < π := Real.pi_gt_three
      have hl0 : (0:ℝ) ≤ Real.log (4*π) := Real.log_nonneg (by nlinarith)
      have hlu : Real.log (4*π) ≤ 15 := by
        have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4*π by positivity)
        nlinarith
      have habs8 : |Real.eulerMascheroniConstant - Real.log (4*π)| ≤ 16 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith
    have hRHS : (8:ℝ) ≤ 200000 * (|(1:ℂ).im| + 2) ^ (max ((1 - (1:ℂ).re)/2) 0)
        * Real.log (|(1:ℂ).im| + 3) + 200000 / ‖(1:ℂ) - 1‖ := by
      simp only [Complex.one_im, Complex.one_re, abs_zero, zero_add]
      have hmax : max ((1 - (1:ℝ))/2) 0 = 0 := by norm_num
      rw [hmax, Real.rpow_zero, sub_self, norm_zero, div_zero, add_zero, mul_one]
      have hlog : (1:ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        linarith [exp_one_le_three_m6]
      linarith
    linarith [hLHS, hRHS]
  ·
    have hd := norm_riemannZeta₀_le_convexity hσ1 hσ2
    have hs10 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hn0 : (0:ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hs10
    calc ‖riemannZeta s‖ = ‖(s-1)⁻¹ + riemannZeta₀ s‖ := by
          rw [← riemannZeta_eq_inv_sub_add hs1]
      _ ≤ ‖(s-1)⁻¹‖ + ‖riemannZeta₀ s‖ := norm_add_le _ _
      _ = 1/‖s-1‖ + ‖riemannZeta₀ s‖ := by rw [norm_inv, one_div]
      _ ≤ 200000/‖s-1‖ + 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0)
            * Real.log (|s.im| + 3) := by
          apply add_le_add _ hd
          gcongr
          norm_num
      _ = 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
            + 200000 / ‖s-1‖ := by ring
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunctionTrivChar_le_convexity {s : ℂ} (hs : s ≠ 1)
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s‖
      ≤ 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hfac := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs
  have hLerw : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s
      = (∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))) * riemannZeta s := hfac
  rw [hLerw, norm_mul]
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
    have hcongr : (∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s)))
        = ∏ p ∈ N.primeFactors, (1 - (1:ℂ) * (p:ℂ) ^ (-s)) := by
      apply Finset.prod_congr rfl
      intro p _
      rw [one_mul]
    rw [hcongr]
    apply norm_prod_euler_factors_le (by linarith : (0:ℝ) ≤ s.re)
    intro p _
    rw [norm_one]
  have hmax0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDle : (|s.im| + 2) ^ (max ((1 - s.re)/2) 0)
      ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := by
    apply Real.rpow_le_rpow (by linarith) _ hmax0
    nlinarith
  have hlogle : Real.log (|s.im| + 3) ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := by
    apply Real.log_le_log (by linarith)
    nlinarith
  have hlog0 : (0:ℝ) ≤ Real.log (|s.im| + 3) := by
    apply Real.log_nonneg
    linarith
  have hDpow0 : (0:ℝ) ≤ (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) :=
    Real.rpow_nonneg (by linarith) _
  have hζ : ‖riemannZeta s‖
      ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
    have h := norm_riemannZeta_le_convexity hσ1 hσ2
    have hmono : 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
        ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3))) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul hDle hlogle hlog0 (Real.rpow_nonneg (by nlinarith) _)
    have hpole : (200000:ℝ) / ‖s - 1‖ = 200000 * (1 / ‖s - 1‖) := by ring
    calc ‖riemannZeta s‖
        ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * Real.log (|s.im| + 3)
          + 200000 / ‖s - 1‖ := h
      _ ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3))) + 200000 * (1 / ‖s - 1‖) := by
          rw [← hpole]
          exact add_le_add hmono le_rfl
      _ = 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by ring
  have hRHS0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
      * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖ := by
    apply add_nonneg
    · exact mul_nonneg (Real.rpow_nonneg (by nlinarith) _) (hlog0.trans hlogle)
    · positivity
  calc ‖∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))‖ * ‖riemannZeta s‖
      ≤ (2 ^ N.primeFactors.card : ℝ) *
          (200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)) := by
        apply mul_le_mul hprod hζ (norm_nonneg _) (by positivity)
    _ = 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunction_le_convexity_all (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · exact norm_LFunctionTrivChar_le_convexity
      (h.resolve_left (fun h' => h' rfl)) hσ1 hσ2
  · have hnp := norm_LFunction_le_convexity_nonprincipal hχ hσ1 hσ2
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
    have hpow0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) :=
      Real.rpow_nonneg (by nlinarith) _
    have hlog0 : (0:ℝ) ≤ Real.log ((N:ℝ) * (|s.im| + 3)) := by
      apply Real.log_nonneg
      nlinarith
    have hpole0 : (0:ℝ) ≤ 1 / ‖s - 1‖ := by positivity
    have h2ω : (0:ℝ) ≤ (2:ℝ) ^ N.primeFactors.card := by positivity
    calc ‖DirichletCharacter.LFunction χ s‖
        ≤ 100000 * 2 ^ N.primeFactors.card
            * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * Real.log ((N:ℝ) * (|s.im| + 3)) := hnp
      _ ≤ 200000 * 2 ^ N.primeFactors.card *
            (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
                * Real.log ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
          nlinarith [mul_nonneg (mul_nonneg h2ω hpow0) hlog0,
            mul_nonneg h2ω hpole0]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
open Detector
noncomputable def ectrInt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (c u : ℝ) : ℂ :=
  Complex.Gamma ((c : ℂ) + (u : ℂ) * Complex.I)
    * (X : ℂ) ^ ((c : ℂ) + (u : ℂ) * Complex.I)
    * DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))
    * Mr χ z1 z2 r (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))
irreducible_def Ctau : ℝ := (2 : ℝ) ^ (2 ^ 800 : ℕ)
lemma one_le_Ctau : 1 ≤ Ctau := by rw [Ctau_def]; exact one_le_pow₀ (by norm_num)
lemma Ctau_pos : 0 < Ctau := by linarith [one_le_Ctau]
lemma two_pow_card_primeFactors_le_Ctau_mul {N : ℕ} [NeZero N] {D : ℝ}
    (hND : (N : ℝ) ≤ D) :
    (2 : ℝ) ^ N.primeFactors.card ≤ Ctau * D ^ (1/800 : ℝ) := by
  refine (two_pow_card_primeFactors_le_rpow (NeZero.ne N)).trans ?_
  rw [← Ctau_def]
  refine mul_le_mul_of_nonneg_left ?_ Ctau_pos.le
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hND (by norm_num)
end DetectionShift
end Carmichael
end
section
namespace Carmichael.LoggedDetector
open Real
noncomputable def Ypar (D : ℝ) : ℝ := D ^ (151/100 : ℝ)
noncomputable def EctrHalf {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (D Y : ℝ) (ρ : ℂ) : ℂ :=
  (((1 / (2 * π) : ℝ)) : ℂ) *
    ∫ u : ℝ, DetectionShift.ectrInt χ D (2 * D) Y 1 ρ (1/2 - ρ.re) u
end Carmichael.LoggedDetector
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace LoggedDetector
open Detector DetectionShift
lemma tOf_one_right (δ : ℕ) : tOf δ 1 = 1 := by
  simp [tOf]
lemma eulerT_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    eulerT χ s 1 = 1 := by
  simp [eulerT]
lemma Mr_one_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ) (s : ℂ) :
    Mr χ z1 z2 1 s
      = ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊, ((bvLam z1 z2 δ : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s) := by
  unfold Mr
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Nat.gcd_one_left, fmp_one, mul_one, tOf_one_right, eulerT_one, mul_one]
end LoggedDetector
end Carmichael
end
section
namespace Carmichael
namespace MeanValue
open Complex MeasureTheory Finset intervalIntegral Filter
open scoped Real ComplexConjugate FourierTransform Classical
noncomputable def tri (β x : ℝ) : ℝ := max 0 (1 - |x| / β)
noncomputable def fejer (β : ℝ) : ℝ → ℝ := fun t =>
  if t = 0 then β else Real.sin (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2)
lemma tri_nonneg (β x : ℝ) : 0 ≤ tri β x := le_max_left _ _
lemma tri_le_one {β : ℝ} (hβ : 0 < β) (x : ℝ) : tri β x ≤ 1 := by
  have h : 0 ≤ |x| / β := div_nonneg (abs_nonneg x) hβ.le
  exact max_le zero_le_one (by linarith)
lemma tri_eq_zero {β x : ℝ} (hβ : 0 < β) (h : β ≤ |x|) : tri β x = 0 := by
  have h1 : (1 : ℝ) ≤ |x| / β := (one_le_div hβ).2 h
  exact max_eq_left (by linarith)
lemma tri_neg (β x : ℝ) : tri β (-x) = tri β x := by simp [tri]
lemma continuous_tri (β : ℝ) : Continuous (tri β) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const β))
lemma hasCompactSupport_triC {β : ℝ} (hβ : 0 < β) :
    HasCompactSupport fun x => ((tri β x : ℝ) : ℂ) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := -β) (b := β)) fun x hx => ?_
  rcases le_or_gt β |x| with h | h
  · rw [tri_eq_zero hβ h, Complex.ofReal_zero]
  · exact absurd (Set.mem_Icc.2 ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩) hx
lemma integrable_triC {β : ℝ} (hβ : 0 < β) : Integrable fun x => ((tri β x : ℝ) : ℂ) :=
  (Complex.continuous_ofReal.comp (continuous_tri β)).integrable_of_hasCompactSupport
    (hasCompactSupport_triC hβ)
lemma fejer_nonneg {β : ℝ} (hβ : 0 < β) (t : ℝ) : 0 ≤ fejer β t := by
  unfold fejer
  split_ifs with h
  · exact hβ.le
  · exact div_nonneg (sq_nonneg _) (by positivity)
lemma fejer_le {β : ℝ} (hβ : 0 < β) (t : ℝ) : fejer β t ≤ β := by
  unfold fejer
  split_ifs with h
  · exact le_rfl
  · have ht2 : (0 : ℝ) < t ^ 2 := pow_two_pos_of_ne_zero h
    have hden : (0 : ℝ) < π ^ 2 * β * t ^ 2 :=
      mul_pos (mul_pos (by positivity) hβ) ht2
    have h1 : Real.sin (π * β * t) ^ 2 ≤ (π * β * t) ^ 2 := by
      rw [← sq_abs (Real.sin (π * β * t)), ← sq_abs (π * β * t)]
      exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
    calc Real.sin (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2)
        ≤ (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2) := by gcongr
      _ = β := by field_simp
lemma fejer_measurable (β : ℝ) : Measurable (fejer β) := by
  unfold fejer
  refine Measurable.ite ?_ measurable_const ?_
  · simp only [Set.ofPred_eq_eq_singleton]
    exact measurableSet_singleton (0 : ℝ)
  · fun_prop
lemma fejer_integrable {β : ℝ} (hβ : 0 < β) : Integrable (fejer β) := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (β + 1 / (π ^ 2 * β)))
    (fejer_measurable β).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg hβ t)]
  have h1t : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have key : fejer β t * (1 + t ^ 2) ≤ β + 1 / (π ^ 2 * β) := by
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 : (0 : ℝ) < 1 / (π ^ 2 * β) := by positivity
      have hf0 : fejer β 0 = β := if_pos rfl
      rw [hf0]
      nlinarith
    · have h2 : fejer β t ≤ β := fejer_le hβ t
      have h3 : fejer β t * t ^ 2 ≤ 1 / (π ^ 2 * β) := by
        unfold fejer
        rw [if_neg ht]
        have ht2 : (0 : ℝ) < t ^ 2 := pow_two_pos_of_ne_zero ht
        have heq : Real.sin (π * β * t) ^ 2 / (π ^ 2 * β * t ^ 2) * t ^ 2
            = Real.sin (π * β * t) ^ 2 / (π ^ 2 * β) := by
          field_simp
        rw [heq]
        gcongr
        exact Real.sin_sq_le_one _
      calc fejer β t * (1 + t ^ 2) = fejer β t + fejer β t * t ^ 2 := by ring
        _ ≤ β + 1 / (π ^ 2 * β) := add_le_add h2 h3
  calc fejer β t = fejer β t * (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by field_simp
    _ ≤ (β + 1 / (π ^ 2 * β)) * (1 + t ^ 2)⁻¹ := by
        exact mul_le_mul_of_nonneg_right key (by positivity)
lemma fejer_lower {β : ℝ} (hβ : 0 < β) {t : ℝ} (ht : |t| ≤ 1 / (4 * β)) :
    3 / 4 * β ≤ fejer β t := by
  unfold fejer
  split_ifs with h
  · linarith
  · set u := π * β * t with hu
    have hu0 : u ≠ 0 := mul_ne_zero (mul_ne_zero Real.pi_ne_zero hβ.ne') h
    have huabs : |u| ≤ π / 4 := by
      rw [hu, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hβ]
      calc π * β * |t| ≤ π * β * (1 / (4 * β)) := by
            exact mul_le_mul_of_nonneg_left ht (by positivity)
        _ = π / 4 := by field_simp
    have hv0 : 0 < |u| := abs_pos.2 hu0
    have hsin := Real.sin_gt_sub_cube hv0
    have hpi : π < 3.15 := Real.pi_lt_d2
    have hπ0 : 0 < π := Real.pi_pos
    have hlow : 0 < 1 - |u| ^ 2 / 6 := by nlinarith
    have hbase : 0 ≤ |u| * (1 - |u| ^ 2 / 6) := mul_nonneg hv0.le hlow.le
    have hs1 : |u| * (1 - |u| ^ 2 / 6) ≤ Real.sin |u| := by nlinarith
    have hs2 : (|u| * (1 - |u| ^ 2 / 6)) ^ 2 ≤ Real.sin |u| ^ 2 := by
      exact pow_le_pow_left₀ hbase hs1 2
    have hsq : Real.sin u ^ 2 = Real.sin |u| ^ 2 := by
      rcases abs_choice u with h' | h'
      · rw [h']
      · rw [h', Real.sin_neg]; ring
    have hden : π ^ 2 * β * t ^ 2 = u ^ 2 / β := by
      rw [hu]; field_simp
    rw [hden, hsq]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < u ^ 2 / β)]
    have hueq : |u| ^ 2 = u ^ 2 := sq_abs u
    have hs_le : |u| ^ 2 ≤ 0.63 := by nlinarith [huabs, hpi, abs_nonneg u]
    have hbr : 0 ≤ 1 / 4 - |u| ^ 2 / 3 + (|u| ^ 2) ^ 2 / 36 := by
      nlinarith [hs_le, sq_nonneg (|u| ^ 2)]
    have hkey2 : 3 / 4 * |u| ^ 2 ≤ (|u| * (1 - |u| ^ 2 / 6)) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg (|u| : ℝ)) hbr]
    have hfin : 3 / 4 * u ^ 2 ≤ Real.sin |u| ^ 2 := by nlinarith [hkey2, hs2]
    calc 3 / 4 * β * (u ^ 2 / β) = 3 / 4 * u ^ 2 := by field_simp
      _ ≤ Real.sin |u| ^ 2 := hfin
lemma tri_cos_integral {β : ℝ} (hβ : 0 < β) (c : ℝ) :
    (∫ x in (0 : ℝ)..β, (1 - x / β) * (2 * Real.cos (c * x)))
      = if c = 0 then β else 2 * (1 - Real.cos (c * β)) / (c ^ 2 * β) := by
  split_ifs with hc
  · subst hc
    simp only [zero_mul, Real.cos_zero, mul_one]
    have hF : ∀ x : ℝ, HasDerivAt (fun y : ℝ => 2 * y - y ^ 2 / β) ((1 - x / β) * 2) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / β) (2 * x / β) x := by
        have := (hasDerivAt_pow 2 x).div_const β
        simpa using this
      have h3 := h1.sub h2
      have h4 : (1 - x / β) * 2 = 2 - 2 * x / β := by ring
      rw [h4]
      exact h3
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (((continuous_const.sub (continuous_id.div_const β)).mul continuous_const).intervalIntegrable _ _)]
    field_simp
    ring
  · have hF : ∀ x : ℝ, HasDerivAt
        (fun y : ℝ => (1 - y / β) * (2 / c * Real.sin (c * y)) - 2 / (c ^ 2 * β) * Real.cos (c * y))
        ((1 - x / β) * (2 * Real.cos (c * x))) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => 1 - y / β) (-(1 / β)) x := by
        simpa using ((hasDerivAt_id x).div_const β).const_sub 1
      have hcx : HasDerivAt (fun y : ℝ => c * y) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      have h2 : HasDerivAt (fun y : ℝ => 2 / c * Real.sin (c * y)) (2 / c * (Real.cos (c * x) * c)) x :=
        hcx.sin.const_mul (2 / c)
      have h3 : HasDerivAt (fun y : ℝ => 2 / (c ^ 2 * β) * Real.cos (c * y))
          (2 / (c ^ 2 * β) * (-Real.sin (c * x) * c)) x :=
        hcx.cos.const_mul (2 / (c ^ 2 * β))
      have h4 := (h1.mul h2).sub h3
      have h5 : (1 - x / β) * (2 * Real.cos (c * x))
          = -(1 / β) * (2 / c * Real.sin (c * x))
              + (1 - x / β) * (2 / c * (Real.cos (c * x) * c))
            - 2 / (c ^ 2 * β) * (-Real.sin (c * x) * c) := by
        field_simp
        ring
      rw [h5]
      exact h4
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
      (((continuous_const.sub (continuous_id.div_const β)).mul
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _)]
    have hβ' : β ≠ 0 := hβ.ne'
    have hc' : c ≠ 0 := hc
    simp only [mul_zero, Real.sin_zero, Real.cos_zero]
    field_simp
    ring
lemma fourier_triC {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    𝓕 (fun x : ℝ => ((tri β x : ℝ) : ℂ)) t = ((fejer β t : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hzero : ∀ x : ℝ, x ∉ Set.Ioc (-β) β →
      Complex.exp ((-2 * π * x * t : ℝ) * Complex.I) * ((tri β x : ℝ) : ℂ) = 0 := by
    intro x hx
    rcases le_or_gt β |x| with h | h
    · rw [tri_eq_zero hβ h, Complex.ofReal_zero, mul_zero]
    · exact absurd (Set.mem_Ioc.2 ⟨(abs_lt.1 h).1, (abs_lt.1 h).2.le⟩) hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [← integral_of_le (by linarith : -β ≤ β)]
  have hGcont : Continuous fun v : ℝ =>
      Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ) := by
    refine Continuous.mul ?_ (Complex.continuous_ofReal.comp (continuous_tri β))
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (by fun_prop)).mul continuous_const)
  rw [← integral_add_adjacent_intervals (a := -β) (b := 0) (c := β)
    (hGcont.intervalIntegrable _ _) (hGcont.intervalIntegrable _ _)]
  have hneg : (∫ v in (-β)..(0 : ℝ),
      Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ))
      = ∫ v in (0 : ℝ)..β,
        Complex.exp ((-2 * π * (-v) * t : ℝ) * Complex.I) * ((tri β (-v) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_comp_neg
      (fun v => Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ))]
    norm_num
  have hGneg : Continuous fun v : ℝ =>
      Complex.exp ((-2 * π * -v * t : ℝ) * Complex.I) * ((tri β (-v) : ℝ) : ℂ) :=
    hGcont.comp continuous_neg
  rw [hneg, ← integral_add (hGneg.intervalIntegrable _ _) (hGcont.intervalIntegrable _ _)]
  have hcomb : Set.EqOn
      (fun v : ℝ => Complex.exp ((-2 * π * (-v) * t : ℝ) * Complex.I) * ((tri β (-v) : ℝ) : ℂ)
        + Complex.exp ((-2 * π * v * t : ℝ) * Complex.I) * ((tri β v : ℝ) : ℂ))
      (fun v : ℝ => ((tri β v * (2 * Real.cos (2 * π * t * v)) : ℝ) : ℂ))
      (Set.uIcc 0 β) := by
    intro v _
    simp only [tri_neg]
    have h2c : Complex.exp ((2 * π * t * v : ℝ) * Complex.I)
        + Complex.exp ((-(2 * π * t * v) : ℝ) * Complex.I)
        = ((2 * Real.cos (2 * π * t * v) : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.two_cos]
    have e1 : ((-2 * π * -v * t : ℝ) : ℂ) = ((2 * π * t * v : ℝ) : ℂ) := by
      push_cast; ring
    have e2 : ((-2 * π * v * t : ℝ) : ℂ) = ((-(2 * π * t * v) : ℝ) : ℂ) := by
      push_cast; ring
    rw [e1, e2, mul_comm _ ((tri β v : ℝ) : ℂ), mul_comm _ ((tri β v : ℝ) : ℂ), ← mul_add, h2c]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcomb, intervalIntegral.integral_ofReal,
    Complex.ofReal_inj]
  have hEq : Set.EqOn (fun x : ℝ => tri β x * (2 * Real.cos (2 * π * t * x)))
      (fun x : ℝ => (1 - x / β) * (2 * Real.cos ((2 * π * t) * x))) (Set.uIcc 0 β) := by
    intro x hx
    rw [Set.uIcc_of_le hβ.le] at hx
    have h1 : tri β x = 1 - x / β := by
      unfold tri
      rw [abs_of_nonneg hx.1]
      exact max_eq_right (by
        have : x / β ≤ 1 := (div_le_one hβ).2 hx.2
        linarith)
    simp only [h1]
  rw [intervalIntegral.integral_congr hEq, tri_cos_integral hβ (2 * π * t)]
  unfold fejer
  rcases eq_or_ne t 0 with rfl | ht
  · rw [if_pos (by ring), if_pos rfl]
  · have hne : 2 * π * t ≠ 0 :=
      mul_ne_zero (by positivity : (0 : ℝ) < 2 * π).ne' ht
    rw [if_neg hne, if_neg ht]
    have hcos : Real.cos (2 * π * t * β) = 1 - 2 * Real.sin (π * t * β) ^ 2 := by
      have h := Real.cos_two_mul_eq_one_sub (π * t * β)
      calc Real.cos (2 * π * t * β) = Real.cos (2 * (π * t * β)) := by ring_nf
        _ = 1 - 2 * Real.sin (π * t * β) ^ 2 := h
    rw [hcos]
    have hsin : Real.sin (π * β * t) = Real.sin (π * t * β) := by ring_nf
    rw [hsin]
    have hπ : π ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
lemma integral_fejer_mul_exp {β : ℝ} (hβ : 0 < β) (θ : ℝ) :
    (∫ t : ℝ, ((fejer β t : ℝ) : ℂ) * Complex.exp ((θ * t : ℝ) * Complex.I))
      = ((tri β (θ / (2 * π)) : ℝ) : ℂ) := by
  have hf : Integrable fun x : ℝ => ((tri β x : ℝ) : ℂ) := integrable_triC hβ
  have hFf : 𝓕 (fun x : ℝ => ((tri β x : ℝ) : ℂ)) = fun v : ℝ => ((fejer β v : ℝ) : ℂ) :=
    funext fun v => fourier_triC hβ v
  have hf2 : Integrable (𝓕 fun x : ℝ => ((tri β x : ℝ) : ℂ)) := by
    rw [hFf]; exact (fejer_integrable hβ).ofReal
  have hcont : ContinuousAt (fun x : ℝ => ((tri β x : ℝ) : ℂ)) (θ / (2 * π)) :=
    (Complex.continuous_ofReal.comp (continuous_tri β)).continuousAt
  have h3 := hf.fourierInv_fourier_eq hf2 hcont
  rw [Real.fourierInv_eq_fourier_neg, hFf, Real.fourier_real_eq_integral_exp_smul] at h3
  rw [← h3]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  have hreal : -2 * π * v * -(θ / (2 * π)) = θ * v := by
    field_simp
  simp only [smul_eq_mul]
  rw [hreal]
  exact mul_comm _ _
lemma exp_mul_conj_exp (x y t : ℝ) :
    Complex.exp ((x * t : ℝ) * Complex.I) * conj (Complex.exp ((y * t : ℝ) * Complex.I))
      = Complex.exp (((x - y) * t : ℝ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
lemma kernel_mvt {ι : Type*} (T : ℝ) (hT : 2 ≤ T) (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) :
    (∫ t in (-T)..T, ‖∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ 6 * T * (∑ i ∈ s, ∑ j ∈ s,
          c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hβ : (0 : ℝ) < 1 / (4 * T) := by positivity
  set S : ℝ → ℂ := fun t => ∑ i ∈ s, c i * Complex.exp ((lam i * t : ℝ) * Complex.I) with hS
  have hScont : Continuous S := by
    rw [hS]
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  set B : ℝ := ∑ i ∈ s, ‖c i‖ with hB
  have hSb : ∀ t, ‖S t‖ ≤ B := by
    intro t
    rw [hS, hB]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hKexp : ∀ θ : ℝ, Integrable fun t : ℝ =>
      ((fejer (1 / (4 * T)) t : ℝ) : ℂ) * Complex.exp ((θ * t : ℝ) * Complex.I) := by
    intro θ
    refine Integrable.mono' (fejer_integrable hβ) ?_ (Eventually.of_forall fun t => ?_)
    · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ ?_)
      · exact Complex.measurable_ofReal.comp (fejer_measurable _)
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
            continuous_const)).measurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (fejer_nonneg hβ t)]
  have hKu : Integrable fun t : ℝ => fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := by
    refine Integrable.mono' ((fejer_integrable hβ).const_mul (B ^ 2)) ?_
      (Eventually.of_forall fun t => ?_)
    · exact ((fejer_measurable _).mul ((hScont.norm.pow 2).measurable)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (fejer_nonneg hβ t) (by positivity))]
      have h1 : ‖S t‖ ^ 2 ≤ B ^ 2 := by
        have h2 := hSb t
        nlinarith [norm_nonneg (S t)]
      calc fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 ≤ fejer (1 / (4 * T)) t * B ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (fejer_nonneg hβ t)
        _ = B ^ 2 * fejer (1 / (4 * T)) t := by ring
  have hstep12 : (∫ t in (-T)..T, ‖S t‖ ^ 2)
      ≤ (16 * T / 3) * ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := by
    have hmono : (∫ t in (-T)..T, ‖S t‖ ^ 2)
        ≤ ∫ t in (-T)..T, (16 * T / 3) * (fejer (1 / (4 * T)) t * ‖S t‖ ^ 2) := by
      refine integral_mono_on (by linarith) ((hScont.norm.pow 2).intervalIntegrable _ _)
        (hKu.const_mul _).intervalIntegrable fun x hx => ?_
      have hxT : |x| ≤ 1 / (4 * (1 / (4 * T))) := by
        have h1 : |x| ≤ T := abs_le.2 ⟨hx.1, hx.2⟩
        have h2 : 1 / (4 * (1 / (4 * T))) = T := by field_simp
        linarith [h2 ▸ h1]
      have hlow := fejer_lower hβ hxT
      have h0 : (0 : ℝ) ≤ ‖S x‖ ^ 2 := by positivity
      have hone : (16 * T / 3) * (3 / 4 * (1 / (4 * T))) = 1 := by
        field_simp
        norm_num
      calc ‖S x‖ ^ 2 = ((16 * T / 3) * (3 / 4 * (1 / (4 * T)))) * ‖S x‖ ^ 2 := by
            rw [hone, one_mul]
        _ ≤ (16 * T / 3) * (fejer (1 / (4 * T)) x * ‖S x‖ ^ 2) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hlow h0) (by positivity)
    refine hmono.trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [integral_of_le (by linarith : -T ≤ T)]
    exact setIntegral_le_integral hKu
      (Eventually.of_forall fun t => mul_nonneg (fejer_nonneg hβ t) (by positivity))
  have hstep3 : (∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2)
      = (∑ i ∈ s, ∑ j ∈ s,
          c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re := by
    have hpt : ∀ t : ℝ, ((fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 : ℝ) : ℂ)
        = ∑ p ∈ s ×ˢ s, (c p.1 * conj (c p.2)) *
            (((fejer (1 / (4 * T)) t : ℝ) : ℂ) *
              Complex.exp (((lam p.1 - lam p.2) * t : ℝ) * Complex.I)) := by
      intro t
      have h1 : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * conj (S t) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [Complex.ofReal_mul, h1]
      conv_lhs => rw [hS]
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul]
      have h2 : (c p.1 * Complex.exp ((lam p.1 * t : ℝ) * Complex.I)) *
          (conj (c p.2) * conj (Complex.exp ((lam p.2 * t : ℝ) * Complex.I)))
          = (c p.1 * conj (c p.2)) *
            (Complex.exp ((lam p.1 * t : ℝ) * Complex.I) *
              conj (Complex.exp ((lam p.2 * t : ℝ) * Complex.I))) := by ring
      rw [h2, exp_mul_conj_exp]
      ring
    have hC : (∫ t : ℝ, ((fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 : ℝ) : ℂ))
        = ∑ i ∈ s, ∑ j ∈ s,
            c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ) := by
      calc (∫ t : ℝ, ((fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 : ℝ) : ℂ))
          = ∫ t : ℝ, ∑ p ∈ s ×ˢ s, (c p.1 * conj (c p.2)) *
              (((fejer (1 / (4 * T)) t : ℝ) : ℂ) *
                Complex.exp (((lam p.1 - lam p.2) * t : ℝ) * Complex.I)) :=
            integral_congr_ae (Eventually.of_forall hpt)
        _ = ∑ p ∈ s ×ˢ s, ∫ t : ℝ, (c p.1 * conj (c p.2)) *
              (((fejer (1 / (4 * T)) t : ℝ) : ℂ) *
                Complex.exp (((lam p.1 - lam p.2) * t : ℝ) * Complex.I)) :=
            integral_finsetSum _ fun p _ => (hKexp _).const_mul _
        _ = ∑ p ∈ s ×ˢ s, (c p.1 * conj (c p.2)) *
              ((tri (1 / (4 * T)) ((lam p.1 - lam p.2) / (2 * π)) : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [MeasureTheory.integral_const_mul, integral_fejer_mul_exp hβ]
        _ = ∑ i ∈ s, ∑ j ∈ s,
              c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ) :=
            Finset.sum_product' s s fun i j =>
              c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)
    have h4 := congrArg Complex.re hC
    rwa [integral_complex_ofReal] at h4
  have hnn : (0 : ℝ) ≤ ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 :=
    integral_nonneg fun t => mul_nonneg (fejer_nonneg hβ t) (by positivity)
  calc (∫ t in (-T)..T, ‖S t‖ ^ 2)
      ≤ (16 * T / 3) * ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := hstep12
    _ ≤ 6 * T * ∫ t : ℝ, fejer (1 / (4 * T)) t * ‖S t‖ ^ 2 := by nlinarith
    _ = 6 * T * (∑ i ∈ s, ∑ j ∈ s,
          c i * conj (c j) * ((tri (1 / (4 * T)) ((lam i - lam j) / (2 * π)) : ℝ) : ℂ)).re := by
        rw [hstep3]
lemma conj_char_eq_inv {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) {y : ZMod d}
    (hy : IsUnit y) : conj (χ y) = χ y⁻¹ := by
  have h1 : χ y * χ y⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit y hy, map_one]
  have hnorm : ‖χ y‖ = 1 := by
    have h2 := χ.unit_norm_eq_one hy.unit
    rwa [IsUnit.unit_spec] at h2
  rw [← Complex.inv_eq_conj hnorm]
  exact (eq_inv_of_mul_eq_one_right h1).symm
lemma sum_char_mul_conj {d : ℕ} [NeZero d] (x y : ZMod d) :
    (∑ χ : DirichletCharacter ℂ d, χ x * conj (χ y))
      = if x = y ∧ IsUnit y then ((d.totient : ℕ) : ℂ) else 0 := by
  by_cases hy : IsUnit y
  · have h1 : ∀ χ : DirichletCharacter ℂ d, χ x * conj (χ y) = χ y⁻¹ * χ x := fun χ => by
      rw [conj_char_eq_inv χ hy, mul_comm]
    rw [Finset.sum_congr rfl fun χ _ => h1 χ,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hy x]
    by_cases hxy : x = y
    · rw [if_pos hxy.symm, if_pos ⟨hxy, hy⟩]
    · rw [if_neg (fun h => hxy h.symm), if_neg (fun h => hxy h.1)]
  · rw [if_neg (fun h => hy h.2)]
    refine Finset.sum_eq_zero fun χ _ => ?_
    rw [MulChar.map_nonunit χ hy, map_zero, mul_zero]
lemma log_gap_lower {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((n : ℝ) - m) / n ≤ Real.log n - Real.log m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) / n by positivity)
  rw [Real.log_div hm0.ne' hn0.ne'] at h
  have h2 : (m : ℝ) / n - 1 = -(((n : ℝ) - m) / n) := by
    field_simp
    ring
  linarith [h, h2]
lemma window_abs_bound {m n N : ℕ} (T : ℝ) (hT : 2 ≤ T) (hm : 1 ≤ m) (hmN : m ≤ N)
    (hn : 1 ≤ n) (hnN : n ≤ N)
    (hlog : |Real.log n - Real.log m| < π / (2 * T)) : |(n : ℝ) - m| ≤ 2 * N / T := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hm.trans hmN
  have hN0 : (0 : ℝ) < N := by linarith
  have hπ : π / (2 * T) ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith [Real.pi_lt_four]
  rcases le_total m n with hmn | hnm
  · have h1 := log_gap_lower hm hmn
    have h2 : Real.log n - Real.log m < π / (2 * T) := lt_of_le_of_lt (le_abs_self _) hlog
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hm.trans hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have h3 : ((n : ℝ) - m) / N ≤ ((n : ℝ) - m) / n := by
      gcongr
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) - m)]
    have h4 : ((n : ℝ) - m) / N < 2 / T := lt_of_le_of_lt (h3.trans h1) (lt_of_lt_of_le h2 hπ)
    have h5 := (div_lt_iff₀ hN0).1 h4
    calc (n : ℝ) - m ≤ 2 / T * N := h5.le
      _ = 2 * N / T := by ring
  · have hlog' : |Real.log m - Real.log n| < π / (2 * T) := by rwa [abs_sub_comm]
    have h1 := log_gap_lower hn hnm
    have h2 : Real.log m - Real.log n < π / (2 * T) := lt_of_le_of_lt (le_abs_self _) hlog'
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.trans hnm
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have h3 : ((m : ℝ) - n) / N ≤ ((m : ℝ) - n) / m := by
      gcongr
    rw [abs_sub_comm, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ) - n)]
    have h4 : ((m : ℝ) - n) / N < 2 / T := lt_of_le_of_lt (h3.trans h1) (lt_of_lt_of_le h2 hπ)
    have h5 := (div_lt_iff₀ hN0).1 h4
    calc (m : ℝ) - n ≤ 2 / T * N := h5.le
      _ = 2 * N / T := by ring
lemma sum_window_le (d : ℕ) (hd : 0 < d) (T : ℝ) (hT : 2 ≤ T) (N m : ℕ)
    (hm : m ∈ Finset.Icc 1 N) :
    (∑ n ∈ Finset.Icc 1 N,
        if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
        then (1 : ℝ) else 0)
      ≤ 4 * N / (d * T) + 1 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.1 hm
  rw [Finset.sum_boole]
  set J : ℤ := ⌊2 * (N : ℝ) / (d * T)⌋ with hJdef
  have hJ0 : 0 ≤ J := by rw [hJdef]; exact Int.floor_nonneg.2 (by positivity)
  clear_value J
  have hfact : ∀ n ∈ Finset.Icc 1 N,
      ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T)) →
      (d : ℤ) ∣ (n : ℤ) - (m : ℤ) ∧ |(n : ℝ) - m| ≤ 2 * N / T := by
    intro n hn hcond
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
    constructor
    · have h1 : m ≡ n [MOD d] := (ZMod.natCast_eq_natCast_iff m n d).1 hcond.1
      exact h1.dvd
    · exact window_abs_bound T hT hm1 hmN hn1 hnN hcond.2
  have hstep : (((Finset.Icc 1 N).filter fun n : ℕ =>
      (m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T)).card)
      ≤ (Finset.Icc (-J) J).card := by
    refine Finset.card_le_card_of_injOn (fun n => ((n : ℤ) - (m : ℤ)) / (d : ℤ)) ?_ ?_
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn
      obtain ⟨hdvd, habs⟩ := hfact n hn.1 hn.2
      have hjd : ((n : ℤ) - (m : ℤ)) / (d : ℤ) * (d : ℤ) = (n : ℤ) - (m : ℤ) :=
        Int.ediv_mul_cancel hdvd
      have hcast2 : ((((n : ℤ) - (m : ℤ)) / (d : ℤ) : ℤ) : ℝ) * (d : ℝ) = (n : ℝ) - m := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) hjd
      have habs2 : |((((n : ℤ) - (m : ℤ)) / (d : ℤ) : ℤ) : ℝ)| * (d : ℝ) = |(n : ℝ) - m| := by
        rw [← abs_of_pos hd0, ← abs_mul, hcast2]
      have h6 : |((((n : ℤ) - (m : ℤ)) / (d : ℤ) : ℤ) : ℝ)| * (d : ℝ) ≤ 2 * N / T := by
        rw [habs2]; exact habs
      have h7 : |((((n : ℤ) - (m : ℤ)) / (d : ℤ) : ℤ) : ℝ)| ≤ 2 * N / (d * T) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < d * T)]
        have h8 := mul_le_mul_of_nonneg_right h6 hT0.le
        rw [div_mul_cancel₀ _ hT0.ne'] at h8
        nlinarith [h8]
      simp only [Finset.mem_coe, Finset.mem_Icc]
      constructor
      · rw [neg_le, hJdef]
        refine Int.le_floor.2 ?_
        calc ((-(((n : ℤ) - (m : ℤ)) / (d : ℤ)) : ℤ) : ℝ)
            = -((((n : ℤ) - (m : ℤ)) / (d : ℤ) : ℤ) : ℝ) := by push_cast; ring
          _ ≤ |((((n : ℤ) - (m : ℤ)) / (d : ℤ) : ℤ) : ℝ)| := neg_le_abs _
          _ ≤ 2 * N / (d * T) := h7
      · rw [hJdef]
        refine Int.le_floor.2 ?_
        exact (le_abs_self _).trans h7
    · intro n1 h1 n2 h2 heq
      simp only [Finset.mem_coe, Finset.mem_filter] at h1 h2
      have hdvd1 := (hfact n1 h1.1 h1.2).1
      have hdvd2 := (hfact n2 h2.1 h2.2).1
      have e1 := Int.ediv_mul_cancel hdvd1
      have e2 := Int.ediv_mul_cancel hdvd2
      have heq' : ((n1 : ℤ) - (m : ℤ)) / (d : ℤ) = ((n2 : ℤ) - (m : ℤ)) / (d : ℤ) := heq
      have h3 : (n1 : ℤ) - (m : ℤ) = (n2 : ℤ) - (m : ℤ) := by
        rw [← e1, ← e2, heq']
      have h4 : (n1 : ℤ) = (n2 : ℤ) := by omega
      exact_mod_cast h4
  have hcard : ((Finset.Icc (-J) J).card : ℝ) ≤ 4 * N / (d * T) + 1 := by
    have h1 : ((Finset.Icc (-J) J).card : ℤ) = 2 * J + 1 := by
      rw [Int.card_Icc_of_le (a := -J) (b := J) (by omega)]
      ring
    have h2 : (J : ℝ) ≤ 2 * N / (d * T) := by rw [hJdef]; exact Int.floor_le _
    have h3 : ((Finset.Icc (-J) J).card : ℝ) = 2 * (J : ℝ) + 1 := by exact_mod_cast h1
    have h4 : 2 * (2 * (N : ℝ) / (d * T)) = 4 * N / (d * T) := by ring
    rw [h3]
    linarith
  calc ((((Finset.Icc 1 N).filter fun n : ℕ =>
        (m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T)).card) : ℝ)
      ≤ ((Finset.Icc (-J) J).card : ℝ) := by exact_mod_cast hstep
    _ ≤ 4 * N / (d * T) + 1 := hcard
lemma term_bound (d : ℕ) [NeZero d] (T : ℝ) (hT : 2 ≤ T) (am an : ℂ) (m n : ℕ) :
    (am * conj an * ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ) *
        (if (m : ZMod d) = (n : ZMod d) ∧ IsUnit ((n : ZMod d))
          then ((d.totient : ℕ) : ℂ) else 0)).re
      ≤ (d.totient : ℝ) * ((‖am‖ ^ 2 + ‖an‖ ^ 2) / 2 *
          (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
            then (1 : ℝ) else 0)) := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hβ : (0 : ℝ) < 1 / (4 * T) := by positivity
  by_cases hq : ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
  · rw [if_pos hq, mul_one]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    have h1 : ‖((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _ _)]
      exact tri_le_one hβ _
    have h2 : ‖(if (m : ZMod d) = (n : ZMod d) ∧ IsUnit ((n : ZMod d))
        then ((d.totient : ℕ) : ℂ) else 0)‖ ≤ (d.totient : ℝ) := by
      split_ifs
      · rw [Complex.norm_natCast]
      · simp
    have h3 : ‖am‖ * ‖an‖ ≤ (‖am‖ ^ 2 + ‖an‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖am‖ - ‖an‖)]
    calc ‖am‖ * ‖an‖ *
          ‖((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)‖ *
          ‖(if (m : ZMod d) = (n : ZMod d) ∧ IsUnit ((n : ZMod d))
            then ((d.totient : ℕ) : ℂ) else 0)‖
        ≤ (‖am‖ * ‖an‖) * (d.totient : ℝ) := by
          refine mul_le_mul ?_ h2 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          calc ‖am‖ * ‖an‖ *
              ‖((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)‖
              ≤ ‖am‖ * ‖an‖ * 1 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ = ‖am‖ * ‖an‖ := mul_one _
      _ ≤ ((‖am‖ ^ 2 + ‖an‖ ^ 2) / 2) * (d.totient : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (d.totient : ℝ) * ((‖am‖ ^ 2 + ‖an‖ ^ 2) / 2) := mul_comm _ _
  · rw [if_neg hq, mul_zero, mul_zero]
    by_cases hA : (m : ZMod d) = (n : ZMod d)
    · have hB : ¬|Real.log n - Real.log m| < π / (2 * T) := fun hB => hq ⟨hA, hB⟩
      have hge : π / (2 * T) ≤ |Real.log n - Real.log m| := not_lt.1 hB
      have htri : tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) = 0 := by
        apply tri_eq_zero hβ
        have harg : -Real.log m - -Real.log n = Real.log n - Real.log m := by ring
        rw [harg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)]
        have h1 : 1 / (4 * T) * (2 * π) = π / (2 * T) := by field_simp; ring
        rw [h1]
        exact hge
      rw [htri, Complex.ofReal_zero, mul_zero, zero_mul, Complex.zero_re]
    · rw [if_neg (fun h => hA h.1), mul_zero, Complex.zero_re]
set_option maxHeartbeats 1000000 in
theorem mean_value_chars (d : ℕ) (hd : 0 < d) (T : ℝ) (hT : 2 ≤ T) (N : ℕ) (a : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ d,
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ 100 * ((N : ℝ) + d * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hA : (∑ χ : DirichletCharacter ℂ d,
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ 6 * T * (∑ χ : DirichletCharacter ℂ d, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * χ (m : ZMod d)) * conj (a n * χ (n : ZMod d)) *
            ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)).re := by
    have h1 : ∀ χ : DirichletCharacter ℂ d,
        (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
        ≤ 6 * T * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (a m * χ (m : ZMod d)) * conj (a n * χ (n : ZMod d)) *
              ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)).re :=
      fun χ => kernel_mvt T hT (Finset.Icc 1 N)
        (fun n => a n * χ (n : ZMod d)) (fun n => -Real.log n)
    calc (∑ χ : DirichletCharacter ℂ d, ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
        ≤ ∑ χ : DirichletCharacter ℂ d,
            6 * T * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              (a m * χ (m : ZMod d)) * conj (a n * χ (n : ZMod d)) *
                ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)).re :=
          Finset.sum_le_sum fun χ _ => h1 χ
      _ = 6 * T * (∑ χ : DirichletCharacter ℂ d, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (a m * χ (m : ZMod d)) * conj (a n * χ (n : ZMod d)) *
              ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)).re := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [Complex.re_sum]
  have hB : (∑ χ : DirichletCharacter ℂ d, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (a m * χ (m : ZMod d)) * conj (a n * χ (n : ZMod d)) *
          ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ))
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          a m * conj (a n) *
            ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ) *
            (if (m : ZMod d) = (n : ZMod d) ∧ IsUnit ((n : ZMod d))
              then ((d.totient : ℕ) : ℂ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← sum_char_mul_conj (d := d) (m : ZMod d) (n : ZMod d), Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [map_mul]
    ring
  have hC : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        a m * conj (a n) *
          ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ) *
          (if (m : ZMod d) = (n : ZMod d) ∧ IsUnit ((n : ZMod d))
            then ((d.totient : ℕ) : ℂ) else 0)).re
      ≤ (d.totient : ℝ) * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 *
            (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
              then (1 : ℝ) else 0) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ => term_bound d T hT (a m) (a n) m n
  have hQsymm : ∀ m n : ℕ,
      (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
        then (1 : ℝ) else 0)
      = (if ((n : ZMod d) = (m : ZMod d) ∧ |Real.log m - Real.log n| < π / (2 * T))
        then (1 : ℝ) else 0) := by
    intro m n
    refine if_congr ⟨fun h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩,
      fun h => ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩⟩ rfl rfl
  have hsym : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 *
          (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
            then (1 : ℝ) else 0))
      = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m‖ ^ 2 *
            (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
              then (1 : ℝ) else 0) := by
    have hswap : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a n‖ ^ 2 / 2 *
            (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
              then (1 : ℝ) else 0))
        = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ ^ 2 / 2 *
              (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
                then (1 : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      rw [hQsymm n m]
    calc (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 *
            (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
              then (1 : ℝ) else 0))
        = (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            (‖a m‖ ^ 2 / 2 *
              (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
                then (1 : ℝ) else 0)
            + ‖a n‖ ^ 2 / 2 *
              (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
                then (1 : ℝ) else 0))) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          ring
      _ = (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ ^ 2 / 2 *
              (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
                then (1 : ℝ) else 0))
          + ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
              ‖a n‖ ^ 2 / 2 *
                (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
                  then (1 : ℝ) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_add_distrib]
      _ = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ ^ 2 *
              (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
                then (1 : ℝ) else 0) := by
          rw [hswap, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun n _ => ?_
          ring
  have hcount : (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ ^ 2 *
          (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
            then (1 : ℝ) else 0))
      ≤ (4 * N / (d * T) + 1) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [← Finset.mul_sum]
    calc ‖a m‖ ^ 2 * (∑ n ∈ Finset.Icc 1 N,
          if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
          then (1 : ℝ) else 0)
        ≤ ‖a m‖ ^ 2 * (4 * N / (d * T) + 1) :=
          mul_le_mul_of_nonneg_left (sum_window_le d hd T hT N m hm) (by positivity)
      _ = (4 * N / (d * T) + 1) * ‖a m‖ ^ 2 := mul_comm _ _
  have htot : (d.totient : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have htot0 : (0 : ℝ) ≤ (d.totient : ℝ) := by positivity
  have hSig0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hkey : 6 * T * ((d.totient : ℝ) * (4 * N / (d * T) + 1)) ≤ 100 * ((N : ℝ) + d * T) := by
    have h1 : (4 * (N : ℝ) / (d * T) + 1) = (4 * N + d * T) / (d * T) := by field_simp
    rw [h1]
    have h2 : 6 * T * ((d.totient : ℝ) * ((4 * N + d * T) / (d * T)))
        = (6 * T * (d.totient : ℝ)) * (4 * N + d * T) / (d * T) := by ring
    rw [h2, div_le_iff₀ (by positivity : (0 : ℝ) < d * T)]
    have h3 : (0 : ℝ) ≤ 4 * N + d * T := by positivity
    have h4 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left htot (by linarith : (0 : ℝ) ≤ 6 * T)) h3,
      mul_pos hd0 hT0, mul_nonneg (mul_nonneg h4 hd0.le) hT0.le,
      sq_nonneg ((d : ℝ) * T)]
  calc (∑ χ : DirichletCharacter ℂ d,
      ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
      ≤ 6 * T * (∑ χ : DirichletCharacter ℂ d, ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (a m * χ (m : ZMod d)) * conj (a n * χ (n : ZMod d)) *
            ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ)).re := hA
    _ = 6 * T * (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          a m * conj (a n) *
            ((tri (1 / (4 * T)) ((-Real.log m - -Real.log n) / (2 * π)) : ℝ) : ℂ) *
            (if (m : ZMod d) = (n : ZMod d) ∧ IsUnit ((n : ZMod d))
              then ((d.totient : ℕ) : ℂ) else 0)).re := by rw [hB]
    _ ≤ 6 * T * ((d.totient : ℝ) * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          (‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2 *
            (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
              then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left hC (by positivity)
    _ = 6 * T * ((d.totient : ℝ) * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m‖ ^ 2 *
            (if ((m : ZMod d) = (n : ZMod d) ∧ |Real.log n - Real.log m| < π / (2 * T))
              then (1 : ℝ) else 0)) := by rw [hsym]
    _ ≤ 6 * T * ((d.totient : ℝ) * ((4 * N / (d * T) + 1) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount htot0) (by positivity)
    _ = (6 * T * ((d.totient : ℝ) * (4 * N / (d * T) + 1))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ (100 * ((N : ℝ) + d * T)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hkey hSig0
    _ = 100 * ((N : ℝ) + d * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
lemma hasDerivAt_exp_mul_I (lam t : ℝ) :
    HasDerivAt (fun u : ℝ => Complex.exp ((lam * u : ℝ) * Complex.I))
      (((lam : ℂ) * Complex.I) * Complex.exp ((lam * t : ℝ) * Complex.I)) t := by
  have h2 : (fun u : ℝ => ((lam * u : ℝ) : ℂ) * Complex.I)
      = fun u : ℝ => ((lam : ℂ) * Complex.I) * ((u : ℝ) : ℂ) := by
    funext u; push_cast; ring
  have h1 : HasDerivAt (fun u : ℝ => ((lam * u : ℝ) : ℂ) * Complex.I)
      ((lam : ℂ) * Complex.I) t := by
    rw [h2]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul ((lam : ℂ) * Complex.I)
  have h3 := h1.cexp
  convert h3 using 1
  ring
end MeanValue
end Carmichael
end
section
namespace Carmichael
namespace LargeValues
open Complex MeasureTheory Finset intervalIntegral Filter Carmichael.MeanValue
open scoped Real ComplexConjugate Classical
set_option maxHeartbeats 1000000 in
lemma per_char_sobolev (d : ℕ) [NeZero d] (T : ℝ) (hT0 : 0 < T) (N : ℕ) (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ d) (R : Finset ℝ)
    (hRT : ∀ r ∈ R, |r| ≤ T)
    (hsep : ∀ r ∈ R, ∀ r' ∈ R, r ≠ r' → 1 ≤ |r - r'|) :
    (∑ r ∈ R, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * r : ℝ) * Complex.I)‖ ^ 2)
      ≤ 2 * (∫ t in (-(T + 1))..(T + 1), ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
        + ∫ t in (-(T + 1))..(T + 1), ‖∑ n ∈ Finset.Icc 1 N,
            (a n * ((-Real.log n : ℝ) : ℂ) * Complex.I) * χ (n : ZMod d) *
              Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2 := by
  set S : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N,
    a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I) with hSdef
  set S' : ℝ → ℂ := fun t => ∑ n ∈ Finset.Icc 1 N,
    (a n * ((-Real.log n : ℝ) : ℂ) * Complex.I) * χ (n : ZMod d) *
      Complex.exp ((-Real.log n * t : ℝ) * Complex.I) with hS'def
  have hScont : Continuous S := by
    rw [hSdef]
    refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)
  have hS'cont : Continuous S' := by
    rw [hS'def]
    refine continuous_finsetSum _ fun n _ => continuous_const.mul ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)
  have hSsq : Continuous fun u : ℝ => ‖S u‖ ^ 2 := by fun_prop
  have hS'sq : Continuous fun u : ℝ => ‖S' u‖ ^ 2 := by fun_prop
  have hderiv : ∀ t : ℝ, HasDerivAt S (S' t) t := by
    intro t
    simp only [hSdef, hS'def]
    refine HasDerivAt.fun_sum fun n _ => ?_
    have h0 := (hasDerivAt_exp_mul_I (-Real.log n) t).const_mul (a n * χ (n : ZMod d))
    have hrw : a n * ((-Real.log n : ℝ) : ℂ) * Complex.I * χ (n : ZMod d) *
        Complex.exp ((-Real.log n * t : ℝ) * Complex.I)
        = a n * χ (n : ZMod d) * (((-Real.log n : ℝ) : ℂ) * Complex.I *
            Complex.exp ((-Real.log n * t : ℝ) * Complex.I)) := by ring
    rw [hrw]
    exact h0
  have hFd : ∀ t : ℝ, HasDerivAt (fun u => ‖S u‖ ^ 2)
      ((S' t * conj (S t) + S t * conj (S' t)).re) t := by
    intro t
    have hconjS : HasDerivAt (fun u => conj (S u)) (conj (S' t)) t :=
      HasDerivAt.star (hderiv t)
    have h1 : HasDerivAt (fun u => S u * conj (S u))
        (S' t * conj (S t) + S t * conj (S' t)) t := (hderiv t).mul hconjS
    have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : (fun u => (S u * conj (S u)).re) = fun u => ‖S u‖ ^ 2 := by
      funext u
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [← h3]
    exact h2
  set D : ℝ → ℝ := fun t => (S' t * conj (S t) + S t * conj (S' t)).re with hDdef
  have hDcont : Continuous D := by
    rw [hDdef]
    exact Complex.continuous_re.comp
      (((hS'cont.mul (continuous_star.comp hScont)).add
        (hScont.mul (continuous_star.comp hS'cont))))
  have hDbound : ∀ u : ℝ, |D u| ≤ ‖S u‖ ^ 2 + ‖S' u‖ ^ 2 := by
    intro u
    rw [hDdef]
    calc |(S' u * conj (S u) + S u * conj (S' u)).re|
        ≤ ‖S' u * conj (S u) + S u * conj (S' u)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖S' u * conj (S u)‖ + ‖S u * conj (S' u)‖ := norm_add_le _ _
      _ = ‖S' u‖ * ‖S u‖ + ‖S u‖ * ‖S' u‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ ≤ ‖S u‖ ^ 2 + ‖S' u‖ ^ 2 := by nlinarith [sq_nonneg (‖S u‖ - ‖S' u‖)]
  have hpoint : ∀ r ∈ R, ‖S r‖ ^ 2
      ≤ ∫ u in (r - 1/2)..(r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := by
    intro r _
    have hCr : ∀ v ∈ Set.Icc (r - 1/2) (r + 1/2),
        ‖S r‖ ^ 2 ≤ ‖S v‖ ^ 2 + ∫ u in (r - 1/2)..(r + 1/2), |D u| := by
      intro v hv
      have hftc : (∫ u in v..r, D u) = ‖S r‖ ^ 2 - ‖S v‖ ^ 2 :=
        integral_eq_sub_of_hasDerivAt (fun u _ => hFd u) (hDcont.intervalIntegrable _ _)
      have habs1 : |∫ u in v..r, D u| ≤ |(∫ u in v..r, |D u|)| := by
        have := intervalIntegral.norm_integral_le_abs_integral_norm
          (f := D) (a := v) (b := r) (μ := volume)
        simpa [Real.norm_eq_abs] using this
      have habs2 : |(∫ u in v..r, |D u|)| ≤ ∫ u in (r - 1/2)..(r + 1/2), |D u| := by
        have hsub : Set.uIoc v r ⊆ Set.uIoc (r - 1/2) (r + 1/2) := by
          rw [Set.uIoc_of_le (by linarith : r - 1/2 ≤ r + 1/2), Set.uIoc]
          refine Set.Ioc_subset_Ioc ?_ ?_
          · exact le_min hv.1 (by linarith)
          · exact max_le hv.2 (by linarith)
        have h5 := intervalIntegral.abs_integral_mono_interval hsub
          (Eventually.of_forall fun u => abs_nonneg (D u))
          (hDcont.abs.intervalIntegrable (μ := volume) _ _)
        refine h5.trans (le_of_eq (abs_of_nonneg ?_))
        exact intervalIntegral.integral_nonneg (by linarith) fun u _ => abs_nonneg _
      have := habs1.trans habs2
      have h4 : ‖S r‖ ^ 2 - ‖S v‖ ^ 2 ≤ |∫ u in v..r, D u| := by
        rw [hftc] at *
        exact le_abs_self _
      linarith [h4.trans this]
    have hlen : (∫ v in (r - 1/2)..(r + 1/2), ‖S r‖ ^ 2) = ‖S r‖ ^ 2 := by
      rw [intervalIntegral.integral_const]
      norm_num
    have hmono : (∫ v in (r - 1/2)..(r + 1/2), ‖S r‖ ^ 2)
        ≤ ∫ v in (r - 1/2)..(r + 1/2),
            (‖S v‖ ^ 2 + ∫ u in (r - 1/2)..(r + 1/2), |D u|) := by
      refine integral_mono_on (by linarith) (intervalIntegrable_const)
        ((hSsq.add continuous_const).intervalIntegrable _ _) hCr
    have hsplit : (∫ v in (r - 1/2)..(r + 1/2),
          (‖S v‖ ^ 2 + ∫ u in (r - 1/2)..(r + 1/2), |D u|))
        = (∫ v in (r - 1/2)..(r + 1/2), ‖S v‖ ^ 2)
          + ∫ u in (r - 1/2)..(r + 1/2), |D u| := by
      rw [intervalIntegral.integral_add (hSsq.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const]
      norm_num
    have hDle : (∫ u in (r - 1/2)..(r + 1/2), |D u|)
        ≤ ∫ u in (r - 1/2)..(r + 1/2), (‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := by
      refine integral_mono_on (by linarith) (hDcont.abs.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun u : ℝ => ‖S u‖ ^ 2 + ‖S' u‖ ^ 2).intervalIntegrable _ _)
        fun u _ => hDbound u
    have hfin : (∫ u in (r - 1/2)..(r + 1/2), (‖S u‖ ^ 2 + (‖S u‖ ^ 2 + ‖S' u‖ ^ 2)))
        = ∫ u in (r - 1/2)..(r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      ring
    have hSS' : Continuous fun u : ℝ => ‖S u‖ ^ 2 + ‖S' u‖ ^ 2 := by fun_prop
    have hcomb : (∫ v in (r - 1/2)..(r + 1/2), ‖S v‖ ^ 2)
          + (∫ u in (r - 1/2)..(r + 1/2), (‖S u‖ ^ 2 + ‖S' u‖ ^ 2))
        = ∫ u in (r - 1/2)..(r + 1/2), (‖S u‖ ^ 2 + (‖S u‖ ^ 2 + ‖S' u‖ ^ 2)) := by
      rw [intervalIntegral.integral_add (hSsq.intervalIntegrable _ _)
        (hSS'.intervalIntegrable _ _)]
    calc ‖S r‖ ^ 2 = ∫ v in (r - 1/2)..(r + 1/2), ‖S r‖ ^ 2 := hlen.symm
      _ ≤ (∫ v in (r - 1/2)..(r + 1/2), ‖S v‖ ^ 2)
          + ∫ u in (r - 1/2)..(r + 1/2), |D u| := hmono.trans (le_of_eq hsplit)
      _ ≤ (∫ v in (r - 1/2)..(r + 1/2), ‖S v‖ ^ 2)
          + ∫ u in (r - 1/2)..(r + 1/2), (‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := by linarith
      _ = ∫ u in (r - 1/2)..(r + 1/2), (‖S u‖ ^ 2 + (‖S u‖ ^ 2 + ‖S' u‖ ^ 2)) := hcomb
      _ = ∫ u in (r - 1/2)..(r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := hfin
  have hh : Continuous fun u : ℝ => 2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2 :=
    (continuous_const.mul hSsq).add hS'sq
  have hh0 : ∀ u : ℝ, 0 ≤ 2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2 := fun u => by positivity
  have hsum_r : (∑ r ∈ R, ∫ u in (r - 1/2)..(r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2))
      ≤ ∫ u in (-(T + 1))..(T + 1), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := by
    have hIoc : ∀ r ∈ R, (∫ u in (r - 1/2)..(r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2))
        = ∫ u in Set.Ioc (r - 1/2) (r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) :=
      fun r _ => integral_of_le (by linarith)
    rw [Finset.sum_congr rfl hIoc]
    have hdisj : Set.Pairwise ↑R
        (Function.onFun Disjoint fun r : ℝ => Set.Ioc (r - 1/2) (r + 1/2)) := by
      intro r hr r' hr' hne
      have hsep' := hsep r hr r' hr' hne
      simp only [Function.onFun]
      rw [Set.Ioc_disjoint_Ioc]
      rcases abs_cases (r - r') with ⟨h1, _⟩ | ⟨h1, _⟩
      · calc min (r + 1/2) (r' + 1/2) ≤ r' + 1/2 := min_le_right _ _
          _ ≤ r - 1/2 := by linarith
          _ ≤ max (r - 1/2) (r' - 1/2) := le_max_left _ _
      · calc min (r + 1/2) (r' + 1/2) ≤ r + 1/2 := min_le_left _ _
          _ ≤ r' - 1/2 := by linarith
          _ ≤ max (r - 1/2) (r' - 1/2) := le_max_right _ _
    rw [← MeasureTheory.integral_biUnion_finset R (fun r _ => measurableSet_Ioc) hdisj
      (fun r _ => hh.integrableOn_Ioc)]
    rw [integral_of_le (by linarith : -(T + 1) ≤ T + 1)]
    refine setIntegral_mono_set hh.integrableOn_Ioc
      (Eventually.of_forall fun u => hh0 u) ?_
    refine LE.le.eventuallyLE ?_
    refine Set.iUnion₂_subset fun r hr => ?_
    have hrT := abs_le.1 (hRT r hr)
    exact Set.Ioc_subset_Ioc (by linarith [hrT.1]) (by linarith [hrT.2])
  have hsplit2 : (∫ u in (-(T + 1))..(T + 1), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2))
      = 2 * (∫ u in (-(T + 1))..(T + 1), ‖S u‖ ^ 2)
        + ∫ u in (-(T + 1))..(T + 1), ‖S' u‖ ^ 2 := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun u : ℝ => 2 * ‖S u‖ ^ 2).intervalIntegrable _ _)
      (hS'sq.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  calc (∑ r ∈ R, ‖S r‖ ^ 2)
      ≤ ∑ r ∈ R, ∫ u in (r - 1/2)..(r + 1/2), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) :=
        Finset.sum_le_sum hpoint
    _ ≤ ∫ u in (-(T + 1))..(T + 1), (2 * ‖S u‖ ^ 2 + ‖S' u‖ ^ 2) := hsum_r
    _ = 2 * (∫ u in (-(T + 1))..(T + 1), ‖S u‖ ^ 2)
          + ∫ u in (-(T + 1))..(T + 1), ‖S' u‖ ^ 2 := hsplit2
set_option maxHeartbeats 2000000 in
theorem mean_value_chars_discrete_family (d : ℕ) (hd : 0 < d) (T : ℝ) (hT : 2 ≤ T)
    (N : ℕ) (a : ℕ → ℂ) (Rfam : DirichletCharacter ℂ d → Finset ℝ)
    (hRT : ∀ χ, ∀ r ∈ Rfam χ, |r| ≤ T)
    (hsep : ∀ χ, ∀ r ∈ Rfam χ, ∀ r' ∈ Rfam χ, r ≠ r' → 1 ≤ |r - r'|) :
    (∑ χ : DirichletCharacter ℂ d, ∑ r ∈ Rfam χ, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * r : ℝ) * Complex.I)‖ ^ 2)
      ≤ 200 * ((N : ℝ) + d * (T + 1)) *
          ∑ n ∈ Finset.Icc 1 N, (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := by
  have : NeZero d := ⟨hd.ne'⟩
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (2 : ℝ) ≤ T + 1 := by linarith
  have hper : ∀ χ : DirichletCharacter ℂ d,
      (∑ r ∈ Rfam χ, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * r : ℝ) * Complex.I)‖ ^ 2)
      ≤ 2 * (∫ t in (-(T + 1))..(T + 1), ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
        + ∫ t in (-(T + 1))..(T + 1), ‖∑ n ∈ Finset.Icc 1 N,
            (a n * ((-Real.log n : ℝ) : ℂ) * Complex.I) * χ (n : ZMod d) *
              Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2 :=
    fun χ => per_char_sobolev d T hT0 N a χ (Rfam χ) (hRT χ) (hsep χ)
  have hMV1 := mean_value_chars d hd (T + 1) hT1 N a
  have hMV2 := mean_value_chars d hd (T + 1) hT1 N
    (fun n => a n * ((-Real.log n : ℝ) : ℂ) * Complex.I)
  have hnorm2 : (∑ n ∈ Finset.Icc 1 N, ‖a n * ((-Real.log n : ℝ) : ℂ) * Complex.I‖ ^ 2)
      = ∑ n ∈ Finset.Icc 1 N, Real.log n ^ 2 * ‖a n‖ ^ 2 := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [mul_pow, sq_abs]
    ring
  rw [hnorm2] at hMV2
  have hC0 : (0 : ℝ) ≤ (N : ℝ) + d * (T + 1) := by positivity
  have hA0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hB0 : (0 : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log n ^ 2 * ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  have hexpand : (∑ n ∈ Finset.Icc 1 N, (1 + Real.log n ^ 2) * ‖a n‖ ^ 2)
      = (∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
        + ∑ n ∈ Finset.Icc 1 N, Real.log n ^ 2 * ‖a n‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  calc (∑ χ : DirichletCharacter ℂ d, ∑ r ∈ Rfam χ, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * r : ℝ) * Complex.I)‖ ^ 2)
      ≤ ∑ χ : DirichletCharacter ℂ d,
          (2 * (∫ t in (-(T + 1))..(T + 1), ‖∑ n ∈ Finset.Icc 1 N,
              a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
            + ∫ t in (-(T + 1))..(T + 1), ‖∑ n ∈ Finset.Icc 1 N,
                (a n * ((-Real.log n : ℝ) : ℂ) * Complex.I) * χ (n : ZMod d) *
                  Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2) :=
        Finset.sum_le_sum fun χ _ => hper χ
    _ = 2 * (∑ χ : DirichletCharacter ℂ d, ∫ t in (-(T + 1))..(T + 1),
            ‖∑ n ∈ Finset.Icc 1 N,
              a n * χ (n : ZMod d) * Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2)
        + ∑ χ : DirichletCharacter ℂ d, ∫ t in (-(T + 1))..(T + 1),
            ‖∑ n ∈ Finset.Icc 1 N,
              (a n * ((-Real.log n : ℝ) : ℂ) * Complex.I) * χ (n : ZMod d) *
                Complex.exp ((-Real.log n * t : ℝ) * Complex.I)‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (100 * ((N : ℝ) + d * (T + 1)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
        + 100 * ((N : ℝ) + d * (T + 1)) *
            ∑ n ∈ Finset.Icc 1 N, Real.log n ^ 2 * ‖a n‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hMV1 (by norm_num)) hMV2
    _ ≤ 200 * ((N : ℝ) + d * (T + 1)) *
          ∑ n ∈ Finset.Icc 1 N, (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := by
        rw [hexpand]
        nlinarith [mul_nonneg hC0 hB0, mul_nonneg hC0 hA0]
end LargeValues
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace LoggedDetector
open Detector DetectionShift
lemma Ypar_pos {D : ℝ} (hD : 0 < D) : 0 < Ypar D := Real.rpow_pos_of_pos hD _
lemma one_le_Ypar {D : ℝ} (hD : 1 ≤ D) : 1 ≤ Ypar D := Real.one_le_rpow hD (by norm_num)
lemma natCast_cpow_neg_eq {n : ℕ} (hn : 0 < n) (ρ : ℂ) :
    (n : ℂ) ^ (-ρ) = (((n : ℝ) ^ (-ρ.re) : ℝ) : ℂ)
      * Complex.exp ((-Real.log n * ρ.im : ℝ) * Complex.I) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Complex.cpow_def_of_ne_zero hn0, Real.rpow_def_of_pos hnR, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  have hlog : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  rw [hlog]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
    ring
lemma norm_LFunction_half_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD1 : 1 < D) (hLD : 2 ≤ Real.log D)
    {ρ : ℂ} {c : ℝ} (hc : ρ.re + c = 1/2)
    (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D) (u : ℝ) :
    ‖DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖
      ≤ 600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := Nat.pos_of_ne_zero (NeZero.ne N)
    exact_mod_cast this
  set s : ℂ := ρ + ((c : ℂ) + (u : ℂ) * Complex.I) with hs
  have hsre : s.re = 1/2 := by
    simp only [hs, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im]
    linarith [hc]
  have hsim : s.im = ρ.im + u := by
    simp only [hs, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re]
    ring
  have hs1 : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hsre] at this
    norm_num at this
  have hconv := norm_LFunction_le_convexity_all χ (s := s) (Or.inr hs1)
    (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
  rw [hsre] at hconv
  have hmax : max ((1 - (1:ℝ)/2)/2) 0 = 1/4 := by
    rw [max_eq_left (by norm_num)]; norm_num
  rw [hmax] at hconv
  refine hconv.trans ?_
  have hu0 : (0 : ℝ) ≤ |u| := abs_nonneg u
  have hu1 : (1 : ℝ) ≤ 1 + |u| := by linarith
  have habs : |s.im| ≤ |ρ.im| + |u| := by rw [hsim]; exact abs_add_le _ _
  have hρ0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
  have hpole : 1 / ‖s - 1‖ ≤ 2 := by
    have h1 : (1/2 : ℝ) ≤ ‖s - 1‖ := by
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre, Complex.one_re] at this
      rw [abs_of_neg (by norm_num)] at this
      linarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hbase : (N : ℝ) * (|s.im| + 2) ≤ D * (1 + |u|) := by
    have h1 : (N : ℝ) * (|s.im| + 2) ≤ (N : ℝ) * ((|ρ.im| + 2) * (1 + |u|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    calc (N : ℝ) * (|s.im| + 2) ≤ (N : ℝ) * ((|ρ.im| + 2) * (1 + |u|)) := h1
      _ = ((N : ℝ) * (|ρ.im| + 2)) * (1 + |u|) := by ring
      _ ≤ D * (1 + |u|) := by nlinarith
  have hbase0 : (0 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by positivity
  have hpow : ((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ) ≤ D ^ (1/4 : ℝ) * (1 + |u|) := by
    calc ((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ) ≤ (D * (1 + |u|)) ^ (1/4 : ℝ) :=
          Real.rpow_le_rpow hbase0 hbase (by norm_num)
      _ = D ^ (1/4 : ℝ) * (1 + |u|) ^ (1/4 : ℝ) :=
          Real.mul_rpow hD0.le (by linarith)
      _ ≤ D ^ (1/4 : ℝ) * (1 + |u|) ^ (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hD0.le _)
          exact Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num)
      _ = D ^ (1/4 : ℝ) * (1 + |u|) := by rw [Real.rpow_one]
  have hND : (N : ℝ) ≤ D := by nlinarith
  have hlogbase : (N : ℝ) * (|s.im| + 3) ≤ 2 * D * (1 + |u|) := by
    have h1 : (N : ℝ) * (|s.im| + 3) = (N : ℝ) * (|s.im| + 2) + (N : ℝ) := by ring
    have h2 : (N : ℝ) ≤ D * (1 + |u|) := by nlinarith
    rw [h1]
    linarith [hbase]
  have hlog : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ 2 * Real.log D * (1 + |u|) := by
    have hpos : (0 : ℝ) < (N : ℝ) * (|s.im| + 3) := by positivity
    have h1 : Real.log ((N : ℝ) * (|s.im| + 3)) ≤ Real.log (2 * D * (1 + |u|)) :=
      Real.log_le_log hpos hlogbase
    have h2 : Real.log (2 * D * (1 + |u|))
        = Real.log 2 + Real.log D + Real.log (1 + |u|) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity)]
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)
      linarith
    have h4 : Real.log (1 + |u|) ≤ |u| := by
      have := Real.log_le_sub_one_of_pos (x := 1 + |u|) (by linarith)
      linarith
    have h5 : (1 : ℝ) ≤ Real.log D := by linarith
    nlinarith
  have hL0 : (0 : ℝ) ≤ Real.log ((N : ℝ) * (|s.im| + 3)) := by
    refine Real.log_nonneg ?_
    nlinarith
  have hAnn : (0 : ℝ) ≤ D ^ (1/4 : ℝ) := Real.rpow_nonneg hD0.le _
  have hA1 : (1 : ℝ) ≤ D ^ (1/4 : ℝ) := by
    calc (1 : ℝ) = D ^ (0 : ℝ) := (Real.rpow_zero D).symm
      _ ≤ D ^ (1/4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1.le (by norm_num)
  have hlognn : (0 : ℝ) ≤ Real.log D := by linarith
  have hsq1 : (1 : ℝ) ≤ (1 + |u|) ^ 2 := by nlinarith
  have hmain : ((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
      ≤ 2 * D ^ (1/4 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
    calc ((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
        ≤ (D ^ (1/4 : ℝ) * (1 + |u|)) * (2 * Real.log D * (1 + |u|)) :=
          mul_le_mul hpow hlog hL0 (by positivity)
      _ = 2 * D ^ (1/4 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by ring
  have hinner : ((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
      + 1 / ‖s - 1‖ ≤ 3 * D ^ (1/4 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
    have h2 : (2 : ℝ) ≤ D ^ (1/4 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by
      calc (2 : ℝ) = 1 * 2 * 1 := by norm_num
        _ ≤ D ^ (1/4 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by gcongr
    linarith
  have hω : (2 : ℝ) ^ N.primeFactors.card ≤ Ctau * D ^ (1/800 : ℝ) :=
    two_pow_card_primeFactors_le_Ctau_mul hND
  have hin0 : (0 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ)
      * Real.log ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖ := by positivity
  have hexp : D ^ (1/800 : ℝ) * D ^ (1/4 : ℝ) = D ^ (201/800 : ℝ) := by
    rw [← Real.rpow_add hD0]; norm_num
  calc 200000 * (2 : ℝ) ^ N.primeFactors.card
        * (((N : ℝ) * (|s.im| + 2)) ^ (1/4 : ℝ) * Real.log ((N : ℝ) * (|s.im| + 3))
          + 1 / ‖s - 1‖)
      ≤ 200000 * (Ctau * D ^ (1/800 : ℝ))
        * (3 * D ^ (1/4 : ℝ) * Real.log D * (1 + |u|) ^ 2) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hω (by norm_num)) hinner hin0 ?_
        have := Ctau_pos
        positivity
    _ = 600000 * Ctau * (D ^ (1/800 : ℝ) * D ^ (1/4 : ℝ)) * Real.log D * (1 + |u|) ^ 2 := by
        ring
    _ = 600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D * (1 + |u|) ^ 2 := by rw [hexp]
lemma integrable_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.exp (-a * |u|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp only [Set.mem_Iic] at hx
    show Real.exp (a * x) = Real.exp (-a * |x|)
    rw [abs_of_nonpos hx]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    show Real.exp (-a * x) = Real.exp (-a * |x|)
    rw [abs_of_pos hx]
lemma integral_exp_neg_abs_mul {a : ℝ} (ha : 0 < a) :
    ∫ u : ℝ, Real.exp (-a * |u|) = 2 / a := by
  have h := integral_comp_abs (f := fun t : ℝ => Real.exp (-a * t))
  rw [integral_exp_mul_Ioi (by linarith : -a < 0) 0] at h
  rw [h]
  field_simp
  ring_nf
  simp
lemma weight_sq_le {x : ℝ} (_hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-x) ≤ 8 * Real.exp (-(1/2) * x) := by
  have h1 : 1 + x / 2 + (x / 2) ^ 2 / 2 ≤ Real.exp (x / 2) :=
    Real.quadratic_le_exp_of_nonneg (by linarith)
  have h2 : Real.exp (-x) = Real.exp (-(1/2) * x) * Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(x / 2)) * Real.exp (x / 2) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-(1/2) * x) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-(x / 2)) := Real.exp_pos _
  rw [h2]
  have h4 : (1 + x) ^ 2 * Real.exp (-(x / 2)) ≤ 8 := by
    have h5 : (1 + x) ^ 2 ≤ 8 * Real.exp (x / 2) := by nlinarith
    calc (1 + x) ^ 2 * Real.exp (-(x / 2)) ≤ 8 * Real.exp (x / 2) * Real.exp (-(x / 2)) :=
          mul_le_mul_of_nonneg_right h5 hpos2.le
      _ = 8 := by rw [mul_assoc, mul_comm (Real.exp (x / 2)), h3, mul_one]
  calc (1 + x) ^ 2 * (Real.exp (-(1/2) * x) * Real.exp (-(x / 2)))
      = ((1 + x) ^ 2 * Real.exp (-(x / 2))) * Real.exp (-(1/2) * x) := by ring
    _ ≤ 8 * Real.exp (-(1/2) * x) := mul_le_mul_of_nonneg_right h4 hpos.le
lemma weight_lin_le {x : ℝ} (_hx : 0 ≤ x) :
    (3 + x) * Real.exp (-(1/2) * x) ≤ 4 * Real.exp (-(1/4) * x) := by
  have h1 : x / 4 + 1 ≤ Real.exp (x / 4) := Real.add_one_le_exp _
  have h2 : Real.exp (-(1/2) * x) = Real.exp (-(1/4) * x) * Real.exp (-(x / 4)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (-(x / 4)) * Real.exp (x / 4) = 1 := by
    rw [← Real.exp_add]; simp
  have hpos : 0 < Real.exp (-(1/4) * x) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-(x / 4)) := Real.exp_pos _
  have h4 : (3 + x) * Real.exp (-(x / 4)) ≤ 4 := by
    have h5 : 3 + x ≤ 4 * Real.exp (x / 4) := by nlinarith
    calc (3 + x) * Real.exp (-(x / 4)) ≤ 4 * Real.exp (x / 4) * Real.exp (-(x / 4)) :=
          mul_le_mul_of_nonneg_right h5 hpos2.le
      _ = 4 := by rw [mul_assoc, mul_comm (Real.exp (x / 4)), h3, mul_one]
  rw [h2]
  calc (3 + x) * (Real.exp (-(1/4) * x) * Real.exp (-(x / 4)))
      = ((3 + x) * Real.exp (-(x / 4))) * Real.exp (-(1/4) * x) := by ring
    _ ≤ 4 * Real.exp (-(1/4) * x) := mul_le_mul_of_nonneg_right h4 hpos.le
lemma continuous_Mr_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ) (ρ : ℂ)
    (c : ℝ) :
    Continuous (fun u : ℝ => Mr χ z1 z2 1 (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))) := by
  simp only [Mr_one_eq]
  refine continuous_finsetSum _ fun δ hδ => ?_
  rw [Finset.mem_Icc] at hδ
  have hδ0 : (δ : ℂ) ≠ 0 := by exact_mod_cast (by omega : δ ≠ 0)
  have hinner : Continuous (fun u : ℝ => -(ρ + ((c : ℂ) + (u : ℂ) * Complex.I))) := by fun_prop
  exact (continuous_const.mul continuous_const).mul (hinner.const_cpow (Or.inl hδ0))
lemma norm_Mr_one_le_card {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {z1 z2 : ℝ}
    (hz1 : 0 < z1) (hz12 : z1 < z2) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Mr χ z1 z2 1 s‖ ≤ (⌊z2⌋₊ : ℝ) := by
  rw [Mr_one_eq]
  calc ‖∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊, ((bvLam z1 z2 δ : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)‖
      ≤ ∑ δ ∈ Finset.Icc 1 ⌊z2⌋₊, ‖((bvLam z1 z2 δ : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _δ ∈ Finset.Icc 1 ⌊z2⌋₊, (1 : ℝ) := by
        refine Finset.sum_le_sum fun δ hδ => ?_
        rw [Finset.mem_Icc] at hδ
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_natCast_cpow_of_pos (by omega)]
        have h1 := abs_bvLam_le_one hz1 hz12 δ
        have h2 : ‖χ ((δ : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
        have h3 : (δ : ℝ) ^ (-s).re ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hδ.1) (by simp [hs])
        calc |bvLam z1 z2 δ| * ‖χ ((δ : ℕ) : ZMod N)‖ * (δ : ℝ) ^ (-s).re
            ≤ 1 * 1 * 1 := by
              refine mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one) h3 ?_ (by norm_num)
              exact Real.rpow_nonneg (Nat.cast_nonneg δ) _
          _ = 1 := by ring
    _ = (⌊z2⌋₊ : ℝ) := by simp
lemma sq_integral_weight_le {f : ℝ → ℝ} (hf0 : ∀ u, 0 ≤ f u)
    (hf2 : Integrable (fun u => Real.exp (-(1/2) * |u|) * f u ^ 2)) :
    (∫ u, Real.exp (-(1/2) * |u|) * f u) ^ 2 ≤ 4 * ∫ u, Real.exp (-(1/2) * |u|) * f u ^ 2 := by
  have hw := integrable_exp_neg_abs_mul (a := 1/2) (by norm_num)
  have hwint : ∫ u : ℝ, Real.exp (-(1/2) * |u|) = 4 := by
    rw [integral_exp_neg_abs_mul (by norm_num)]; norm_num
  set I1 := ∫ u, Real.exp (-(1/2) * |u|) * f u with hI1
  set I2 := ∫ u, Real.exp (-(1/2) * |u|) * f u ^ 2 with hI2
  have hI1nn : 0 ≤ I1 :=
    integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (hf0 u)
  have hI2nn : 0 ≤ I2 :=
    integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have key : ∀ ε : ℝ, 0 < ε → I1 ≤ 2 / ε + ε / 2 * I2 := by
    intro ε hε
    have hpt : ∀ u, Real.exp (-(1/2) * |u|) * f u
        ≤ (1 / (2 * ε)) * Real.exp (-(1/2) * |u|) + (ε / 2) * (Real.exp (-(1/2) * |u|) * f u ^ 2) := by
      intro u
      have hw0 : 0 ≤ Real.exp (-(1/2) * |u|) := (Real.exp_pos _).le
      have hsq : 0 ≤ (1 / ε - f u) ^ 2 := sq_nonneg _
      have hmul : f u ≤ 1 / (2 * ε) + (ε / 2) * f u ^ 2 := by
        have h1 : (1 / ε - f u) ^ 2 = 1 / ε ^ 2 - 2 * (f u) / ε + f u ^ 2 := by
          field_simp; ring
        rw [h1] at hsq
        have h2 : 0 ≤ ε * (1 / ε ^ 2 - 2 * f u / ε + f u ^ 2) := mul_nonneg hε.le hsq
        have h3 : ε * (1 / ε ^ 2 - 2 * f u / ε + f u ^ 2) = 1 / ε - 2 * f u + ε * f u ^ 2 := by
          field_simp
        rw [h3] at h2
        have h4 : 1 / (2 * ε) = (1 / ε) / 2 := by field_simp
        rw [h4]; linarith
      calc Real.exp (-(1/2) * |u|) * f u
          ≤ Real.exp (-(1/2) * |u|) * (1 / (2 * ε) + (ε / 2) * f u ^ 2) :=
            mul_le_mul_of_nonneg_left hmul hw0
        _ = (1 / (2 * ε)) * Real.exp (-(1/2) * |u|)
            + (ε / 2) * (Real.exp (-(1/2) * |u|) * f u ^ 2) := by ring
    have hint : ∫ u, ((1 / (2 * ε)) * Real.exp (-(1/2) * |u|)
        + (ε / 2) * (Real.exp (-(1/2) * |u|) * f u ^ 2)) = 2 / ε + ε / 2 * I2 := by
      rw [integral_add (hw.const_mul _) (hf2.const_mul _), integral_const_mul,
        integral_const_mul, hwint]
      ring
    calc I1 ≤ ∫ u, ((1 / (2 * ε)) * Real.exp (-(1/2) * |u|)
          + (ε / 2) * (Real.exp (-(1/2) * |u|) * f u ^ 2)) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun u =>
              mul_nonneg (Real.exp_pos _).le (hf0 u))
            ((hw.const_mul _).add (hf2.const_mul _)) (Filter.Eventually.of_forall hpt)
      _ = 2 / ε + ε / 2 * I2 := hint
  rcases eq_or_lt_of_le hI2nn with hI2z | hI2pos
  ·
    have hI1z : I1 ≤ 0 := by
      by_contra hcon
      push Not at hcon
      have := key (4 / I1) (by positivity)
      rw [← hI2z] at this
      have h1 : 2 / (4 / I1) = I1 / 2 := by field_simp; ring
      rw [h1] at this
      linarith
    have : I1 = 0 := le_antisymm hI1z hI1nn
    rw [this]; nlinarith
  · have hs : 0 < Real.sqrt I2 := Real.sqrt_pos.mpr hI2pos
    have hs2 : Real.sqrt I2 ^ 2 = I2 := Real.sq_sqrt hI2nn
    have := key (2 / Real.sqrt I2) (by positivity)
    have h1 : 2 / (2 / Real.sqrt I2) + 2 / Real.sqrt I2 / 2 * I2 = 2 * Real.sqrt I2 := by
      field_simp
      nlinarith
    rw [h1] at this
    calc I1 ^ 2 ≤ (2 * Real.sqrt I2) ^ 2 := pow_le_pow_left₀ hI1nn this 2
      _ = 4 * I2 := by rw [mul_pow, hs2]; norm_num
noncomputable def Kcls (D σ : ℝ) : ℝ :=
  8 * (201 * GammaStrip.CGamma) * (600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D)
    * Ypar D ^ (1/2 - σ)
lemma Kcls_nonneg {D σ : ℝ} (hD : 0 < D) (hL : 0 ≤ Real.log D) : 0 ≤ Kcls D σ := by
  have := GammaStrip.CGamma_pos
  have := Ctau_pos
  have h1 : 0 ≤ D ^ (201/800 : ℝ) := Real.rpow_nonneg hD.le _
  have h2 : 0 ≤ Ypar D ^ (1/2 - σ) := Real.rpow_nonneg (Ypar_pos hD).le _
  unfold Kcls
  positivity
lemma norm_ectrInt_half_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ}
    (hD1 : 1 < D) (hLD : 2 ≤ Real.log D) {σ : ℝ} (hσ : 39/50 ≤ σ) {ρ : ℂ} (hβ : σ ≤ ρ.re)
    (hβ1 : ρ.re ≤ 1) (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D) (u : ℝ) :
    ‖ectrInt χ D (2 * D) (Ypar D) 1 ρ (1/2 - ρ.re) u‖
      ≤ Kcls D σ * Real.exp (-(1/2) * |u|)
        * ‖Mr χ D (2 * D) 1 (ρ + (((1/2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hY := Ypar_pos hD0
  have hCG := GammaStrip.CGamma_pos
  have hCt := Ctau_pos
  rw [ectrInt]
  set c : ℝ := 1/2 - ρ.re with hc
  set w : ℂ := (c : ℂ) + (u : ℂ) * Complex.I with hw
  have hwre : w.re = c := by simp [hw]
  have hwim : w.im = u := by simp [hw]
  have hcneg : c < 0 := by rw [hc]; linarith
  have hΓ : ‖Complex.Gamma w‖ ≤ 201 * GammaStrip.CGamma * Real.exp (-|u|) := by
    have h3 : 1/100 ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w
      rw [hwre, abs_of_neg hcneg] at this
      rw [hc] at this
      linarith
    have h4 : 1/100 ≤ ‖w + 1‖ := by
      have := Complex.abs_re_le_norm (w + 1)
      rw [Complex.add_re, hwre, Complex.one_re, abs_of_pos (by rw [hc]; linarith)] at this
      rw [hc] at this
      linarith
    have h := GammaStrip.norm_Gamma_le_of_dist w (by rw [hwre, hc]; linarith)
      (by rw [hwre, hc]; linarith) h3 h4
    rwa [hwim] at h
  have hYw : ‖(Ypar D : ℂ) ^ w‖ ≤ Ypar D ^ (1/2 - σ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, hwre]
    exact Real.rpow_le_rpow_of_exponent_le (one_le_Ypar hD1.le) (by rw [hc]; linarith)
  have hLb := norm_LFunction_half_le χ hD1 hLD (c := c) (by rw [hc]; ring) hDN u
  have hwt := weight_sq_le (abs_nonneg u)
  have hA0 : 0 ≤ 600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D := by
    have : 0 ≤ D ^ (201/800 : ℝ) := Real.rpow_nonneg hD0.le _
    have : 0 ≤ Real.log D := by linarith
    positivity
  have hY0 : 0 ≤ Ypar D ^ (1/2 - σ) := Real.rpow_nonneg hY.le _
  rw [norm_mul, norm_mul, norm_mul]
  calc ‖Complex.Gamma w‖ * ‖(Ypar D : ℂ) ^ w‖ * ‖DirichletCharacter.LFunction χ (ρ + w)‖
        * ‖Mr χ D (2 * D) 1 (ρ + w)‖
      ≤ (201 * GammaStrip.CGamma * Real.exp (-|u|)) * Ypar D ^ (1/2 - σ)
        * (600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D * (1 + |u|) ^ 2)
        * ‖Mr χ D (2 * D) 1 (ρ + w)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine mul_le_mul (mul_le_mul hΓ hYw (norm_nonneg _) (by positivity)) hLb
          (norm_nonneg _) (by positivity)
    _ = (201 * GammaStrip.CGamma) * (600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D)
        * Ypar D ^ (1/2 - σ) * ((1 + |u|) ^ 2 * Real.exp (-|u|))
        * ‖Mr χ D (2 * D) 1 (ρ + w)‖ := by ring
    _ ≤ (201 * GammaStrip.CGamma) * (600000 * Ctau * D ^ (201/800 : ℝ) * Real.log D)
        * Ypar D ^ (1/2 - σ) * (8 * Real.exp (-(1/2) * |u|))
        * ‖Mr χ D (2 * D) 1 (ρ + w)‖ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwt ?_) (norm_nonneg _)
        positivity
    _ = Kcls D σ * Real.exp (-(1/2) * |u|) * ‖Mr χ D (2 * D) 1 (ρ + w)‖ := by
        rw [Kcls]; ring
lemma integrable_weight_norm_Mr_pow {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ}
    (hD : 0 < D) {ρ : ℂ} {c : ℝ} (hc : 0 ≤ ρ.re + c) (k : ℕ) :
    Integrable (fun u : ℝ => Real.exp (-(1/2) * |u|)
      * ‖Mr χ D (2 * D) 1 (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖ ^ k) := by
  have hw := integrable_exp_neg_abs_mul (a := 1/2) (by norm_num)
  have hcont : Continuous (fun u : ℝ => Real.exp (-(1/2) * |u|)
      * ‖Mr χ D (2 * D) 1 (ρ + ((c : ℂ) + (u : ℂ) * Complex.I))‖ ^ k) := by
    have h1 : Continuous (fun u : ℝ => Real.exp (-(1/2) * |u|)) := by fun_prop
    exact h1.mul ((continuous_Mr_line χ D (2 * D) ρ c).norm.pow k)
  refine Integrable.mono' (hw.const_mul ((⌊2 * D⌋₊ : ℝ) ^ k)) hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ k
  refine norm_Mr_one_le_card χ hD (by linarith) ?_
  simp [hc]
lemma sq_norm_EctrHalf_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ}
    (hD1 : 1 < D) (hLD : 2 ≤ Real.log D) {σ : ℝ} (hσ : 39/50 ≤ σ) {ρ : ℂ} (hβ : σ ≤ ρ.re)
    (hβ1 : ρ.re ≤ 1) (hDN : (N : ℝ) * (|ρ.im| + 2) ≤ D) :
    ‖EctrHalf χ D (Ypar D) ρ‖ ^ 2
      ≤ (Kcls D σ / (2 * π)) ^ 2 * (4 * ∫ u : ℝ, Real.exp (-(1/2) * |u|)
          * ‖Mr χ D (2 * D) 1 (ρ + (((1/2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hK0 : 0 ≤ Kcls D σ := Kcls_nonneg hD0 (by linarith)
  have hc0 : 0 ≤ ρ.re + (1/2 - ρ.re) := by linarith
  have hint1 := integrable_weight_norm_Mr_pow χ hD0 (ρ := ρ) (c := 1/2 - ρ.re) hc0 1
  have hint2 := integrable_weight_norm_Mr_pow χ hD0 (ρ := ρ) (c := 1/2 - ρ.re) hc0 2
  simp only [pow_one] at hint1
  set m : ℝ → ℝ := fun u =>
    ‖Mr χ D (2 * D) 1 (ρ + (((1/2 - ρ.re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ with hm
  have h1 : ‖EctrHalf χ D (Ypar D) ρ‖
      ≤ Kcls D σ / (2 * π) * ∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u := by
    rw [EctrHalf, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : ‖∫ u : ℝ, ectrInt χ D (2 * D) (Ypar D) 1 ρ (1/2 - ρ.re) u‖
        ≤ ∫ u : ℝ, Kcls D σ * (Real.exp (-(1/2) * |u|) * m u) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => norm_nonneg _)
        (hint1.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
      have := norm_ectrInt_half_le χ hD1 hLD hσ hβ hβ1 hDN u
      rw [hm]
      linarith [this]
    rw [integral_const_mul] at h2
    calc 1 / (2 * π) * ‖∫ u : ℝ, ectrInt χ D (2 * D) (Ypar D) 1 ρ (1/2 - ρ.re) u‖
        ≤ 1 / (2 * π) * (Kcls D σ * ∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Kcls D σ / (2 * π) * ∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u := by ring
  have h3 := sq_integral_weight_le (f := m) (fun u => norm_nonneg _) hint2
  have hI0 : 0 ≤ ∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u :=
    integral_nonneg fun u => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  calc ‖EctrHalf χ D (Ypar D) ρ‖ ^ 2
      ≤ (Kcls D σ / (2 * π) * ∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (Kcls D σ / (2 * π)) ^ 2 * (∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u) ^ 2 := by ring
    _ ≤ (Kcls D σ / (2 * π)) ^ 2 * (4 * ∫ u : ℝ, Real.exp (-(1/2) * |u|) * m u ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
lemma mollifier_mass_le {D : ℝ} (hD : 1 < D) (hL : 40 ≤ Real.log D) :
    ∑ n ∈ Finset.Icc 1 ⌊2 * D⌋₊, (1 + Real.log n ^ 2)
        * ‖(((bvLam D (2 * D) n * (n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ)‖ ^ 2
      ≤ 2 * Real.log D ^ 3 := by
  have hD0 : (0 : ℝ) < D := by linarith
  set M : ℕ := ⌊2 * D⌋₊ with hM
  have hMle : (M : ℝ) ≤ 2 * D := Nat.floor_le (by linarith)
  have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hMR
  have hlogM : Real.log M ≤ Real.log D + 1 := by
    have h1 : Real.log M ≤ Real.log (2 * D) := Real.log_le_log (by linarith) hMle
    have h2 : Real.log (2 * D) = Real.log 2 + Real.log D := Real.log_mul two_ne_zero hD0.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)
      linarith
    linarith
  have hpt : ∀ n ∈ Finset.Icc 1 M, (1 + Real.log n ^ 2)
      * ‖(((bvLam D (2 * D) n * (n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ)‖ ^ 2
      ≤ (1 + Real.log M ^ 2) * ((n : ℝ))⁻¹ := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have hn0 : (0 : ℝ) < n := by linarith
    have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg hnR
    have hlogn : Real.log n ≤ Real.log M := Real.log_le_log hn0 (by exact_mod_cast hn.2)
    have h1 : Real.log n ^ 2 ≤ Real.log M ^ 2 := pow_le_pow_left₀ hlogn0 hlogn 2
    have hlam := abs_bvLam_le_one (z1 := D) (z2 := 2 * D) hD0 (by linarith) n
    have h2 : ‖(((bvLam D (2 * D) n * (n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ)‖ ^ 2 ≤ ((n : ℝ))⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
      have h3 : ((n : ℝ) ^ (-(1/2 : ℝ))) ^ 2 = ((n : ℝ))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
        norm_num
        exact Real.rpow_neg_one _
      rw [h3]
      have h4 : bvLam D (2 * D) n ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hlam
      exact mul_le_of_le_one_left (by positivity) h4
    exact mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  calc ∑ n ∈ Finset.Icc 1 M, (1 + Real.log n ^ 2)
        * ‖(((bvLam D (2 * D) n * (n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ)‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 M, (1 + Real.log M ^ 2) * ((n : ℝ))⁻¹ := Finset.sum_le_sum hpt
    _ = (1 + Real.log M ^ 2) * ((harmonic M : ℚ) : ℝ) := by
        rw [← Finset.mul_sum, harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ (1 + Real.log M ^ 2) * (1 + Real.log M) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log M) (by positivity)
    _ ≤ (1 + (Real.log D + 1) ^ 2) * (1 + (Real.log D + 1)) := by
        have := pow_le_pow_left₀ hlogM0 hlogM 2
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ 2 * Real.log D ^ 3 := by
        have hL2 : 1600 ≤ Real.log D ^ 2 := by nlinarith
        have hL3 : 40 * Real.log D ^ 2 ≤ Real.log D ^ 3 := by
          have : Real.log D ^ 3 = Real.log D * Real.log D ^ 2 := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right hL (by positivity)
        nlinarith
lemma classII_exponent {D : ℝ} (hD : 1 ≤ D) (σ : ℝ) :
    (D ^ (201/800 : ℝ)) ^ 2 * D * (Ypar D ^ (1/2 - σ)) ^ 2 ≤ D ^ ((151/50 : ℝ) * (1 - σ)) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have h1 : (D ^ (201/800 : ℝ)) ^ 2 = D ^ (201/400 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h2 : (Ypar D ^ (1/2 - σ)) ^ 2 = D ^ ((151/100 : ℝ) * (1 - 2 * σ)) := by
    rw [Ypar, ← Real.rpow_natCast, ← Real.rpow_mul hD0.le, ← Real.rpow_mul hD0.le]
    congr 1; push_cast; ring
  rw [h1, h2]
  have h3 : D ^ (201/400 : ℝ) * D * D ^ ((151/100 : ℝ) * (1 - 2 * σ))
      = D ^ ((201/400 : ℝ) + 1 + (151/100 : ℝ) * (1 - 2 * σ)) := by
    rw [Real.rpow_add hD0, Real.rpow_add_one hD0.ne']
  rw [h3]
  exact Real.rpow_le_rpow_of_exponent_le hD (by linarith)
lemma sum_sq_norm_Mr_le {ι : Type*} (d : ℕ) [NeZero d] {D t : ℝ} (hD : D = d * (t + 2))
    (ht : 2 ≤ t) (hL : 40 ≤ Real.log D)
    (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ)
    (hρ : ∀ r ∈ s, |(ρ r).im| ≤ t)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|)
    (u : ℝ) :
    ∑ r ∈ s, ‖Mr (chi r) D (2 * D) 1
        (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
      ≤ 200 * D * (3 + |u|) * (2 * Real.log D ^ 3) := by
  classical
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : 1 < D := by rw [hD]; nlinarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hdD : (d : ℝ) ≤ D := by rw [hD]; nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ,
      a = fun n => (((bvLam D (2 * D) n * (n : ℝ) ^ (-(1/2 : ℝ)) : ℝ)) : ℂ) := ⟨_, rfl⟩
  have hT : 2 ≤ t + |u| := by linarith [abs_nonneg u]
  have hRT : ∀ χ : DirichletCharacter ℂ d,
      ∀ p ∈ (s.filter (fun r => chi r = χ)).image (fun r => (ρ r).im + u), |p| ≤ t + |u| := by
    intro χ p hp
    rw [Finset.mem_image] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    rw [Finset.mem_filter] at hr
    calc |(ρ r).im + u| ≤ |(ρ r).im| + |u| := abs_add_le _ _
      _ ≤ t + |u| := by linarith [hρ r hr.1]
  have hsep' : ∀ χ : DirichletCharacter ℂ d,
      ∀ p ∈ (s.filter (fun r => chi r = χ)).image (fun r => (ρ r).im + u),
      ∀ p' ∈ (s.filter (fun r => chi r = χ)).image (fun r => (ρ r).im + u),
        p ≠ p' → 1 ≤ |p - p'| := by
    intro χ p hp p' hp' hne
    rw [Finset.mem_image] at hp hp'
    obtain ⟨r, hr, rfl⟩ := hp
    obtain ⟨r', hr', rfl⟩ := hp'
    rw [Finset.mem_filter] at hr hr'
    have hrr : r ≠ r' := by rintro rfl; exact hne rfl
    have := hsep r hr.1 r' hr'.1 hrr (hr.2.trans hr'.2.symm)
    calc (1 : ℝ) ≤ |(ρ r).im - (ρ r').im| := this
      _ = |(ρ r).im + u - ((ρ r').im + u)| := by congr 1; ring
  have hMV := LargeValues.mean_value_chars_discrete_family d hd (t + |u|) hT ⌊2 * D⌋₊ a
    (fun χ => (s.filter (fun r => chi r = χ)).image (fun r => (ρ r).im + u)) hRT hsep'
  have hMr : ∀ r ∈ s, ‖Mr (chi r) D (2 * D) 1
      (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
      = ‖∑ n ∈ Finset.Icc 1 ⌊2 * D⌋₊, a n * (chi r) n
          * Complex.exp ((-Real.log n * ((ρ r).im + u) : ℝ) * Complex.I)‖ ^ 2 := by
    intro r _
    congr 2
    rw [Mr_one_eq]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Icc] at hn
    have hre : (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I)).re = 1/2 := by simp
    have him : (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I)).im
        = (ρ r).im + u := by simp
    rw [natCast_cpow_neg_eq hn.1, hre, him, ha]
    push_cast
    ring
  have hLHS : ∑ r ∈ s, ‖Mr (chi r) D (2 * D) 1
      (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
      = ∑ χ : DirichletCharacter ℂ d,
          ∑ p ∈ (s.filter (fun r => chi r = χ)).image (fun r => (ρ r).im + u),
            ‖∑ n ∈ Finset.Icc 1 ⌊2 * D⌋₊, a n * χ n
              * Complex.exp ((-Real.log n * p : ℝ) * Complex.I)‖ ^ 2 := by
    rw [← Finset.sum_fiberwise s chi]
    refine Finset.sum_congr rfl fun χ _ => ?_
    have hinj : Set.InjOn (fun r => (ρ r).im + u) ↑(s.filter (fun r => chi r = χ)) := by
      intro r hr r' hr' heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hr hr'
      by_contra hne
      have h1 := hsep r hr.1 r' hr'.1 hne (hr.2.trans hr'.2.symm)
      have h2 : (ρ r).im = (ρ r').im := by
        have : (ρ r).im + u = (ρ r').im + u := heq
        linarith
      rw [h2, sub_self, abs_zero] at h1
      linarith
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_filter] at hr
    rw [hMr r hr.1, hr.2]
  have hcount : 200 * ((⌊2 * D⌋₊ : ℝ) + d * (t + |u| + 1)) ≤ 200 * D * (3 + |u|) := by
    have hMle : ((⌊2 * D⌋₊ : ℕ) : ℝ) ≤ 2 * D := Nat.floor_le (by linarith)
    have h1 : (d : ℝ) * (t + |u| + 1) ≤ D + D * |u| := by
      have h2 : (d : ℝ) * (t + |u| + 1) = d * (t + 2) + d * |u| - d := by ring
      rw [h2, ← hD]
      nlinarith [abs_nonneg u]
    nlinarith
  have hG : ∑ n ∈ Finset.Icc 1 ⌊2 * D⌋₊, (1 + Real.log n ^ 2) * ‖a n‖ ^ 2
      ≤ 2 * Real.log D ^ 3 := by
    rw [ha]
    exact mollifier_mass_le hD1 hL
  have hG0 : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊2 * D⌋₊, (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 :=
    Finset.sum_nonneg fun n _ => by positivity
  rw [hLHS]
  calc _ ≤ 200 * ((⌊2 * D⌋₊ : ℝ) + d * (t + |u| + 1))
        * ∑ n ∈ Finset.Icc 1 ⌊2 * D⌋₊, (1 + Real.log n ^ 2) * ‖a n‖ ^ 2 := hMV
    _ ≤ 200 * D * (3 + |u|) * (2 * Real.log D ^ 3) :=
        mul_le_mul hcount hG hG0 (by positivity)
theorem sum_sq_EctrHalf_le {ι : Type*} (d : ℕ) [NeZero d] {D t σ : ℝ} (hD : D = d * (t + 2))
    (ht : 2 ≤ t) (hL : 40 ≤ Real.log D) (hσ : 39/50 ≤ σ) (_hσ1 : σ ≤ 1)
    (s : Finset ι) (chi : ι → DirichletCharacter ℂ d) (ρ : ι → ℂ)
    (hρ : ∀ r ∈ s, σ ≤ (ρ r).re ∧ (ρ r).re ≤ 1 ∧ |(ρ r).im| ≤ t)
    (hsep : ∀ r ∈ s, ∀ r' ∈ s, r ≠ r' → chi r = chi r' → 1 ≤ |(ρ r).im - (ρ r').im|) :
    ∑ r ∈ s, ‖EctrHalf (chi r) D (Ypar D) (ρ r)‖ ^ 2
      ≤ 10 ^ 22 * DetectionShift.Ctau ^ 2 * GammaStrip.CGamma ^ 2
          * Real.log D ^ 5 * D ^ ((151/50 : ℝ) * (1 - σ)) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : 1 < D := by rw [hD]; nlinarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hL0 : (0 : ℝ) ≤ Real.log D := by linarith
  have hY := Ypar_pos hD0
  have hCG := GammaStrip.CGamma_pos
  have hCt := Ctau_pos
  have hper : ∀ r ∈ s, ‖EctrHalf (chi r) D (Ypar D) (ρ r)‖ ^ 2
      ≤ (Kcls D σ / (2 * π)) ^ 2 * (4 * ∫ u : ℝ, Real.exp (-(1/2) * |u|)
          * ‖Mr (chi r) D (2 * D) 1
              (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2) := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := hρ r hr
    refine sq_norm_EctrHalf_le (chi r) hD1 (by linarith) hσ h1 h2 ?_
    rw [hD]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hint : ∀ r ∈ s, Integrable (fun u : ℝ => Real.exp (-(1/2) * |u|)
      * ‖Mr (chi r) D (2 * D) 1
          (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2) :=
    fun r _ => integrable_weight_norm_Mr_pow (chi r) hD0 (by linarith) 2
  have hsumint : ∑ r ∈ s, ∫ u : ℝ, Real.exp (-(1/2) * |u|)
      * ‖Mr (chi r) D (2 * D) 1
          (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
      ≤ 12800 * D * Real.log D ^ 3 := by
    rw [← integral_finsetSum s hint]
    have hw4 := integrable_exp_neg_abs_mul (a := 1/4) (by norm_num)
    have hI4 : ∫ u : ℝ, Real.exp (-(1/4) * |u|) = 8 := by
      rw [integral_exp_neg_abs_mul (by norm_num)]; norm_num
    calc ∫ u : ℝ, ∑ r ∈ s, Real.exp (-(1/2) * |u|)
          * ‖Mr (chi r) D (2 * D) 1
              (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
        ≤ ∫ u : ℝ, (1600 * D * Real.log D ^ 3) * Real.exp (-(1/4) * |u|) := by
          refine integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun r _ => by positivity)
            (hw4.const_mul _) (Filter.Eventually.of_forall fun u => ?_)
          dsimp only
          rw [← Finset.mul_sum]
          have hmv := sum_sq_norm_Mr_le d hD ht hL s chi ρ (fun r hr => (hρ r hr).2.2) hsep u
          have hwl := weight_lin_le (abs_nonneg u)
          calc Real.exp (-(1/2) * |u|) * ∑ r ∈ s, ‖Mr (chi r) D (2 * D) 1
                (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2
              ≤ Real.exp (-(1/2) * |u|) * (200 * D * (3 + |u|) * (2 * Real.log D ^ 3)) :=
                mul_le_mul_of_nonneg_left hmv (Real.exp_pos _).le
            _ = 400 * D * Real.log D ^ 3 * ((3 + |u|) * Real.exp (-(1/2) * |u|)) := by ring
            _ ≤ 400 * D * Real.log D ^ 3 * (4 * Real.exp (-(1/4) * |u|)) :=
                mul_le_mul_of_nonneg_left hwl (by positivity)
            _ = (1600 * D * Real.log D ^ 3) * Real.exp (-(1/4) * |u|) := by ring
      _ = (1600 * D * Real.log D ^ 3) * 8 := by rw [integral_const_mul, hI4]
      _ = 12800 * D * Real.log D ^ 3 := by ring
  have hπ : (36 : ℝ) ≤ (2 * π) ^ 2 := by
    have := Real.pi_gt_three
    nlinarith
  have hP := classII_exponent hD1.le σ
  have hKsq : (Kcls D σ / (2 * π)) ^ 2 * (4 * (12800 * D * Real.log D ^ 3))
      ≤ 10 ^ 22 * Ctau ^ 2 * GammaStrip.CGamma ^ 2 * Real.log D ^ 5
          * D ^ ((151/50 : ℝ) * (1 - σ)) := by
    have hKdef : Kcls D σ = 964800000 * (GammaStrip.CGamma * Ctau * Real.log D)
        * (D ^ (201/800 : ℝ) * Ypar D ^ (1/2 - σ)) := by
      rw [Kcls]; ring
    rw [hKdef]
    have hB0 : 0 ≤ GammaStrip.CGamma ^ 2 * Ctau ^ 2 * Real.log D ^ 5 := by positivity
    have hDa : 0 ≤ D ^ (201/800 : ℝ) := Real.rpow_nonneg hD0.le _
    have hYb : 0 ≤ Ypar D ^ (1/2 - σ) := Real.rpow_nonneg hY.le _
    have hP0 : 0 ≤ (D ^ (201/800 : ℝ)) ^ 2 * D * (Ypar D ^ (1/2 - σ)) ^ 2 := by positivity
    have hq0 : 0 ≤ D ^ ((151/50 : ℝ) * (1 - σ)) := Real.rpow_nonneg hD0.le _
    have hπ0 : (0 : ℝ) < (2 * π) ^ 2 := by positivity
    calc (964800000 * (GammaStrip.CGamma * Ctau * Real.log D)
          * (D ^ (201/800 : ℝ) * Ypar D ^ (1/2 - σ)) / (2 * π)) ^ 2
          * (4 * (12800 * D * Real.log D ^ 3))
        = ((964800000 : ℝ) ^ 2 * 51200 / (2 * π) ^ 2)
          * (GammaStrip.CGamma ^ 2 * Ctau ^ 2 * Real.log D ^ 5)
          * ((D ^ (201/800 : ℝ)) ^ 2 * D * (Ypar D ^ (1/2 - σ)) ^ 2) := by
          rw [div_pow]; ring
      _ ≤ ((964800000 : ℝ) ^ 2 * 51200 / 36)
          * (GammaStrip.CGamma ^ 2 * Ctau ^ 2 * Real.log D ^ 5)
          * D ^ ((151/50 : ℝ) * (1 - σ)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hB0) hP hP0 (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hπ
      _ ≤ 10 ^ 22 * Ctau ^ 2 * GammaStrip.CGamma ^ 2 * Real.log D ^ 5
          * D ^ ((151/50 : ℝ) * (1 - σ)) := by
          have hc : ((964800000 : ℝ) ^ 2 * 51200 / 36) ≤ 10 ^ 22 := by norm_num
          have := mul_le_mul_of_nonneg_right hc (mul_nonneg hB0 hq0)
          calc ((964800000 : ℝ) ^ 2 * 51200 / 36)
                * (GammaStrip.CGamma ^ 2 * Ctau ^ 2 * Real.log D ^ 5)
                * D ^ ((151/50 : ℝ) * (1 - σ))
              = ((964800000 : ℝ) ^ 2 * 51200 / 36)
                * ((GammaStrip.CGamma ^ 2 * Ctau ^ 2 * Real.log D ^ 5)
                  * D ^ ((151/50 : ℝ) * (1 - σ))) := by ring
            _ ≤ 10 ^ 22 * ((GammaStrip.CGamma ^ 2 * Ctau ^ 2 * Real.log D ^ 5)
                  * D ^ ((151/50 : ℝ) * (1 - σ))) := this
            _ = 10 ^ 22 * Ctau ^ 2 * GammaStrip.CGamma ^ 2 * Real.log D ^ 5
                * D ^ ((151/50 : ℝ) * (1 - σ)) := by ring
  have hK0 := Kcls_nonneg hD0 hL0 (σ := σ)
  calc ∑ r ∈ s, ‖EctrHalf (chi r) D (Ypar D) (ρ r)‖ ^ 2
      ≤ ∑ r ∈ s, (Kcls D σ / (2 * π)) ^ 2 * (4 * ∫ u : ℝ, Real.exp (-(1/2) * |u|)
          * ‖Mr (chi r) D (2 * D) 1
              (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2) :=
        Finset.sum_le_sum hper
    _ = (Kcls D σ / (2 * π)) ^ 2 * (4 * ∑ r ∈ s, ∫ u : ℝ, Real.exp (-(1/2) * |u|)
          * ‖Mr (chi r) D (2 * D) 1
              (ρ r + (((1/2 - (ρ r).re : ℝ) : ℂ) + (u : ℂ) * Complex.I))‖ ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (Kcls D σ / (2 * π)) ^ 2 * (4 * (12800 * D * Real.log D ^ 3)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumint (by norm_num)) ?_
        positivity
    _ ≤ _ := hKsq
end LoggedDetector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
lemma norm_le_of_sq_le {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (h : z.re ^ 2 + z.im ^ 2 ≤ a ^ 2) :
    ‖z‖ ≤ a := by
  have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  nlinarith [norm_nonneg z]
lemma norm_le_abs_re_add_abs_im (z : ℂ) : ‖z‖ ≤ |z.re| + |z.im| := by
  calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [Complex.re_add_im]
    _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
    _ = |z.re| + |z.im| := by simp
lemma log_ninety_mul_le {X : ℝ} (hX : 2 ≤ X) : Real.log (90 * X) ≤ 8 * Real.log X := by
  have hX0 : (0 : ℝ) < X := by linarith
  have h1 : Real.log (90 * X) = Real.log 90 + Real.log X :=
    Real.log_mul (by norm_num) (ne_of_gt hX0)
  have h27 : (90 : ℝ) ≤ X ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hX 7
    nlinarith
  have h2 : Real.log 90 ≤ Real.log (X ^ 7) := Real.log_le_log (by norm_num) h27
  rw [Real.log_pow] at h2
  have := Real.log_nonneg (by linarith : (1:ℝ) ≤ X)
  push_cast at h2
  linarith
lemma one_div_fourteen_le_log : (1 / 14 : ℝ) ≤ Real.log (14 / 13) := by
  have h := Real.log_le_sub_one_of_pos (x := 13 / 14) (by norm_num)
  have h2 : Real.log (14 / 13 : ℝ) = -Real.log (13 / 14) := by
    rw [← Real.log_inv]; norm_num
  linarith
end Helpers
section Generic
theorem finite_zeros_inter_compact {f : ℂ → ℂ} (hf : Differentiable ℂ f) {w : ℂ}
    (hw : f w ≠ 0) {S : Set ℂ} (hS : IsCompact S) : {s ∈ S | f s = 0}.Finite := by
  have hA : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hcod : f ⁻¹' {0}ᶜ ∈ Filter.codiscrete ℂ := hA.preimage_zero_mem_codiscrete hw
  obtain ⟨hopen, hdiscrete⟩ := mem_codiscrete'.mp hcod
  rw [Set.preimage_compl, compl_compl] at hdiscrete
  rw [Set.preimage_compl] at hopen
  have hzc : IsClosed (f ⁻¹' {0}) := by
    rw [← compl_compl (f ⁻¹' {0})]
    exact hopen.isClosed_compl
  have hset : {s ∈ S | f s = 0} = S ∩ f ⁻¹' {0} := by
    ext s; simp
  rw [hset]
  exact (hS.inter_right hzc).finite (hdiscrete.mono Set.inter_subset_right)
theorem sum_analyticOrderNatAt_le {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hA : AnalyticOnNhd ℂ f (closedBall c (7/4))) (hM : 1 ≤ M)
    (hc : 1/6 ≤ ‖f c‖) (hbd : ∀ z ∈ sphere c (7/4 : ℝ), ‖f z‖ ≤ M)
    {F : Finset ℂ} (hF : ∀ ρ ∈ F, ρ ∈ closedBall c (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 14 * Real.log (6 * M) := by
  have habs74 : |(7/4 : ℝ)| = 7/4 := by norm_num
  have habs138 : |(13/8 : ℝ)| = 13/8 := by norm_num
  have hfc : f c ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; linarith
  have hfc0 : (0:ℝ) < ‖f c‖ := lt_of_lt_of_le (by norm_num) hc
  have hsub : closedBall c (13/8 : ℝ) ⊆ closedBall c (7/4 : ℝ) :=
    closedBall_subset_closedBall (by norm_num)
  have hne_top : ∀ ρ ∈ closedBall c (7/4 : ℝ), analyticOrderAt f ρ ≠ ⊤ := by
    intro ρ hρ htop
    have hev : f =ᶠ[𝓝 ρ] 0 := by
      filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
    have hEq : Set.EqOn f 0 (closedBall c (7/4 : ℝ)) :=
      hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall c (7/4 : ℝ)).isPreconnected hρ hev
    exact hfc (hEq (mem_closedBall_self (by norm_num)))
  have hA74 : AnalyticOnNhd ℂ f (closedBall c |(7/4 : ℝ)|) := by rwa [habs74]
  have hbd' : ∀ z ∈ sphere c |(7/4 : ℝ)|, ‖f z‖ ≤ M := by rwa [habs74]
  have J := hA74.sum_divisor_le (r := 13/8) (R := 7/4)
    (by norm_num) (by norm_num) hM hfc hbd'
  rw [habs138] at J
  have hA138 : AnalyticOnNhd ℂ f (closedBall c (13/8 : ℝ)) := hA.mono hsub
  set D := MeromorphicOn.divisor f (closedBall c (13/8 : ℝ)) with hD
  have hDapply : ∀ ρ ∈ closedBall c (13/8 : ℝ), D ρ = (analyticOrderNatAt f ρ : ℤ) := by
    intro ρ hρ
    rw [hD, MeromorphicOn.AnalyticOnNhd.divisor_apply hA138 hρ,
      ← Nat.cast_analyticOrderNatAt (hne_top ρ (hsub hρ))]
    rfl
  have hDnn : ∀ u : ℂ, 0 ≤ D u := by
    intro u
    by_cases hu : u ∈ closedBall c (13/8 : ℝ)
    · rw [hDapply u hu]; positivity
    · rw [hD, Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hsupp := D.finiteSupport (isCompact_closedBall c (13/8 : ℝ))
  have hkey : (∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) ≤ ∑ᶠ u, D u := by
    have h1 : ∑ᶠ u, D u = ∑ u ∈ F ∪ hsupp.toFinset, D u := by
      apply finsum_eq_sum_of_support_subset
      intro x hx
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inr (hsupp.mem_toFinset.mpr hx)
    have h2 : (∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) = ∑ ρ ∈ F, D ρ :=
      Finset.sum_congr rfl fun ρ hρ => (hDapply ρ (hF ρ hρ)).symm
    have h3 : ∑ ρ ∈ F, D ρ ≤ ∑ u ∈ F ∪ hsupp.toFinset, D u :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
        fun u _ _ => hDnn u
    rw [h2, h1]; exact h3
  have hcast : (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ)
      = ((∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) : ℝ) := by push_cast; rfl
  have hlogpos : (0:ℝ) < Real.log ((7/4) / (13/8)) := by
    have : ((7:ℝ)/4) / (13/8) = 14/13 := by norm_num
    rw [this]; linarith [one_div_fourteen_le_log]
  have hnum : Real.log (M / ‖f c‖) ≤ Real.log (6 * M) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hfc0]
    nlinarith
  have hden : Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) ≤ 14 * Real.log (6 * M) := by
    rcases le_or_gt (Real.log (M / ‖f c‖)) 0 with hle | hgt
    · have h6M : (0:ℝ) ≤ Real.log (6 * M) :=
        Real.log_nonneg (by nlinarith)
      have : Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hlogpos.le
      linarith
    · have h1413 : ((7:ℝ)/4) / (13/8) = 14/13 := by norm_num
      have hb : (1/14 : ℝ) ≤ Real.log ((7/4) / (13/8)) := by
        rw [h1413]; exact one_div_fourteen_le_log
      calc Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8))
          ≤ Real.log (M / ‖f c‖) / (1/14) :=
            div_le_div_of_nonneg_left hgt.le (by norm_num) hb
        _ = 14 * Real.log (M / ‖f c‖) := by ring
        _ ≤ 14 * Real.log (6 * M) := by linarith
  calc (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ)
      = ((∑ ρ ∈ F, (analyticOrderNatAt f ρ : ℤ)) : ℝ) := hcast
    _ ≤ ((∑ᶠ u, D u : ℤ) : ℝ) := by exact_mod_cast hkey
    _ ≤ Real.log (M / ‖f c‖) / Real.log ((7/4) / (13/8)) := J
    _ ≤ 14 * Real.log (6 * M) := hden
end Generic
section ZeroBox
variable {N : ℕ} [NeZero N]
lemma isCompact_box (σ T : ℝ) :
    IsCompact {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
  have hclosed : IsClosed {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} := by
    have h1 : IsClosed {s : ℂ | σ ≤ s.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {s : ℂ | s.re ≤ 1} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {s : ℂ | |s.im| ≤ T} :=
      isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const
    have : {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T}
        = {s : ℂ | σ ≤ s.re} ∩ ({s : ℂ | s.re ≤ 1} ∩ {s : ℂ | |s.im| ≤ T}) := by
      ext s; simp
    rw [this]
    exact h1.inter (h2.inter h3)
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0:ℂ) (|σ| + 1 + |T|))
    hclosed ?_
  intro s hs
  obtain ⟨h1, h2, h3⟩ := hs
  simp only [mem_closedBall, dist_zero_right]
  have hre : |s.re| ≤ |σ| + 1 := by
    rcases abs_cases σ with ⟨hσ, _⟩ | ⟨hσ, _⟩ <;> rcases abs_cases s.re with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      linarith
  have him : |s.im| ≤ |T| := le_trans h3 (le_abs_self T)
  linarith [norm_le_abs_re_add_abs_im s]
def LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) : Set ℂ :=
  {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧ DirichletCharacter.LFunction χ s = 0}
noncomputable def eulerFactor (N : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))
lemma differentiable_eulerFactor (N : ℕ) : Differentiable ℂ (eulerFactor N) := by
  have heq : eulerFactor N = ∏ p ∈ N.primeFactors, fun s : ℂ => (1 - (p : ℂ) ^ (-s)) := by
    funext s
    rw [eulerFactor, Finset.prod_apply]
  rw [heq]
  apply Differentiable.finsetProd
  intro p _
  have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors ‹p ∈ N.primeFactors›).ne_zero
  exact (differentiable_const 1).sub ((differentiable_id.neg).const_cpow (Or.inl hp0))
lemma eulerFactor_ne_zero {N : ℕ} {s : ℂ} (hs : 0 < s.re) : eulerFactor N s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have hp0 : (0:ℝ) < (p:ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [show ((p:ℕ):ℂ) = ((p:ℝ):ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hp0]
    apply Real.rpow_lt_one_of_one_lt_of_neg
    · exact_mod_cast hp2.trans_lt' one_lt_two
    · simpa using hs
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hnorm
  simp at hnorm
theorem finite_LZerosBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    (LZerosBox χ σ T).Finite := by
  have hbox := isCompact_box σ T
  by_cases hχ : χ = 1
  ·
    subst hχ
    have hE : {s ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} | eulerFactor N s = 0}.Finite :=
      finite_zeros_inter_compact (differentiable_eulerFactor N)
        (w := 2) (eulerFactor_ne_zero (by norm_num)) hbox
    have hZ : ({s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T} ∩ riemannZetaZeros).Finite :=
      hbox.inter_riemannZetaZeros_finite
    apply (hE.union hZ).subset
    rintro s ⟨h1, h2, h3, h4, h5⟩
    have hLs : eulerFactor N s * riemannZeta s = 0 := by
      rw [eulerFactor, ← DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta h4]
      exact h5
    rcases mul_eq_zero.mp hLs with h | h
    · exact Or.inl ⟨⟨h1, h2, h3⟩, h⟩
    · exact Or.inr ⟨⟨h1, h2, h3⟩, h⟩
  ·
    have hL2 : DirichletCharacter.LFunction χ 2 ≠ 0 := by
      intro h
      have := one_third_le_norm_LFunction_of_two_le_re χ (s := 2) (by norm_num)
      rw [h, norm_zero] at this
      linarith
    apply (finite_zeros_inter_compact (DirichletCharacter.differentiable_LFunction hχ)
      hL2 hbox).subset
    rintro s ⟨h1, h2, h3, _, h5⟩
    exact ⟨⟨h1, h2, h3⟩, h5⟩
noncomputable def zeroFinset (χ : DirichletCharacter ℂ N) (σ T : ℝ) : Finset ℂ :=
  (finite_LZerosBox χ σ T).toFinset
@[simp] lemma mem_zeroFinset {χ : DirichletCharacter ℂ N} {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ zeroFinset χ σ T ↔
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T ∧ ρ ≠ 1 ∧ DirichletCharacter.LFunction χ ρ = 0 := by
  rw [zeroFinset, Set.Finite.mem_toFinset]
  rfl
noncomputable def zeroCountBox (χ : DirichletCharacter ℂ N) (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ zeroFinset χ σ T, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ
lemma zeroCountBox_mono {χ : DirichletCharacter ℂ N} {σ σ' T : ℝ} (h : σ ≤ σ') :
    zeroCountBox χ σ' T ≤ zeroCountBox χ σ T := by
  apply Finset.sum_le_sum_of_subset
  intro ρ hρ
  rw [mem_zeroFinset] at hρ ⊢
  exact ⟨le_trans h hρ.1, hρ.2⟩
end ZeroBox
section Eta
noncomputable def etaTerm (s : ℂ) (k : ℕ) : ℂ :=
  ((k % 2 : ℕ) : ℂ) * (((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))
noncomputable def etaFun (s : ℂ) : ℂ := ∑' k, etaTerm s k
private lemma norm_etaTerm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖etaTerm s k‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [etaTerm, Nat.zero_mod, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  · have h1 : ‖((k % 2 : ℕ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_natCast]
      exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt k (by norm_num))
    calc ‖etaTerm s k‖
        = ‖((k % 2 : ℕ) : ℂ)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ :=
          norm_mul _ _
      _ ≤ 1 * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) :=
          mul_le_mul h1 (norm_cpow_sub_cpow_le hs hk) (norm_nonneg _) (by norm_num)
      _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_norm_etaTerm {s : ℂ} (hs : 0 < s.re) :
    Summable fun k => ‖etaTerm s k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_etaTerm_le hs)
    ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
lemma norm_etaFun_le {s : ℂ} (hs : 0 < s.re) : ‖etaFun s‖ ≤ ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_etaTerm hs
  calc ‖etaFun s‖ ≤ ∑' k, ‖etaTerm s k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_etaTerm_le hs)
          ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
    _ = ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
        exact Real.tsum_le_of_sum_range_le
          (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) (sum_range_rpow_le hs)
lemma norm_etaFun_le_of_one_quarter_le_re {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖etaFun s‖ ≤ 5 * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by rw [div_le_iff₀ hs0]; linarith
    linarith
  have h2 := norm_etaFun_le hs0
  nlinarith [norm_nonneg s, norm_nonneg (etaFun s)]
private lemma eta_abel {s : ℂ} (hs : s ≠ 0) (M : ℕ) :
    ∑ n ∈ range (M + 1), (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, etaTerm s k) + ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero =>
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs)]
  | succ M ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := etaTerm s)]
      simp only [etaTerm]
      rcases Nat.even_or_odd M with hM | hM
      · have h1 : M % 2 = 0 := Nat.even_iff.mp hM
        have h2 : (M + 1) % 2 = 1 := by omega
        have h3 : (-1 : ℂ) ^ (M + 1 + 1) = 1 :=
          Even.neg_one_pow (Nat.even_iff.mpr (by omega))
        rw [h1, h2, h3]
        push_cast
        ring
      · have h1 : M % 2 = 1 := Nat.odd_iff.mp hM
        have h2 : (M + 1) % 2 = 0 := by omega
        have h3 : (-1 : ℂ) ^ (M + 1 + 1) = -1 :=
          Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        rw [h1, h2, h3]
        push_cast
        ring
private lemma etaFun_eq_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    etaFun s = (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
  have hs0 : 0 < s.re := by linarith
  have hsne : s ≠ 0 := by
    intro h; rw [h] at hs0; simp at hs0
  have hsummable : Summable (fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) := by
    have h := Complex.summable_one_div_nat_cpow.mpr hs
    refine h.congr fun n => ?_
    rw [Complex.cpow_neg, one_div]
  have hzeta : HasSum (fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) (riemannZeta s) := by
    have h1 : riemannZeta s = ∑' n : ℕ, ((n : ℕ) : ℂ) ^ (-s) := by
      rw [zeta_eq_tsum_one_div_nat_cpow hs]
      exact tsum_congr fun n => by rw [Complex.cpow_neg, one_div]
    rw [h1]
    exact hsummable.hasSum
  set Z := riemannZeta s with hZ
  set w := (2:ℂ) ^ (-s) with hw
  have heven : HasSum (fun k : ℕ => ((2 * k : ℕ) : ℂ) ^ (-s)) (w * Z) := by
    have h := hzeta.mul_left w
    have heq : (fun k : ℕ => w * ((k : ℕ) : ℂ) ^ (-s))
        = fun k : ℕ => ((2 * k : ℕ) : ℂ) ^ (-s) := by
      funext k
      have hcast : ((2 * k : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * ((k : ℕ) : ℂ) := by push_cast; ring
      rw [hcast, natCast_mul_natCast_cpow]
      norm_num [hw]
    rwa [heq] at h
  have hoddsummable : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
      intro a b h
      simp only at h
      omega
    exact (hsummable.comp_injective hinj).congr fun k => rfl
  have hodd : HasSum (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s)) (Z - w * Z) := by
    have h := hoddsummable.hasSum
    have hcomb := HasSum.even_add_odd (f := fun n : ℕ => ((n : ℕ) : ℂ) ^ (-s)) heven h
    have huniq := hzeta.unique hcomb
    have hO : ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℂ) ^ (-s) = Z - w * Z := by
      linear_combination -huniq
    rwa [hO] at h
  have hetasum : HasSum (fun n : ℕ => (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s))
      ((1 - 2 * w) * Z) := by
    have he2 : HasSum (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-s))
        (-(w * Z)) := by
      have h := heven.neg
      have heq : (fun k : ℕ => -(((2 * k : ℕ) : ℂ) ^ (-s)))
          = fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * ((2 * k : ℕ) : ℂ) ^ (-s) := by
        funext k
        have hp : (-1 : ℂ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, by ring⟩
        rw [hp]; ring
      rwa [heq] at h
    have ho2 : HasSum (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s))
        (Z - w * Z) := by
      have h := hodd
      have heq : (fun k : ℕ => ((2 * k + 1 : ℕ) : ℂ) ^ (-s))
          = fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * ((2 * k + 1 : ℕ) : ℂ) ^ (-s) := by
        funext k
        have hp : (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
        rw [hp]; ring
      rwa [heq] at h
    have h := HasSum.even_add_odd
      (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s)) he2 ho2
    have heq : -(w * Z) + (Z - w * Z) = (1 - 2 * w) * Z := by ring
    rwa [heq] at h
  have h1 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), (-1 : ℂ) ^ (n + 1) * ((n : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 ((1 - 2 * w) * Z)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hetasum.tendsto_sum_nat
  have h2 : Tendsto (fun M : ℕ => (∑ k ∈ range M, etaTerm s k)
      + ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 ((1 - 2 * w) * Z)) := by
    refine h1.congr fun M => ?_
    exact eta_abel hsne M
  have h3 : Tendsto (fun M : ℕ => ∑ k ∈ range M, etaTerm s k) atTop (𝓝 (etaFun s)) :=
    ((summable_norm_etaTerm hs0).of_norm).hasSum.tendsto_sum_nat
  have h4 : Tendsto (fun M : ℕ => ((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖((M % 2 : ℕ) : ℂ) * ((M : ℕ) : ℂ) ^ (-s)‖ ≤ (M : ℝ) ^ (-s.re) := by
      intro M
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp [Complex.zero_cpow (neg_ne_zero.mpr hsne),
          Real.zero_rpow (ne_of_lt (by linarith : -s.re < 0))]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M : ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM0,
            Complex.neg_re]
        rw [hnn]
        have h1' : ‖((M % 2 : ℕ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_natCast]
          exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt M (by norm_num))
        nlinarith [Real.rpow_nonneg hM0.le (-s.re)]
    have htend : Tendsto (fun M : ℕ => (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      exact hbase.comp tendsto_natCast_atTop_atTop
    exact squeeze_zero_norm hb htend
  have h5 := h3.add h4
  rw [add_zero] at h5
  have hfinal := tendsto_nhds_unique h2 h5
  have h2pow : (2:ℂ) ^ ((1:ℂ) - s) = 2 * w := by
    rw [hw, show (1:ℂ) - s = 1 + (-s) by ring,
      Complex.cpow_add _ _ (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_one]
  rw [h2pow]
  exact hfinal.symm
private lemma differentiableOn_etaFun :
    DifferentiableOn ℂ etaFun {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ etaFun (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := Complex.abs_re_le_norm _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [Complex.sub_re, abs_lt] at h2
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _)
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 : (fun s : ℂ => etaTerm s 0) = fun _ => 0 := by
        funext w
        simp [etaTerm]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.pos_iff_ne_zero.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => etaTerm s k) := by
        unfold etaTerm
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖etaTerm w k‖ ≤ ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_etaTerm_le hwre k
      _ ≤ (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · rw [Nat.cast_zero, Real.zero_rpow (ne_of_lt (by linarith) : -w.re - 1 ≠ 0),
              Real.zero_rpow (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) :=
              Real.rpow_le_rpow_of_exponent_le hk1 (by linarith [hre w hw])
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := Real.rpow_nonneg (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            exact mul_le_mul (hnorm w hw) hrw h3 h4
lemma isPreconnected_rePos_compl_one :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hA : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hB : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hC : IsPreconnected ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1}) :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have hD : IsPreconnected {s : ℂ | 1 < s.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hCA : IsPreconnected (({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im})) := by
    apply IsPreconnected.union ((1/2 : ℂ) + (1/2) * I) _ _ hC hA
    · exact ⟨by simp, by simp; norm_num⟩
    · exact ⟨by simp, by simp⟩
  have hCAB : IsPreconnected ((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) := by
    apply IsPreconnected.union ((1/2 : ℂ) - (1/2) * I) _ _ hCA hB
    · apply Set.mem_union_left
      exact ⟨by simp, by simp; norm_num⟩
    · exact ⟨by simp, by simp⟩
  have hAll : IsPreconnected (((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
      ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) ∪ {s : ℂ | 1 < s.re}) := by
    apply IsPreconnected.union ((2 : ℂ) + I) _ _ hCAB hD
    · apply Set.mem_union_left
      apply Set.mem_union_right
      exact ⟨by simp, by simp⟩
    · show (1:ℝ) < ((2:ℂ) + I).re
      simp
  have hset : {s : ℂ | 0 < s.re ∧ s ≠ 1}
      = ((({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.re < 1})
        ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | 0 < s.im}))
        ∪ ({s : ℂ | 0 < s.re} ∩ {s : ℂ | s.im < 0})) ∪ {s : ℂ | 1 < s.re} := by
    ext s
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_trichotomy s.im 0 with him | him | him
      · exact Or.inl (Or.inr ⟨h1, him⟩)
      · rcases lt_trichotomy s.re 1 with hre | hre | hre
        · exact Or.inl (Or.inl (Or.inl ⟨h1, hre⟩))
        · exact absurd (Complex.ext hre him) h2
        · exact Or.inr hre
      · exact Or.inl (Or.inl (Or.inr ⟨h1, him⟩))
    · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | h1)
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h => by rw [h] at h2; simp at h2⟩
      · exact ⟨by linarith, fun h => by rw [h] at h1; simp at h1⟩
  rw [hset]
  exact hAll
lemma etaFun_eqOn :
    Set.EqOn etaFun (fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
      {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    have hset : {s : ℂ | 0 < s.re ∧ s ≠ 1} = {s : ℂ | 0 < s.re} ∩ {s : ℂ | s ≠ 1} := rfl
    rw [hset]
    exact hopen0.inter h2
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := (2:ℂ))
    ?_ ?_ isPreconnected_rePos_compl_one ?_ ?_
  · exact (differentiableOn_etaFun.analyticOnNhd hopen0).mono (fun s hs => hs.1)
  · apply DifferentiableOn.analyticOnNhd _ hopen
    intro s hs
    have h1 : DifferentiableAt ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) s := by
      have h := ((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
        (Or.inl (by norm_num : (2:ℂ) ≠ 0))
      exact (differentiableAt_const 1).sub (h s)
    exact (h1.mul (differentiableAt_riemannZeta hs.2)).differentiableWithinAt
  · constructor
    · show (0:ℝ) < (2:ℂ).re
      norm_num
    · norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2:ℂ) := by
      have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
      apply ho.mem_nhds
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    exact etaFun_eq_of_one_lt_re hz
lemma etaFun_two_ne_zero : etaFun 2 ≠ 0 := by
  have h2 : (1:ℝ) < (2:ℂ).re := by norm_num
  rw [etaFun_eq_of_one_lt_re h2]
  apply mul_ne_zero
  · have h : (1:ℂ) - 2 = -1 := by norm_num
    rw [h, Complex.cpow_neg_one]
    norm_num
  · intro h
    have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
      (1 : DirichletCharacter ℂ 1) (s := 2) (by norm_num)
    rw [DirichletCharacter.LFunction_modOne_eq, h, norm_zero] at h13
    linarith
lemma analyticOrderAt_etaFun_ne_top {ρ : ℂ} (hρ : 0 < ρ.re) :
    analyticOrderAt etaFun ρ ≠ ⊤ := by
  intro htop
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ etaFun {s : ℂ | 0 < s.re} :=
    differentiableOn_etaFun.analyticOnNhd hopen0
  have hev : etaFun =ᶠ[𝓝 ρ] 0 := by
    filter_upwards [analyticOrderAt_eq_top.mp htop] with z hz using hz
  have hEq : Set.EqOn etaFun 0 {s : ℂ | 0 < s.re} :=
    hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_gt 0).isPreconnected hρ hev
  have h2mem : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  exact etaFun_two_ne_zero (hEq h2mem)
private lemma analyticOrderAt_etaFun_decomp {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderAt etaFun ρ
      = analyticOrderAt (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ
        + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    have h1 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    exact h1.inter h2
  have hmem : ρ ∈ {s : ℂ | 0 < s.re ∧ s ≠ 1} := ⟨hρ, hρ1⟩
  have hev : etaFun =ᶠ[𝓝 ρ] fun s => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact etaFun_eqOn hz
  have hfac : AnalyticAt ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) ρ := by
    have h : Differentiable ℂ (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) :=
      (differentiable_const 1).sub
        (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow
          (Or.inl (by norm_num : (2:ℂ) ≠ 0)))
    exact h.analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hopen1 : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen1.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => (1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta s)
      = (fun s : ℂ => 1 - (2:ℂ) ^ ((1:ℂ) - s)) * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hfac hζ
lemma analyticOrderNatAt_zeta_le_etaFun {ρ : ℂ} (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt riemannZeta ρ ≤ analyticOrderNatAt etaFun ρ := by
  have hle : analyticOrderAt riemannZeta ρ ≤ analyticOrderAt etaFun ρ := by
    rw [analyticOrderAt_etaFun_decomp hρ hρ1]
    exact le_add_self
  exact ENat.toNat_le_toNat hle (analyticOrderAt_etaFun_ne_top hρ)
end Eta
section Disks
lemma disk_re_ge {t₀ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    1/4 ≤ z.re := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  have h := Complex.abs_re_le_norm (z - ((2:ℂ) + t₀ * I))
  have hre : (z - ((2:ℂ) + t₀ * I)).re = z.re - 2 := by simp
  rw [hre] at h
  have := abs_le.mp (le_trans h hz)
  linarith [this.1]
lemma norm_center_le (t₀ : ℝ) : ‖(2:ℂ) + t₀ * I‖ ≤ 2 + |t₀| := by
  calc ‖(2:ℂ) + t₀ * I‖ ≤ ‖(2:ℂ)‖ + ‖(t₀:ℂ) * I‖ := norm_add_le _ _
    _ = 2 + |t₀| := by simp
lemma disk_norm_le {t₀ : ℝ} {z : ℂ} (hz : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :
    ‖z‖ ≤ |t₀| + 15/4 := by
  rw [mem_closedBall, Complex.dist_eq] at hz
  calc ‖z‖ = ‖(z - ((2:ℂ) + t₀ * I)) + ((2:ℂ) + t₀ * I)‖ := by ring_nf
    _ ≤ ‖z - ((2:ℂ) + t₀ * I)‖ + ‖(2:ℂ) + t₀ * I‖ := norm_add_le _ _
    _ ≤ 7/4 + (2 + |t₀|) := add_le_add hz (norm_center_le t₀)
    _ = |t₀| + 15/4 := by ring
lemma re_center (t₀ : ℝ) : ((2:ℂ) + t₀ * I).re = 2 := by simp
theorem sum_ord_LFunction_disk_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) (t₀ : ℝ) {F : Finset ℂ}
    (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)
      ≤ 112 * Real.log (N * (|t₀| + 2)) := by
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ N * (|t₀| + 2) := by nlinarith
  have hA : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ)
      (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) :=
    fun z _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hM : (1:ℝ) ≤ 15 * N * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖DirichletCharacter.LFunction χ ((2:ℂ) + t₀ * I)‖ := by
    have h13 := one_third_le_norm_LFunction_of_two_le_re χ
      (s := (2:ℂ) + t₀ * I) (by rw [re_center])
    linarith
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ),
      ‖DirichletCharacter.LFunction χ z‖ ≤ 15 * N * (|t₀| + 2) := by
    intro z hz
    have hz' : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) := sphere_subset_closedBall hz
    have h1 := norm_LFunction_le_of_one_quarter_le_re χ hχ (disk_re_ge hz')
    have h2 := disk_norm_le hz'
    nlinarith
  have key := sum_analyticOrderNatAt_le hA hM hlow hbd hF
  have hlog : Real.log (6 * (15 * N * (|t₀| + 2))) ≤ 8 * Real.log (N * (|t₀| + 2)) := by
    have h : (6:ℝ) * (15 * N * (|t₀| + 2)) = 90 * (N * (|t₀| + 2)) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
theorem sum_ord_etaFun_disk_le (t₀ : ℝ) {F : Finset ℂ}
    (hF : ∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) :
    (∑ ρ ∈ F, analyticOrderNatAt etaFun ρ : ℝ) ≤ 112 * Real.log (|t₀| + 2) := by
  have ht0 : (0:ℝ) ≤ |t₀| := abs_nonneg t₀
  have hX2 : (2:ℝ) ≤ |t₀| + 2 := by linarith
  have hopen0 : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ etaFun (closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ)) := by
    apply (differentiableOn_etaFun.analyticOnNhd hopen0).mono
    intro z hz
    have := disk_re_ge hz
    show (0:ℝ) < z.re
    linarith
  have hM : (1:ℝ) ≤ 15 * (|t₀| + 2) := by nlinarith
  have hlow : 1/6 ≤ ‖etaFun ((2:ℂ) + t₀ * I)‖ := by
    have hre1 : (1:ℝ) < ((2:ℂ) + t₀ * I).re := by rw [re_center]; norm_num
    rw [etaFun_eq_of_one_lt_re hre1, norm_mul]
    have hζ : 1/3 ≤ ‖riemannZeta ((2:ℂ) + t₀ * I)‖ := by
      have h13 := one_third_le_norm_LFunction_of_two_le_re (N := 1)
        (1 : DirichletCharacter ℂ 1) (s := (2:ℂ) + t₀ * I) (by rw [re_center])
      rwa [DirichletCharacter.LFunction_modOne_eq] at h13
    have hfac : 1/2 ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by
      have hnorm : ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ = 1/2 := by
        have hb : (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))
            = ((2:ℝ):ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I)) := by norm_num
        have hre : ((1:ℂ) - ((2:ℂ) + t₀ * I)).re = -1 := by
          simp
          norm_num
        rw [hb, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0:ℝ) < 2), hre,
          Real.rpow_neg_one]
        norm_num
      calc (1/2 : ℝ) = ‖(1:ℂ)‖ - 1/2 := by simp; norm_num
        _ = ‖(1:ℂ)‖ - ‖(2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := by rw [hnorm]
        _ ≤ ‖1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))‖ := norm_sub_norm_le _ _
    nlinarith [norm_nonneg (1 - (2:ℂ) ^ ((1:ℂ) - ((2:ℂ) + t₀ * I))),
      norm_nonneg (riemannZeta ((2:ℂ) + t₀ * I))]
  have hbd : ∀ z ∈ sphere ((2:ℂ) + t₀ * I) (7/4 : ℝ), ‖etaFun z‖ ≤ 15 * (|t₀| + 2) := by
    intro z hz
    have hz' : z ∈ closedBall ((2:ℂ) + t₀ * I) (7/4 : ℝ) := sphere_subset_closedBall hz
    have h1 := norm_etaFun_le_of_one_quarter_le_re (disk_re_ge hz')
    have h2 := disk_norm_le hz'
    nlinarith
  have key := sum_analyticOrderNatAt_le hA hM hlow hbd hF
  have hlog : Real.log (6 * (15 * (|t₀| + 2))) ≤ 8 * Real.log (|t₀| + 2) := by
    have h : (6:ℝ) * (15 * (|t₀| + 2)) = 90 * (|t₀| + 2) := by ring
    rw [h]
    exact log_ninety_mul_le hX2
  linarith
end Disks
section BoxCount
private lemma round_mem_Icc {T : ℝ} (_hT : 1 ≤ T) {γ : ℝ} (hγ : |γ| ≤ T) :
    round γ ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ := by
  have h1 : |γ - round γ| ≤ 1/2 := abs_sub_round γ
  have h2 : |(round γ : ℝ)| ≤ T + 1/2 := by
    have h0 : (round γ : ℝ) = γ - (γ - round γ) := by ring
    rw [h0]
    calc |γ - (γ - (round γ : ℝ))| ≤ |γ| + |γ - (round γ : ℝ)| := abs_sub _ _
      _ ≤ T + 1/2 := add_le_add hγ h1
  have hceil : T ≤ (⌈T⌉ : ℝ) := Int.le_ceil T
  rw [Finset.mem_Icc]
  constructor
  · have hlow : -(T + 1/2) ≤ (round γ : ℝ) := neg_le_of_abs_le h2
    have hlt : (-(⌈T⌉ : ℝ)) - 1 < (round γ : ℝ) := by linarith
    have hz : -⌈T⌉ - 1 < round γ := by exact_mod_cast hlt
    omega
  · have hup : (round γ : ℝ) ≤ T + 1/2 := le_of_abs_le h2
    have hlt : (round γ : ℝ) < (⌈T⌉ : ℝ) + 1 := by linarith
    have hz : round γ < ⌈T⌉ + 1 := by exact_mod_cast hlt
    omega
private lemma mem_fiber_ball {ρ : ℂ} (h1 : 1/2 ≤ ρ.re) (h2 : ρ.re ≤ 1) :
    ρ ∈ closedBall ((2:ℂ) + (round ρ.im : ℝ) * I) (13/8 : ℝ) := by
  rw [mem_closedBall, Complex.dist_eq]
  apply norm_le_of_sq_le (by norm_num)
  have hre : (ρ - ((2:ℂ) + (round ρ.im : ℝ) * I)).re = ρ.re - 2 := by simp
  have him : (ρ - ((2:ℂ) + (round ρ.im : ℝ) * I)).im = ρ.im - round ρ.im := by simp
  rw [hre, him]
  have ha : |ρ.im - round ρ.im| ≤ 1/2 := abs_sub_round ρ.im
  have hb : (ρ.im - (round ρ.im : ℝ)) ^ 2 ≤ (1/2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  nlinarith
private lemma box_count_core {f : ℂ → ℂ} {A : ℝ} (hA : 1 ≤ A)
    (hdisk : ∀ t₀ : ℝ, ∀ F : Finset ℂ,
      (∀ ρ ∈ F, ρ ∈ closedBall ((2:ℂ) + t₀ * I) (13/8 : ℝ)) →
      (∑ ρ ∈ F, analyticOrderNatAt f ρ : ℝ) ≤ 112 * Real.log (A * (|t₀| + 2)))
    {T : ℝ} (hT : 1 ≤ T) {G : Finset ℂ}
    (hG : ∀ ρ ∈ G, 1/2 ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) :
    (∑ ρ ∈ G, analyticOrderNatAt f ρ : ℝ) ≤ 1120 * T * Real.log (A * (T + 2)) := by
  have hT0 : (0:ℝ) < T := by linarith
  have hA2 : (2:ℝ) ≤ A * (T + 2) := by nlinarith
  have hlogpos : (0:ℝ) ≤ Real.log (A * (T + 2)) := Real.log_nonneg (by linarith)
  have hmaps : ∀ ρ ∈ G, round ρ.im ∈ Finset.Icc (-⌈T⌉) ⌈T⌉ := fun ρ hρ =>
    round_mem_Icc hT (hG ρ hρ).2.2
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun ρ => (analyticOrderNatAt f ρ : ℝ))
  rw [← hfib]
  have hfiber : ∀ k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉,
      (∑ ρ ∈ G.filter (fun ρ => round ρ.im = k), (analyticOrderNatAt f ρ : ℝ))
        ≤ 224 * Real.log (A * (T + 2)) := by
    intro k hk
    have hin : ∀ ρ ∈ G.filter (fun ρ => round ρ.im = k),
        ρ ∈ closedBall ((2:ℂ) + (k : ℝ) * I) (13/8 : ℝ) := by
      intro ρ hρ
      rw [Finset.mem_filter] at hρ
      have hmem := mem_fiber_ball (hG ρ hρ.1).1 (hG ρ hρ.1).2.1
      rwa [hρ.2] at hmem
    have hd := hdisk (k : ℝ) _ hin
    have hkT : |(k : ℝ)| ≤ T + 1 := by
      rw [Finset.mem_Icc] at hk
      have hu : (k : ℝ) ≤ (⌈T⌉ : ℝ) := by exact_mod_cast hk.2
      have hl : (-(⌈T⌉ : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hc : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
      rw [abs_le]
      constructor <;> linarith
    have harg0 : (0:ℝ) < A * (|(k : ℝ)| + 2) := by
      nlinarith [abs_nonneg (k : ℝ)]
    have hlog1 : Real.log (A * (|(k : ℝ)| + 2)) ≤ Real.log (2 * (A * (T + 2))) := by
      apply Real.log_le_log harg0
      nlinarith [abs_nonneg (k : ℝ)]
    have hlog2 : Real.log (2 * (A * (T + 2))) = Real.log 2 + Real.log (A * (T + 2)) :=
      Real.log_mul (by norm_num) (by nlinarith)
    have hlog3 : Real.log 2 ≤ Real.log (A * (T + 2)) :=
      Real.log_le_log (by norm_num) hA2
    linarith
  calc ∑ k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉,
        ∑ ρ ∈ G.filter (fun ρ => round ρ.im = k), (analyticOrderNatAt f ρ : ℝ)
      ≤ ∑ _k ∈ Finset.Icc (-⌈T⌉) ⌈T⌉, (224 * Real.log (A * (T + 2))) :=
        Finset.sum_le_sum hfiber
    _ = ((Finset.Icc (-⌈T⌉) ⌈T⌉).card : ℝ) * (224 * Real.log (A * (T + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * T) * (224 * Real.log (A * (T + 2))) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hnn : (0:ℤ) ≤ 2 * ⌈T⌉ + 1 := by
          have : (1:ℤ) ≤ ⌈T⌉ := by exact_mod_cast (le_trans hT (Int.le_ceil T) : (1:ℝ) ≤ ⌈T⌉)
          omega
        have hcardeq : (Finset.Icc (-⌈T⌉) ⌈T⌉).card = (2 * ⌈T⌉ + 1).toNat := by
          rw [Int.card_Icc]
          congr 1
          ring
        have h0 : ((2 * ⌈T⌉ + 1).toNat : ℤ) = 2 * ⌈T⌉ + 1 := Int.toNat_of_nonneg hnn
        have h2 : ((2 * ⌈T⌉ + 1).toNat : ℝ) = 2 * (⌈T⌉ : ℝ) + 1 := by
          exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h0
        rw [hcardeq, h2]
        have hc : (⌈T⌉ : ℝ) < T + 1 := Int.ceil_lt_add_one T
        linarith
    _ = 1120 * T * Real.log (A * (T + 2)) := by ring
theorem zeroCountBox_le_of_ne_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) {T : ℝ} (hT : 1 ≤ T) :
    (zeroCountBox χ (1/2) T : ℝ) ≤ 1120 * T * Real.log (N * (T + 2)) := by
  have hN1 : (1:ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hcast : (zeroCountBox χ (1/2) T : ℝ)
      = ∑ ρ ∈ zeroFinset χ (1/2) T,
          (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    rw [zeroCountBox]
    push_cast
    rfl
  rw [hcast]
  refine box_count_core hN1 (fun t₀ F hF => sum_ord_LFunction_disk_le χ hχ t₀ hF) hT ?_
  intro ρ hρ
  rw [mem_zeroFinset] at hρ
  exact ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩
private lemma analyticOrderAt_trivChar_decomp {N : ℕ} [NeZero N] {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    analyticOrderAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderAt (eulerFactor N) ρ + analyticOrderAt riemannZeta ρ := by
  have hopen : IsOpen {s : ℂ | s ≠ 1} := isOpen_compl_singleton
  have hev : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)
      =ᶠ[𝓝 ρ] fun s => eulerFactor N s * riemannZeta s := by
    filter_upwards [hopen.mem_nhds hρ1] with z hz
    have h := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hz
    simpa [eulerFactor, DirichletCharacter.LFunctionTrivChar] using h
  have hE : AnalyticAt ℂ (eulerFactor N) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hζ : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta {s : ℂ | s ≠ 1} := fun z hz =>
      (differentiableAt_riemannZeta hz).differentiableWithinAt
    exact hd.analyticAt (hopen.mem_nhds hρ1)
  rw [analyticOrderAt_congr hev]
  have hprod : (fun s : ℂ => eulerFactor N s * riemannZeta s)
      = eulerFactor N * riemannZeta := rfl
  rw [hprod]
  exact analyticOrderAt_mul hE hζ
lemma analyticOrderNatAt_trivChar_eq {N : ℕ} [NeZero N] {ρ : ℂ}
    (hρ : 0 < ρ.re) (hρ1 : ρ ≠ 1) :
    analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N)) ρ
      = analyticOrderNatAt riemannZeta ρ := by
  have hE : AnalyticAt ℂ (eulerFactor N) ρ := (differentiable_eulerFactor N).analyticAt ρ
  have hE0 : analyticOrderAt (eulerFactor N) ρ = 0 :=
    hE.analyticOrderAt_eq_zero.mpr (eulerFactor_ne_zero hρ)
  rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_trivChar_decomp hρ1, hE0,
    zero_add]
theorem zeroCountBox_one_le {T : ℝ} (hT : 1 ≤ T) :
    (zeroCountBox (1 : DirichletCharacter ℂ 1) (1/2) T : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  have hcast : (zeroCountBox (1 : DirichletCharacter ℂ 1) (1/2) T : ℝ)
      = ∑ ρ ∈ zeroFinset (1 : DirichletCharacter ℂ 1) (1/2) T,
          (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ) := by
    rw [zeroCountBox]
    push_cast
    rfl
  rw [hcast]
  have hstep : ∀ ρ ∈ zeroFinset (1 : DirichletCharacter ℂ 1) (1/2) T,
      (analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ : ℝ)
        ≤ (analyticOrderNatAt etaFun ρ : ℝ) := by
    intro ρ hρ
    rw [mem_zeroFinset] at hρ
    have hρre : 0 < ρ.re := by linarith [hρ.1]
    have hord : analyticOrderNatAt (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1)) ρ
        = analyticOrderNatAt riemannZeta ρ := by
      rw [DirichletCharacter.LFunction_modOne_eq]
    rw [hord]
    exact_mod_cast analyticOrderNatAt_zeta_le_etaFun hρre hρ.2.2.2.1
  have hbound : (∑ ρ ∈ zeroFinset (1 : DirichletCharacter ℂ 1) (1/2) T,
      (analyticOrderNatAt etaFun ρ : ℝ)) ≤ 1120 * T * Real.log (1 * (T + 2)) := by
    refine box_count_core le_rfl (fun t₀ F hF => ?_) hT ?_
    · have h := sum_ord_etaFun_disk_le t₀ hF
      rw [one_mul]
      exact h
    · intro ρ hρ
      rw [mem_zeroFinset] at hρ
      exact ⟨hρ.1, hρ.2.1, hρ.2.2.1⟩
  rw [one_mul] at hbound
  exact le_trans (Finset.sum_le_sum hstep) hbound
lemma zeroCountBox_trivChar_eq (N : ℕ) [NeZero N] {σ T : ℝ} (hσ : 0 < σ) :
    zeroCountBox (1 : DirichletCharacter ℂ N) σ T
      = zeroCountBox (1 : DirichletCharacter ℂ 1) σ T := by
  have hsets : zeroFinset (1 : DirichletCharacter ℂ N) σ T
      = zeroFinset (1 : DirichletCharacter ℂ 1) σ T := by
    ext ρ
    rw [mem_zeroFinset, mem_zeroFinset]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [DirichletCharacter.LFunction_modOne_eq]
      have hρre : 0 < ρ.re := lt_of_lt_of_le hσ h1
      have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ
          = (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h4
      rw [hfact] at h5
      rcases mul_eq_zero.mp h5 with h | h
      · exact absurd h (by simpa [eulerFactor] using eulerFactor_ne_zero (N := N) hρre)
      · exact h
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [DirichletCharacter.LFunction_modOne_eq] at h5
      have hfact : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ
          = (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-ρ))) * riemannZeta ρ :=
        DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h4
      rw [hfact, h5, mul_zero]
  rw [zeroCountBox, zeroCountBox, hsets]
  apply Finset.sum_congr rfl
  intro ρ hρ
  rw [mem_zeroFinset] at hρ
  have hρre : 0 < ρ.re := lt_of_lt_of_le hσ hρ.1
  rw [analyticOrderNatAt_trivChar_eq hρre hρ.2.2.2.1,
    DirichletCharacter.LFunction_modOne_eq]
theorem zeroCountBox_trivChar_le {N : ℕ} [NeZero N] {T : ℝ} (hT : 1 ≤ T) :
    (zeroCountBox (1 : DirichletCharacter ℂ N) (1/2) T : ℝ)
      ≤ 1120 * T * Real.log (T + 2) := by
  rw [zeroCountBox_trivChar_eq N (by norm_num : (0:ℝ) < 1/2)]
  exact zeroCountBox_one_le hT
end BoxCount
section Interface
theorem sum_zeroCountBox_le (d : ℕ) [NeZero d] {t : ℝ} (ht : 1 ≤ t) :
    ∑ χ : DirichletCharacter ℂ d, (zeroCountBox χ (1/2) t : ℝ)
      ≤ 1120 * t * d * Real.log (d * (t + 2)) := by
  have hd1 : (1:ℝ) ≤ d := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
  have ht2 : (0:ℝ) < t + 2 := by linarith
  have hlogpos : (0:ℝ) ≤ Real.log (d * (t + 2)) := Real.log_nonneg (by nlinarith)
  have hper : ∀ χ : DirichletCharacter ℂ d,
      (zeroCountBox χ (1/2) t : ℝ) ≤ 1120 * t * Real.log (d * (t + 2)) := by
    intro χ
    by_cases hχ : χ = 1
    · subst hχ
      calc (zeroCountBox (1 : DirichletCharacter ℂ d) (1/2) t : ℝ)
          ≤ 1120 * t * Real.log (t + 2) := zeroCountBox_trivChar_le ht
        _ ≤ 1120 * t * Real.log (d * (t + 2)) := by
            have h1 : Real.log (t + 2) ≤ Real.log (d * (t + 2)) :=
              Real.log_le_log (by linarith) (by nlinarith)
            nlinarith
    · exact zeroCountBox_le_of_ne_one χ hχ ht
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ d)).card : ℝ) ≤ d := by
    have h1 : Nat.card (DirichletCharacter ℂ d) = d.totient :=
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, h1]
    rw [h2]
    exact_mod_cast Nat.totient_le d
  have hconst : (0:ℝ) ≤ 1120 * t * Real.log (d * (t + 2)) := by
    have h0 : (0:ℝ) ≤ 1120 * t := by linarith
    exact mul_nonneg h0 hlogpos
  calc ∑ χ : DirichletCharacter ℂ d, (zeroCountBox χ (1/2) t : ℝ)
      ≤ ∑ _χ : DirichletCharacter ℂ d, (1120 * t * Real.log (d * (t + 2))) :=
        Finset.sum_le_sum fun χ _ => hper χ
    _ = ((Finset.univ : Finset (DirichletCharacter ℂ d)).card : ℝ)
        * (1120 * t * Real.log (d * (t + 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * (1120 * t * Real.log (d * (t + 2))) :=
        mul_le_mul_of_nonneg_right hcard hconst
    _ = 1120 * t * d * Real.log (d * (t + 2)) := by ring
end Interface
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set Metric
open scoped Topology
section Helpers
end Helpers
section ZeroDisk
variable {N : ℕ} [NeZero N]
end ZeroDisk
section Factorization
variable {N : ℕ} [NeZero N]
end Factorization
section AnalyticLog
end AnalyticLog
section BCSchwarz
end BCSchwarz
section Landau
variable {N : ℕ} [NeZero N]
end Landau
section GoodLine
variable {N : ℕ} [NeZero N]
end GoodLine
end Carmichael
end
section
open Complex Finset Metric Filter Carmichael
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Census
end Census
end
section
open Complex Finset Metric
open ArithmeticFunction (vonMangoldt)
open scoped Classical
namespace Carmichael
noncomputable section
section Series
variable {N : ℕ} [NeZero N]
end Series
end
end Carmichael
end
section
namespace Carmichael
open Complex Finset Set Metric intervalIntegral MeasureTheory Filter
open scoped Real Topology Interval
namespace EF
section Elementary
end Elementary
section IntegralHelpers
end IntegralHelpers
section Pigeonhole
end Pigeonhole
section SeriesSide
variable {N : ℕ}
section KerErrBounds
variable {y c T : ℝ}
end KerErrBounds
end SeriesSide
section Interchange
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end Interchange
section GenericDisk
namespace DiskData
variable {f : ℂ → ℂ} {A : ℝ}
end DiskData
end GenericDisk
section RectResidue
end RectResidue
section Strip
end Strip
section Chain
end Chain
section BoxZeros
end BoxZeros
section WeightLemma
end WeightLemma
section SigmaPigeonhole
end SigmaPigeonhole
section LeftEdge
end LeftEdge
section Conjugation
end Conjugation
section HorizEdge
end HorizEdge
section RightEdge
open scoped ArithmeticFunction
variable {N : ℕ} [NeZero N]
end RightEdge
section Instances
variable {N : ℕ} [NeZero N]
end Instances
section Toolkit
end Toolkit
section AssemblyNeOne
variable {N : ℕ} [NeZero N]
end AssemblyNeOne
section GFun
end GFun
section EtaZeta
end EtaZeta
section SinBound
end SinBound
section AssemblyZeta
end AssemblyZeta
section Combined
open scoped Classical
end Combined
end EF
end Carmichael
end
section
namespace Carmichael
namespace Representatives
open Complex Finset Metric
open scoped Classical
noncomputable section
variable {d : ℕ} [NeZero d]
end
end Representatives
end Carmichael
end
section
namespace Carmichael
end Carmichael
end
section
namespace Carmichael
namespace LoggedDensity
open Complex Finset Metric
open LoggedDetector

open scoped Classical
noncomputable section
section Scale
variable {d : ℕ} [NeZero d]
lemma one_le_d : (1 : ℝ) ≤ d := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)
lemma four_le_scale {t : ℝ} (ht : 2 ≤ t) : (4 : ℝ) ≤ (d : ℝ) * (t + 2) := by
  have := one_le_d (d := d)
  nlinarith
lemma one_lt_log_four : (1 : ℝ) < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith
lemma one_lt_log_scale {t : ℝ} (ht : 2 ≤ t) : 1 < Real.log ((d : ℝ) * (t + 2)) :=
  lt_of_lt_of_le one_lt_log_four (Real.log_le_log (by norm_num) (four_le_scale ht))
end Scale
section Thinning
variable {d : ℕ} [NeZero d]
end Thinning
section ClassI
end ClassI
theorem logged_density_small (d : ℕ) [NeZero d] {σ t : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    (ht : 2 ≤ t) (hL : Real.log ((d : ℝ) * (t + 2)) < 40) :
    ∑ χ : DirichletCharacter ℂ d, (zeroCountBox χ σ t : ℝ)
      ≤ 10 ^ 27 * DetectionShift.Ctau ^ 2 * GammaStrip.CGamma ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
  have hD4 := four_le_scale (d := d) ht
  have h𝓛1 := one_lt_log_scale (d := d) ht
  have hd1 := one_le_d (d := d)
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have hmono : ∑ χ : DirichletCharacter ℂ d, (zeroCountBox χ σ t : ℝ)
      ≤ ∑ χ : DirichletCharacter ℂ d, (zeroCountBox χ (1/2) t : ℝ) :=
    Finset.sum_le_sum fun χ _ => by
      exact_mod_cast zeroCountBox_mono (χ := χ) (T := t) (by linarith : (1/2 : ℝ) ≤ σ)
  have hI6 := Carmichael.sum_zeroCountBox_le d (by linarith : (1 : ℝ) ≤ t)
  have hDexp : (d : ℝ) * (t + 2) < Real.exp 40 := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < (d : ℝ) * (t + 2))]
    exact Real.exp_lt_exp.mpr hL
  have hexp40 : Real.exp 40 ≤ (2.72 : ℝ) ^ 40 := by
    have := Real.exp_one_lt_d9
    calc Real.exp 40 = (Real.exp 1) ^ 40 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 2.72 ^ 40 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 40
  have hlhs : ∑ χ : DirichletCharacter ℂ d, (zeroCountBox χ σ t : ℝ) ≤ 10 ^ 27 := by
    have h1 : 1120 * t * d * Real.log ((d : ℝ) * (t + 2)) ≤ 1120 * ((d : ℝ) * (t + 2)) * 40 := by
      have hdt : t * d ≤ (d : ℝ) * (t + 2) := by nlinarith
      have h0 : (0 : ℝ) ≤ 1120 * t * d := by positivity
      have hlog0 : (0 : ℝ) ≤ Real.log ((d : ℝ) * (t + 2)) := by linarith
      nlinarith
    have h2 : (1120 : ℝ) * ((d : ℝ) * (t + 2)) * 40 ≤ 1120 * 2.72 ^ 40 * 40 := by nlinarith
    have h3 : (1120 : ℝ) * 2.72 ^ 40 * 40 ≤ 10 ^ 27 := by norm_num
    linarith
  have hrhs : (10 : ℝ) ^ 27 ≤ 10 ^ 27 * DetectionShift.Ctau ^ 2 * GammaStrip.CGamma ^ 2
      * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ 14 := by
    have hCG1 : 1 ≤ GammaStrip.CGamma := by rw [GammaStrip.CGamma_def]; norm_num
    have hCτ1 := DetectionShift.one_le_Ctau
    have hK : 1 ≤ DetectionShift.Ctau ^ 2 * GammaStrip.CGamma ^ 2
        * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ)) * Real.log ((d : ℝ) * (t + 2)) ^ 14 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCτ1) (one_le_pow₀ hCG1))
          (Real.one_le_rpow (by linarith) (by nlinarith)))
        (one_le_pow₀ h𝓛1.le)
    calc (10 : ℝ) ^ 27 = 10 ^ 27 * 1 := by ring
      _ ≤ 10 ^ 27 * (DetectionShift.Ctau ^ 2 * GammaStrip.CGamma ^ 2
          * ((d : ℝ) * (t + 2)) ^ ((151/50 : ℝ) * (1 - σ))
          * Real.log ((d : ℝ) * (t + 2)) ^ 14) := mul_le_mul_of_nonneg_left hK (by norm_num)
      _ = _ := by ring
  linarith
end
end LoggedDensity
end Carmichael
end
namespace Carmichael
open Classical in
lemma zcb_eq_finsum' {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (σ T : ℝ) :
    zeroCountBox χ σ T = ∑ᶠ ρ ∈ {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0}, analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ := by
  have hfin : Set.Finite {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ |s.im| ≤ T ∧ s ≠ 1 ∧
      DirichletCharacter.LFunction χ s = 0} := finite_LZerosBox χ σ T
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  all_goals rfl
end Carmichael
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  ⟨Carmichael.DetectionShift.Ctau, Carmichael.DetectionShift.one_le_Ctau,
    @Carmichael.LoggedDetector.sum_sq_EctrHalf_le,
    fun d _ {σ t} hσ hσ1 ht hL => by
      simpa only [Carmichael.zcb_eq_finsum', Carmichael.GammaStrip.CGamma] using
        Carmichael.LoggedDensity.logged_density_small d hσ hσ1 ht hL⟩
