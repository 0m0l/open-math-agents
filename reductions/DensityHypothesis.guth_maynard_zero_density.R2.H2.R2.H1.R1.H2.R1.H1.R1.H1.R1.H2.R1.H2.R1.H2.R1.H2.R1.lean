import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex MeasureTheory

/-- Classical fourth moment on an initial interval. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) ≤ C * T ^ (1 + η)

/-- Smoothed bound with a fixed transition profile and a slightly wider twist range.
The intended analytic input is Hughes and Young, Theorem 1.1 (arXiv:0709.2345),
with transition scale proportional to X^(19/20). -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 40 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → 2 ≤ a * b →
    ((a * b : ℕ) : ℝ) ≤ X ^ (1 / 19 : ℝ) →
    ‖∫ t in X..(2 * X), ((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) * (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))‖ ≤
      C * X ^ (1 + η) / Real.sqrt ((a * b : ℕ) : ℝ)

/-- Untwisted fourth moment on intervals of the transition width at dyadic height.
The estimate follows from an untwisted smooth majorant supported on an interval
of comparable length, with the same transition scale as in the twisted bound. -/
def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 40 → ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X →
    ∀ Y : ℝ, X ≤ Y → Y + (X ^ (19 / 20 : ℝ) / 4) ≤ 2 * X →
    ∫ t in Y..(Y + (X ^ (19 / 20 : ℝ) / 4)), (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) ≤ C * X ^ (19 / 20 + η)

section

private theorem continuous_fourth : Continuous (fun t : ℝ => (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4)) := by
  have hz : Continuous (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hn : (1 / 2 : ℂ) + I * (t : ℂ) ≠ 1 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [Complex.add_re, Complex.mul_re] at hr
    exact ContinuousAt.comp (g := riemannZeta)
      (f := fun u : ℝ => (1 / 2 : ℂ) + I * (u : ℂ))
      (differentiableAt_riemannZeta hn).continuousAt (by fun_prop)
  exact hz.norm.pow 4

private theorem continuous_twisted (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Continuous (fun t : ℝ => (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  have haC : Continuous (fun t : ℝ => (a : ℂ) ^ (I * (t : ℂ))) :=
    (continuous_id.const_cpow (Or.inl ha')).comp (by fun_prop)
  have hbC : Continuous (fun t : ℝ => (b : ℂ) ^ (-(I * (t : ℂ)))) :=
    (continuous_id.const_cpow (Or.inl hb')).comp (by fun_prop)
  exact (Complex.continuous_ofReal.comp continuous_fourth).mul (haC.mul hbC)

private theorem norm_twisted (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (t : ℝ) :
    ‖(((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))‖ = (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) := by
  have hf : 0 ≤ (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) := by positivity
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hf,
    Complex.norm_natCast_cpow_of_pos (by omega), Complex.norm_natCast_cpow_of_pos (by omega)]
  simp

private theorem weight_bounds (X t : ℝ) : 0 ≤ (Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4))) ∧ (Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4))) ≤ 1 := by
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)⟩

private theorem width_bounds {X : ℝ} (hX : 2 ≤ X) : 0 < (X ^ (19 / 20 : ℝ) / 4) ∧ (X ^ (19 / 20 : ℝ) / 4) ≤ X / 4 := by
  refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (by norm_num)⟩
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) (by norm_num : (19 / 20 : ℝ) ≤ 1))

private theorem sharp_of_smooth (η : ℝ) (hη : 0 < η) (hηmax : η ≤ 1 / 40)
    (h₂ : H2) (h₃ : H3) :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℝ, 2 ≤ X → ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      Nat.Coprime a b → 2 ≤ a * b → ((a * b : ℕ) : ℝ) ≤ X ^ (1 / 19 : ℝ) →
      ‖∫ t in X..(2 * X), (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))‖ ≤ D * X ^ (1 + η) / Real.sqrt ((a * b : ℕ) : ℝ) := by
  obtain ⟨B, hB, smooth⟩ := h₂ η hη hηmax
  obtain ⟨C, hC, short⟩ := h₃ η hη hηmax
  refine ⟨B + 2 * C, by positivity, ?_⟩
  intro X hX a b ha hb hcop hab hrange
  let f := fun t : ℝ => (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))
  let g := fun t => ((Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)) : ℝ) : ℂ) * f t
  let L := X + (X ^ (19 / 20 : ℝ) / 4)
  let R := 2 * X - (X ^ (19 / 20 : ℝ) / 4)
  obtain ⟨hw, hw'⟩ := width_bounds hX
  have hXL : X ≤ L := by dsimp [L]; linarith
  have hLR : L ≤ R := by dsimp [L, R]; linarith
  have hRX : R ≤ 2 * X := by dsimp [R]; linarith
  have hf : Continuous f := continuous_twisted a b ha hb
  have hwcont : Continuous (fun t : ℝ => (Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4)))) := by
    exact (Real.smoothTransition.contDiff (n := 0)).continuous.comp (by fun_prop) |>.mul
      ((Real.smoothTransition.contDiff (n := 0)).continuous.comp (by fun_prop))
  have hg : Continuous g := (Complex.continuous_ofReal.comp hwcont).mul hf
  have he : Continuous (fun t => f t - g t) := hf.sub hg
  have hedge (u v : ℝ) (huv : u ≤ v) :
      ‖∫ t in u..v, f t - g t‖ ≤ ∫ t in u..v, (‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4) := by
    refine (intervalIntegral.norm_integral_le_integral_norm huv).trans ?_
    apply intervalIntegral.integral_mono_on huv (he.norm.intervalIntegrable u v)
      (continuous_fourth.intervalIntegrable u v)
    intro t _
    have hwt := weight_bounds X t
    have heq : f t - g t = ((1 - (Real.smoothTransition ((t - X) / (X ^ (19 / 20 : ℝ) / 4)) *
        Real.smoothTransition ((2 * X - t) / (X ^ (19 / 20 : ℝ) / 4))) : ℝ) : ℂ) * f t := by
      dsimp only [g]
      push_cast
      ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hwt.2), norm_twisted a b ha hb t]
    exact mul_le_of_le_one_left (by positivity) (by linarith [hwt.1])
  have hmiddle : ∫ t in L..R, f t - g t = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hLR] at ht
    have hleft : 1 ≤ (t - X) / (X ^ (19 / 20 : ℝ) / 4) := (le_div_iff₀ hw).mpr (by dsimp [L] at ht; linarith [ht.1])
    have hright : 1 ≤ (2 * X - t) / (X ^ (19 / 20 : ℝ) / 4) := (le_div_iff₀ hw).mpr (by dsimp [R] at ht; linarith [ht.2])
    simp [g, Real.smoothTransition.one_of_one_le hleft,
      Real.smoothTransition.one_of_one_le hright]
  have hleft := (hedge X L hXL).trans (short X hX X le_rfl (hLR.trans hRX))
  have hend : R + (X ^ (19 / 20 : ℝ) / 4) = 2 * X := by dsimp [R]; ring
  have hright : ‖∫ t in R..(2 * X), f t - g t‖ ≤ C * X ^ (19 / 20 + η) := by
    refine (hedge R (2 * X) hRX).trans ?_
    simpa only [hend] using short X hX R (hXL.trans hLR) (by rw [hend])
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable (μ := volume) X L) (he.intervalIntegrable (μ := volume) L R)
  have hsplit' := intervalIntegral.integral_add_adjacent_intervals
    (he.intervalIntegrable (μ := volume) X R) (he.intervalIntegrable (μ := volume) R (2 * X))
  rw [hmiddle, add_zero] at hsplit
  rw [← hsplit] at hsplit'
  have hdiff : ‖(∫ t in X..(2 * X), f t) - ∫ t in X..(2 * X), g t‖ ≤
      2 * C * X ^ (19 / 20 + η) := by
    rw [← intervalIntegral.integral_sub (hf.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _),
      ← hsplit']
    exact (norm_add_le _ _).trans (by linarith only [hleft, hright])
  let n : ℝ := ((a * b : ℕ) : ℝ)
  have hn : 0 < n := by dsimp only [n]; exact_mod_cast (by omega : 0 < a * b)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsrange : Real.sqrt n ≤ X ^ (1 / 38 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow hn.le hrange (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [← Real.rpow_mul (by linarith : 0 ≤ X)]
    norm_num
  have hexp : X ^ (19 / 20 + η) * Real.sqrt n ≤ X ^ (1 + η) := by
    refine (mul_le_mul_of_nonneg_left hsrange (by positivity)).trans ?_
    rw [← Real.rpow_add (by linarith : 0 < X)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    linarith
  have hsmooth := smooth X hX a b ha hb hcop hab hrange
  have herr : 2 * C * X ^ (19 / 20 + η) ≤ 2 * C * X ^ (1 + η) / Real.sqrt n := by
    rw [le_div_iff₀ hs, mul_assoc]
    exact mul_le_mul_of_nonneg_left hexp (by positivity)
  calc
    ‖∫ t in X..(2 * X), f t‖ ≤
        ‖(∫ t in X..(2 * X), f t) - ∫ t in X..(2 * X), g t‖ +
          ‖∫ t in X..(2 * X), g t‖ := by
      exact (norm_le_insert'
        (∫ t in X..(2 * X), f t) (∫ t in X..(2 * X), g t)).trans_eq (add_comm _ _)
    _ ≤ 2 * C * X ^ (1 + η) / Real.sqrt n + B * X ^ (1 + η) / Real.sqrt n :=
      add_le_add (hdiff.trans herr) hsmooth
    _ = _ := by ring

theorem main : H1 → H2 → H3 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ η hη hηmax
  obtain ⟨C, hC, initial⟩ := h₁ η hη
  obtain ⟨D, hD, sharp⟩ := sharp_of_smooth η hη hηmax h₂ h₃
  let p := 1 + η
  have hp : 1 ≤ p := by dsimp [p]; linarith
  refine ⟨C * (2 : ℝ) ^ p + D, by positivity, ?_⟩
  intro T hT a b ha hb hcop hab _ hTn
  let n : ℝ := ((a * b : ℕ) : ℝ)
  have hn : 2 ≤ n := by dsimp only [n]; exact_mod_cast hab
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  -- Below the cutoff, the untwisted bound absorbs the factor sqrt(n).
  let M := n ^ 19
  have hnM : n ≤ M := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : 1 ≤ n) (by decide : (1 : ℕ) ≤ 19))
  have hM : 2 ≤ M := hn.trans hnM
  let f := fun t : ℝ => (((‖riemannZeta ((1 / 2 : ℂ) + I * (t : ℂ))‖ ^ 4 : ℝ) : ℂ) * ((a : ℂ) ^ (I * (t : ℂ)) * (b : ℂ) ^ (-(I * (t : ℂ)))))
  have hf : Continuous f := continuous_twisted a b ha hb
  let A := C * (2 * M) ^ p
  -- Repeated halving sums the dyadic estimates above the cutoff.
  have estimate : ∀ k : ℕ, ∀ U : ℝ, 2 ≤ U → U ≤ (2 : ℝ) ^ k →
      ‖∫ t in (0 : ℝ)..U, f t‖ ≤ A + D * U ^ p / Real.sqrt n := by
    intro k
    induction k with
    | zero =>
      intro U hU hk
      norm_num at hk
      linarith
    | succ k ih =>
      intro U hU hk
      by_cases hsmall : U ≤ 2 * M
      · have htriv : ‖∫ t in (0 : ℝ)..U, f t‖ ≤ C * U ^ p := by
          refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
          simp only [f, norm_twisted a b ha hb]
          exact initial U hU
        have hUA : C * U ^ p ≤ A :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hsmall (by linarith)) hC.le
        exact htriv.trans (hUA.trans (le_add_of_nonneg_right (by positivity)))
      · let X := U / 2
        have hMX : M ≤ X := by dsimp [X]; linarith
        have hX : 2 ≤ X := hM.trans hMX
        have hXU : 2 * X = U := by dsimp [X]; ring
        have hXk : X ≤ (2 : ℝ) ^ k := by rw [pow_succ] at hk; dsimp [X]; linarith
        have hnX : n ≤ X ^ (1 / 19 : ℝ) := by
          have h := Real.rpow_le_rpow (by positivity : 0 ≤ M) hMX (by norm_num : (0 : ℝ) ≤ 1 / 19)
          dsimp [M] at h
          rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ n),
            show ((19 : ℕ) : ℝ) * (1 / 19) = 1 by norm_num, Real.rpow_one] at h
        have hblock := sharp X hX a b ha hb hcop hab hnX
        rw [hXU] at hblock
        have hpow : X ^ p + X ^ p ≤ U ^ p := by
          rw [← hXU, Real.mul_rpow (by norm_num) (by linarith : 0 ≤ X), ← two_mul]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable (μ := volume) 0 X) (hf.intervalIntegrable (μ := volume) X U)]
        refine (norm_add_le _ _).trans ((add_le_add (ih X hX hXk) hblock).trans ?_)
        change A + D * X ^ p / Real.sqrt n + D * X ^ p / Real.sqrt n ≤ _
        calc
          _ = A + D * (X ^ p + X ^ p) / Real.sqrt n := by ring
          _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hD.le) hs.le) A
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
  have hnt : n ^ 20 ≤ T := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ n) hTn 20
    have hexp : (T ^ (1 / 20 : ℝ)) ^ 20 = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ T)]
      norm_num
    exact h.trans_eq hexp
  have hsn : Real.sqrt n ≤ n ^ p := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hmulp : M ^ p * n ^ p ≤ T ^ p := by
    rw [← Real.mul_rpow (by positivity : 0 ≤ M) (by linarith : 0 ≤ n)]
    exact Real.rpow_le_rpow (by positivity) (by simpa only [M, ← pow_succ] using hnt) (by linarith)
  have hA : A ≤ C * (2 : ℝ) ^ p * T ^ p / Real.sqrt n := by
    rw [le_div_iff₀ hs]
    unfold A
    rw [Real.mul_rpow (by norm_num) (by positivity : 0 ≤ M)]
    calc
      _ = C * (2 : ℝ) ^ p * (M ^ p * Real.sqrt n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hsn (by positivity)).trans hmulp) (by positivity)
  calc
    ‖∫ t in (0 : ℝ)..T, f t‖ ≤ A + D * T ^ p / Real.sqrt n := estimate k T hT hk.le
    _ ≤ C * (2 : ℝ) ^ p * T ^ p / Real.sqrt n + D * T ^ p / Real.sqrt n :=
      add_le_add_left hA _
    _ = _ := by ring

end

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
