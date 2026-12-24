import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1: Ramanujan congruences mod 5 and 7 via Serre derivatives of E4 and E6, the discriminant identity and the pentagonal product
-- Credit: @jacobtop-tcg

namespace OMA.RTC

open PowerSeries.WithPiTopology
open scoped UpperHalfPlane Real MatrixGroups ModularForm Topology

/-! Part A: formal identities to congruences. -/

noncomputable def e2c (n : ℕ) : ℤ := if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℤ)
noncomputable def e4c (n : ℕ) : ℤ := if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℤ)
noncomputable def e6c (n : ℕ) : ℤ := if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℤ)

noncomputable def P2 : PowerSeries ℤ := PowerSeries.mk e2c
noncomputable def P4 : PowerSeries ℤ := PowerSeries.mk e4c
noncomputable def P6 : PowerSeries ℤ := PowerSeries.mk e6c

noncomputable def thZ (f : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (n : ℤ) * PowerSeries.coeff n f

theorem cP2 (n : ℕ) : PowerSeries.coeff n P2 = e2c n := PowerSeries.coeff_mk _ _
theorem cP4 (n : ℕ) : PowerSeries.coeff n P4 = e4c n := PowerSeries.coeff_mk _ _
theorem cP6 (n : ℕ) : PowerSeries.coeff n P6 = e6c n := PowerSeries.coeff_mk _ _
theorem cthZ (P : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (thZ P) = (n : ℤ) * PowerSeries.coeff n P := PowerSeries.coeff_mk _ _

theorem e2c0 : e2c 0 = 1 := by unfold e2c; simp
theorem e4c0 : e4c 0 = 1 := by unfold e4c; simp
theorem e6c0 : e6c 0 = 1 := by unfold e6c; simp

theorem ne4 (n : ℕ) : (n : ℤ) * e4c n = 240 * n * (ArithmeticFunction.sigma 3 n : ℤ) := by
  unfold e4c
  split_ifs with h
  · subst h; simp
  · ring

theorem ne6 (n : ℕ) : (n : ℤ) * e6c n = -504 * n * (ArithmeticFunction.sigma 5 n : ℤ) := by
  unfold e6c
  split_ifs with h
  · subst h; simp
  · ring

theorem sig5 (n : ℕ) :
    (5 : ℤ) ∣ (ArithmeticFunction.sigma 5 n : ℤ) - (ArithmeticFunction.sigma 1 n : ℤ) := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h : (((ArithmeticFunction.sigma 5 n : ℕ) : ℤ) : ZMod 5) =
      (((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) : ZMod 5) := by
    simp only [ArithmeticFunction.sigma_apply, pow_one]
    push_cast
    first
      | exact Finset.sum_congr rfl fun d _ => ZMod.pow_card (p := 5) _
      | simp [ZMod.pow_card]
  have h2 : ((((ArithmeticFunction.sigma 5 n : ℕ) : ℤ) - ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) : ℤ) :
      ZMod 5) = 0 := by
    rw [Int.cast_sub, h, sub_self]
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h2

theorem mapz {p : ℕ} [NeZero p] {P : PowerSeries ℤ} (h : ∀ n, (p : ℤ) ∣ PowerSeries.coeff n P) :
    PowerSeries.map (Int.castRingHom (ZMod p)) P = 0 := by
  ext n
  simp only [PowerSeries.coeff_map, map_zero, Int.coe_castRingHom]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h n

theorem d5_P4 (n : ℕ) : (5 : ℤ) ∣ PowerSeries.coeff n (P4 - 1) := by
  rw [map_sub, PowerSeries.coeff_one, cP4]
  unfold e4c
  split_ifs with h
  · simp
  · rw [sub_zero]; exact Dvd.dvd.mul_right (by norm_num) _

theorem d5_D (n : ℕ) : (5 : ℤ) ∣ PowerSeries.coeff n (P2 - P6) := by
  rw [map_sub, cP2, cP6]
  unfold e2c e6c
  split_ifs with h
  · simp
  · obtain ⟨b, hb⟩ := sig5 n
    exact Dvd.intro (504 * b + 96 * (ArithmeticFunction.sigma 1 n : ℤ))
      (by linear_combination (-504) * hb)

theorem d7_P6 (n : ℕ) : (7 : ℤ) ∣ PowerSeries.coeff n (P6 - 1) := by
  rw [map_sub, PowerSeries.coeff_one, cP6]
  unfold e6c
  split_ifs with h
  · simp
  · rw [sub_zero]; exact Dvd.dvd.mul_right (by norm_num) _

theorem d7_th (n : ℕ) : (7 : ℤ) ∣ PowerSeries.coeff n (thZ P6) := by
  rw [cthZ, cP6, ne6]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (by norm_num) _) _

theorem m5_P4 : PowerSeries.map (Int.castRingHom (ZMod 5)) P4 = 1 := by
  have h := mapz (p := 5) (P := P4 - 1) (fun n => by exact_mod_cast d5_P4 n)
  rw [map_sub, map_one] at h
  exact sub_eq_zero.mp h

theorem m5_D : PowerSeries.map (Int.castRingHom (ZMod 5)) P2 =
    PowerSeries.map (Int.castRingHom (ZMod 5)) P6 := by
  have h := mapz (p := 5) (P := P2 - P6) (fun n => by exact_mod_cast d5_D n)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

theorem m7_P6 : PowerSeries.map (Int.castRingHom (ZMod 7)) P6 = 1 := by
  have h := mapz (p := 7) (P := P6 - 1) (fun n => by exact_mod_cast d7_P6 n)
  rw [map_sub, map_one] at h
  exact sub_eq_zero.mp h

theorem m7_th : PowerSeries.map (Int.castRingHom (ZMod 7)) (thZ P6) = 0 :=
  mapz (p := 7) (fun n => by exact_mod_cast d7_th n)

theorem mod5 (I1 : PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ = P4 ^ 3 - P6 ^ 2)
    (I2 : PowerSeries.C (2 : ℤ) * thZ P6 = P2 * P6 - P4 * P4) (n : ℕ) :
    (RamanujanTau.τ n : ZMod 5) = n * (ArithmeticFunction.sigma 1 n : ZMod 5) := by
  have e : PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ + PowerSeries.C (2 : ℤ) * thZ P6 =
      P4 ^ 2 * (P4 - 1) + P6 * (P2 - P6) := by
    linear_combination I1 + I2
  have hm : PowerSeries.map (Int.castRingHom (ZMod 5))
      (PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ + PowerSeries.C (2 : ℤ) * thZ P6) = 0 := by
    rw [e]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, m5_P4, m5_D]
    ring
  have c := congrArg (PowerSeries.coeff n) hm
  rw [PowerSeries.coeff_map, map_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
    map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, cthZ, cP6, ne6] at c
  obtain ⟨a, ha⟩ := c
  push_cast at ha
  obtain ⟨b, hb⟩ := sig5 n
  have key : (5 : ℤ) ∣ PowerSeries.coeff n RamanujanTau.Δ -
      (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ) :=
    Dvd.intro (2 * a - 691 * PowerSeries.coeff n RamanujanTau.Δ +
      403 * (n : ℤ) * (ArithmeticFunction.sigma 5 n : ℤ) + (n : ℤ) * b)
      (by linear_combination (-2) * ha - (n : ℤ) * hb)
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (PowerSeries.coeff n RamanujanTau.Δ -
      (n : ℤ) * (ArithmeticFunction.sigma 1 n : ℤ)) 5).mpr (by exact_mod_cast key)
  push_cast at z
  exact sub_eq_zero.mp z

theorem mod7 (I1 : PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ = P4 ^ 3 - P6 ^ 2)
    (I2 : PowerSeries.C (2 : ℤ) * thZ P6 = P2 * P6 - P4 * P4)
    (I3 : PowerSeries.C (3 : ℤ) * thZ P4 = P2 * P4 - P6) (n : ℕ) :
    (RamanujanTau.τ n : ZMod 7) = n * (ArithmeticFunction.sigma 3 n : ZMod 7) := by
  have e : PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ - PowerSeries.C (3 : ℤ) * thZ P4 =
      P4 * P2 * (P6 - 1) - PowerSeries.C (2 : ℤ) * P4 * thZ P6 - P6 * (P6 - 1) := by
    linear_combination I1 - I3 + P4 * I2
  have hm : PowerSeries.map (Int.castRingHom (ZMod 7))
      (PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ - PowerSeries.C (3 : ℤ) * thZ P4) = 0 := by
    rw [e]
    simp only [map_sub, map_mul, map_one, m7_P6, m7_th]
    ring
  have c := congrArg (PowerSeries.coeff n) hm
  rw [PowerSeries.coeff_map, map_zero, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd,
    map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, cthZ, cP4, ne4] at c
  obtain ⟨a, ha⟩ := c
  push_cast at ha
  have key : (7 : ℤ) ∣ PowerSeries.coeff n RamanujanTau.Δ -
      (n : ℤ) * (ArithmeticFunction.sigma 3 n : ℤ) :=
    Dvd.intro (6 * a - 1481 * PowerSeries.coeff n RamanujanTau.Δ +
      617 * (n : ℤ) * (ArithmeticFunction.sigma 3 n : ℤ))
      (by linear_combination (-6) * ha)
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (PowerSeries.coeff n RamanujanTau.Δ -
      (n : ℤ) * (ArithmeticFunction.sigma 3 n : ℤ)) 7).mpr (by exact_mod_cast key)
  push_cast at z
  exact sub_eq_zero.mp z

/-! Part B: analytic input. -/

noncomputable def qq (z : ℍ) : ℂ := Function.Periodic.qParam 1 (z : ℂ)

theorem qP_pow (z : ℂ) (n : ℕ) :
    Complex.exp ((n : ℂ) * (2 * π * Complex.I * z)) = Function.Periodic.qParam 1 z ^ n := by
  rw [Complex.exp_nat_mul]
  congr 1
  simp [Function.Periodic.qParam]

theorem R_mul {P Q : PowerSeries ℂ} {x a b : ℂ}
    (hP : HasSum (fun m => PowerSeries.coeff m P * x ^ m) a)
    (hQ : HasSum (fun m => PowerSeries.coeff m Q * x ^ m) b) :
    HasSum (fun m => PowerSeries.coeff m (P * Q) * x ^ m) (a * b) := by
  have e : (fun m => PowerSeries.coeff m (P * Q) * x ^ m) = fun m =>
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal m,
        (PowerSeries.coeff kl.1 P * x ^ kl.1) * (PowerSeries.coeff kl.2 Q * x ^ kl.2) := by
    funext m
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]
    ring
  rw [e]
  have h1 : Summable fun m => ‖PowerSeries.coeff m P * x ^ m‖ := hP.summable.norm
  have h2 : Summable fun m => ‖PowerSeries.coeff m Q * x ^ m‖ := hQ.summable.norm
  have h3 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
  rw [hP.tsum_eq, hQ.tsum_eq] at h3
  rw [h3]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum

theorem R_one (x : ℂ) : HasSum (fun m => PowerSeries.coeff m (1 : PowerSeries ℂ) * x ^ m) 1 := by
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext m
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

theorem R_X (x : ℂ) :
    HasSum (fun m => PowerSeries.coeff m (PowerSeries.X : PowerSeries ℂ) * x ^ m) x := by
  convert hasSum_ite_eq 1 x using 1
  funext m
  rw [PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

theorem R_sub {P Q : PowerSeries ℂ} {x a b : ℂ}
    (hP : HasSum (fun m => PowerSeries.coeff m P * x ^ m) a)
    (hQ : HasSum (fun m => PowerSeries.coeff m Q * x ^ m) b) :
    HasSum (fun m => PowerSeries.coeff m (P - Q) * x ^ m) (a - b) := by
  simpa only [map_sub, sub_mul] using hP.sub hQ

theorem R_Cmul (c : ℂ) {P : PowerSeries ℂ} {x s : ℂ}
    (hP : HasSum (fun m => PowerSeries.coeff m P * x ^ m) s) :
    HasSum (fun m => PowerSeries.coeff m (PowerSeries.C c * P) * x ^ m) (c * s) := by
  simpa only [PowerSeries.coeff_C_mul, mul_assoc] using hP.mul_left c

theorem R_pow {P : PowerSeries ℂ} {x a : ℂ}
    (hP : HasSum (fun m => PowerSeries.coeff m P * x ^ m) a) (k : ℕ) :
    HasSum (fun m => PowerSeries.coeff m (P ^ k) * x ^ m) (a ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using R_one x
  | succ k ih => simpa only [pow_succ] using R_mul ih hP

theorem bnd {f : ℍ → ℂ} {c : ℕ → ℂ} (hf : ∀ τ : ℍ, HasSum (fun m => c m * qq τ ^ m) (f τ))
    (y : ℝ) (hy : 0 < y) : ∃ M : ℝ, ∀ m : ℕ, ‖c m‖ * Real.exp (-π * y) ^ m ≤ M := by
  have hpos : 0 < (Complex.I * ((y / 2 : ℝ) : ℂ)).im := by
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    linarith
  have hn : ‖qq ⟨Complex.I * ((y / 2 : ℝ) : ℂ), hpos⟩‖ = Real.exp (-π * y) := by
    rw [qq, Function.Periodic.norm_qParam]
    congr 1
    show -2 * π * (Complex.I * ((y / 2 : ℝ) : ℂ)).im / 1 = -π * y
    simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add]
    ring
  obtain ⟨M, hM⟩ :=
    (hf ⟨Complex.I * ((y / 2 : ℝ) : ℂ), hpos⟩).summable.tendsto_atTop_zero.norm.bddAbove_range
  refine ⟨M, fun m => ?_⟩
  have := hM ⟨m, rfl⟩
  simpa only [norm_mul, norm_pow, hn] using this

noncomputable def gg (c : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  c n * Complex.exp ((n : ℂ) * (2 * π * Complex.I * z))

noncomputable def gg' (c : ℕ → ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  c n * (Complex.exp ((n : ℂ) * (2 * π * Complex.I * z)) * ((n : ℂ) * (2 * π * Complex.I)))

set_option maxHeartbeats 1000000 in
theorem hasSum_D {f : ℍ → ℂ} {c : ℕ → ℂ} (hf : ∀ τ : ℍ, HasSum (fun m => c m * qq τ ^ m) (f τ))
    (τ : ℍ) :
    HasSum (fun m : ℕ => (m : ℂ) * c m * qq τ ^ m) (Derivative.normalizedDerivOfComplex f τ) := by
  have hτ := τ.im_pos
  obtain ⟨M, hM⟩ := bnd hf (τ.im / 2) (by linarith)
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = Real.exp (-π * (τ.im / 2)) := ⟨_, rfl⟩
  rw [← hs_def] at hM
  have hs0 : 0 ≤ s := by rw [hs_def]; exact (Real.exp_pos _).le
  have hs1 : s < 1 := by
    rw [hs_def, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hM0 : 0 ≤ M := le_trans (mul_nonneg (norm_nonneg _) (pow_nonneg hs0 _)) (hM 0)
  let t : Set ℂ := {z : ℂ | τ.im / 2 < z.im}
  have ht : IsOpen t := isOpen_lt continuous_const Complex.continuous_im
  have ht' : IsPreconnected t := (convex_halfSpace_im_gt (r := τ.im / 2)).isPreconnected
  have hτt : (τ : ℂ) ∈ t := by
    show τ.im / 2 < (τ : ℂ).im
    rw [UpperHalfPlane.coe_im]
    linarith
  have hg : ∀ (n : ℕ) (y : ℂ), y ∈ t → HasDerivAt (gg c n) (gg' c n y) y := by
    intro n y _
    have h1 : HasDerivAt (fun z : ℂ => (n : ℂ) * (2 * π * Complex.I * z))
        ((n : ℂ) * (2 * π * Complex.I)) y := by
      simpa only [mul_one] using
        ((hasDerivAt_id' y).const_mul (2 * (π : ℂ) * Complex.I)).const_mul (n : ℂ)
    exact h1.cexp.const_mul (c n)
  have hg' : ∀ (n : ℕ) (y : ℂ), y ∈ t → ‖gg' c n y‖ ≤ M * (2 * π) * ((n : ℝ) * s ^ n) := by
    intro n y hy
    have hy' : τ.im / 2 < y.im := hy
    have hq : ‖Function.Periodic.qParam 1 y‖ ≤ s * s := by
      rw [Function.Periodic.norm_qParam, hs_def, ← Real.exp_add, Real.exp_le_exp, div_one]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hy')]
    have e1 : ‖gg' c n y‖ =
        ‖c n‖ * (‖Function.Periodic.qParam 1 y‖ ^ n * ((n : ℝ) * (2 * π))) := by
      simp only [gg', qP_pow, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_I,
        Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
        mul_one] <;> ring
    rw [e1]
    have hqn : ‖Function.Periodic.qParam 1 y‖ ^ n ≤ (s * s) ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hq n
    have hMn := hM n
    have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
    calc ‖c n‖ * (‖Function.Periodic.qParam 1 y‖ ^ n * ((n : ℝ) * (2 * π)))
        ≤ ‖c n‖ * ((s * s) ^ n * ((n : ℝ) * (2 * π))) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right hqn (by positivity)
      _ = (‖c n‖ * s ^ n) * (2 * π) * ((n : ℝ) * s ^ n) := by ring
      _ ≤ M * (2 * π) * ((n : ℝ) * s ^ n) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hs0 n))
          exact mul_le_mul_of_nonneg_right hMn h2pi
  have hu : Summable fun n : ℕ => M * (2 * π) * ((n : ℝ) * s ^ n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖s‖ < 1 by rw [Real.norm_of_nonneg hs0]; exact hs1)
    simp only [pow_one] at h
    exact h.mul_left (M * (2 * π))
  have hg0 : Summable fun n : ℕ => gg c n (τ : ℂ) :=
    (hf τ).summable.congr fun n => by rw [gg, qP_pow, qq]
  have hD := hasDerivAt_tsum_of_isPreconnected hu ht ht' hg hg' hτt hg0 hτt
  have heq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)] fun z => ∑' n : ℕ, gg c n z := by
    filter_upwards [ht.mem_nhds hτt] with z hz
    have hz' : τ.im / 2 < z.im := hz
    have hz0 : 0 < z.im := by linarith
    rw [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz0,
      ← (hf ⟨z, hz0⟩).tsum_eq]
    exact tsum_congr fun n => by rw [gg, qP_pow] <;> rfl
  rw [Derivative.normalizedDerivOfComplex, (hD.congr_of_eventuallyEq heq).deriv]
  have hS := (Summable.of_norm_bounded hu fun n => hg' n _ hτt).hasSum.mul_left
    (2 * (π : ℂ) * Complex.I)⁻¹
  refine hS.congr_fun fun m => ?_
  rw [gg', qP_pow, qq]
  linear_combination (-((m : ℂ) * c m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)) *
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero

noncomputable def thC (P : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => (n : ℂ) * PowerSeries.coeff n P

theorem cth (P : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (thC P) = (n : ℂ) * PowerSeries.coeff n P := PowerSeries.coeff_mk _ _

theorem hsD_ps {f : ℍ → ℂ} {P : PowerSeries ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun m => PowerSeries.coeff m P * qq τ ^ m) (f τ)) (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m (thC P) * qq τ ^ m)
      (Derivative.normalizedDerivOfComplex f τ) := by
  simpa only [cth] using hasSum_D (c := fun m => PowerSeries.coeff m P) hf τ

theorem HS_uniq {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [ModularFormClass F 𝒮ℒ k] (f : F)
    {P Q : PowerSeries ℂ}
    (hP : ∀ τ : ℍ, HasSum (fun m => PowerSeries.coeff m P * qq τ ^ m) (f τ))
    (hQ : ∀ τ : ℍ, HasSum (fun m => PowerSeries.coeff m Q * qq τ ^ m) (f τ)) : P = Q := by
  ext m
  have h1 := ModularFormClass.qExpansion_coeff_unique (c := fun m => PowerSeries.coeff m P)
    one_pos one_mem_strictPeriods_SL (f := f)
    (fun τ => by simpa only [smul_eq_mul, qq] using hP τ) m
  have h2 := ModularFormClass.qExpansion_coeff_unique (c := fun m => PowerSeries.coeff m Q)
    one_pos one_mem_strictPeriods_SL (f := f)
    (fun τ => by simpa only [smul_eq_mul, qq] using hQ τ) m
  exact h1.trans h2.symm

noncomputable def Q2 : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) P2
noncomputable def Q4 : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) P4
noncomputable def Q6 : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ) P6

theorem cQ2 (n : ℕ) : PowerSeries.coeff n Q2 = (e2c n : ℂ) := by
  rw [Q2, PowerSeries.coeff_map, cP2, eq_intCast]
theorem cQ4 (n : ℕ) : PowerSeries.coeff n Q4 = (e4c n : ℂ) := by
  rw [Q4, PowerSeries.coeff_map, cP4, eq_intCast]
theorem cQ6 (n : ℕ) : PowerSeries.coeff n Q6 = (e6c n : ℂ) := by
  rw [Q6, PowerSeries.coeff_map, cP6, eq_intCast]
theorem cQ24 (n : ℕ) :
    PowerSeries.coeff n (Q2 * Q4) = ((PowerSeries.coeff n (P2 * P4) : ℤ) : ℂ) := by
  rw [Q2, Q4, ← map_mul, PowerSeries.coeff_map, eq_intCast]
theorem cQ26 (n : ℕ) :
    PowerSeries.coeff n (Q2 * Q6) = ((PowerSeries.coeff n (P2 * P6) : ℤ) : ℂ) := by
  rw [Q2, Q6, ← map_mul, PowerSeries.coeff_map, eq_intCast]
theorem cQ44 (n : ℕ) :
    PowerSeries.coeff n (Q4 * Q4) = ((PowerSeries.coeff n (P4 * P4) : ℤ) : ℂ) := by
  rw [Q4, ← map_mul, PowerSeries.coeff_map, eq_intCast]
theorem cQ46 (n : ℕ) : PowerSeries.coeff n (Q4 ^ 3 - Q6 ^ 2) =
    ((PowerSeries.coeff n (P4 ^ 3 - P6 ^ 2) : ℤ) : ℂ) := by
  rw [Q4, Q6, ← map_pow, ← map_pow, ← map_sub, PowerSeries.coeff_map, eq_intCast]

theorem c0m (f g : ℕ → ℤ) :
    PowerSeries.coeff 0 (PowerSeries.mk f * PowerSeries.mk g) = f 0 * g 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_mk,
    PowerSeries.constantCoeff_mk]

theorem c0P24 : PowerSeries.coeff 0 (P2 * P4) = 1 := by
  rw [P2, P4, c0m, e2c0, e4c0, one_mul]
theorem c0P26 : PowerSeries.coeff 0 (P2 * P6) = 1 := by
  rw [P2, P6, c0m, e2c0, e6c0, one_mul]
theorem c0P44 : PowerSeries.coeff 0 (P4 * P4) = 1 := by
  rw [P4, c0m, e4c0, one_mul]

theorem cE4 (m : ℕ) : (UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₄).coeff m = (e4c m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ m
  refine h.trans ?_
  unfold e4c
  split_ifs <;> norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]

theorem cE6 (m : ℕ) : (UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₆).coeff m = (e6c m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by norm_num : 3 ≤ 6) ⟨3, rfl⟩ m
  refine h.trans ?_
  unfold e6c
  split_ifs <;> norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]

theorem hsE4 (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m Q4 * qq τ ^ m) (ModularForm.E₄ τ) := by
  have h := ModularForm.hasSum_qExpansion ModularForm.E₄ one_pos one_mem_strictPeriods_SL τ
  simp only [cE4] at h
  simpa only [cQ4, qq] using h

theorem hsE6 (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m Q6 * qq τ ^ m) (ModularForm.E₆ τ) := by
  have h := ModularForm.hasSum_qExpansion ModularForm.E₆ one_pos one_mem_strictPeriods_SL τ
  simp only [cE6] at h
  simpa only [cQ6, qq] using h

theorem hsE2 (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m Q2 * qq τ ^ m) (EisensteinSeries.E2 τ) := by
  have h := EisensteinSeries.hasSum_qExpansion_E2 τ
  have e : ∀ m : ℕ, PowerSeries.coeff m Q2 =
      (if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) := by
    intro m
    rw [cQ2]
    unfold e2c
    split_ifs <;> simp
  simp only [e, qq, Function.Periodic.qParam, Complex.ofReal_one, div_one]
  simpa only [smul_eq_mul] using h

/-! Pentagonal number theorem in the analytic form. -/

theorem pent_ge_neg (k : ℕ) : k ≤ pentagonal (-(k : ℤ)) := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · have h := two_mul_natCast_pentagonal_neg (k : ℤ)
    have hk : (1 : ℤ) ≤ k := by exact_mod_cast h0
    have : (k : ℤ) ≤ (pentagonal (-(k : ℤ)) : ℤ) := by nlinarith
    exact_mod_cast this

theorem pent_ge_pos (k : ℕ) : k ≤ pentagonal ((k : ℤ) + 1) := by
  have h := two_mul_natCast_pentagonal ((k : ℤ) + 1)
  have hk : (0 : ℤ) ≤ k := Nat.cast_nonneg k
  have : (k : ℤ) ≤ (pentagonal ((k : ℤ) + 1) : ℤ) := by nlinarith
  exact_mod_cast this

theorem prod_bd {x : ℂ} (hx : ‖x‖ < 1) (k n : ℕ) :
    ‖∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤ Real.exp ((1 - ‖x‖)⁻¹) := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  calc ‖∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖
      ≤ ∏ i ∈ Finset.range (n + 1), ‖1 - x ^ (k + i + 1)‖ := Finset.norm_prod_le _ _
    _ ≤ ∏ i ∈ Finset.range (n + 1), Real.exp (‖x‖ ^ (k + i + 1)) := by
        apply Finset.prod_le_prod
        · intro i _; exact norm_nonneg _
        · intro i _
          calc ‖1 - x ^ (k + i + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖x ^ (k + i + 1)‖ := norm_sub_le _ _
            _ = ‖x‖ ^ (k + i + 1) + 1 := by rw [norm_one, norm_pow]; ring
            _ ≤ Real.exp (‖x‖ ^ (k + i + 1)) := Real.add_one_le_exp _
    _ = Real.exp (∑ i ∈ Finset.range (n + 1), ‖x‖ ^ (k + i + 1)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp ((1 - ‖x‖)⁻¹) := by
        apply Real.exp_le_exp.mpr
        calc ∑ i ∈ Finset.range (n + 1), ‖x‖ ^ (k + i + 1)
            ≤ ∑ i ∈ Finset.range (n + 1), ‖x‖ ^ i := by
              apply Finset.sum_le_sum
              intro i _
              exact pow_le_pow_of_le_one h0 hx.le (by omega)
          _ ≤ (1 - ‖x‖)⁻¹ :=
              sum_le_hasSum _ (fun i _ => pow_nonneg h0 i) (hasSum_geometric_of_lt_one h0 hx)

theorem mult_shift {x : ℂ} (hx : ‖x‖ < 1) (k : ℕ) :
    Multipliable fun n : ℕ => 1 - x ^ (n + k + 1) := by
  have hs : Summable fun n : ℕ => -x ^ (n + k + 1) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg x) hx) fun n => ?_
    rw [norm_neg, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg x) hx.le (by omega)
  simpa only [sub_eq_add_neg] using Complex.multipliable_one_add_of_summable hs

set_option maxHeartbeats 1000000 in
theorem pent_tprod {x : ℂ} (hx : ‖x‖ < 1) :
    ∏' n : ℕ, (1 - x ^ (n + 1)) =
      ∑' k : ℕ, (-1) ^ k * (x ^ pentagonal (-(k : ℤ)) - x ^ pentagonal ((k : ℤ) + 1)) := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hE : ∀ k n : ℕ, ‖x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      ‖x‖ ^ n * Real.exp ((1 - ‖x‖)⁻¹) := by
    intro k n
    rw [norm_mul, norm_pow]
    refine mul_le_mul ?_ (prod_bd hx k n) (norm_nonneg _) (pow_nonneg h0 n)
    exact pow_le_pow_of_le_one h0 hx.le (by nlinarith)
  have hgeo : HasSum (fun n : ℕ => ‖x‖ ^ n * Real.exp ((1 - ‖x‖)⁻¹))
      ((1 - ‖x‖)⁻¹ * Real.exp ((1 - ‖x‖)⁻¹)) :=
    (hasSum_geometric_of_lt_one h0 hx).mul_right _
  have hsum : ∀ k : ℕ, Summable fun n : ℕ =>
      x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1)) :=
    fun k => Summable.of_norm_bounded hgeo.summable (hE k)
  have hrhs : Summable fun k : ℕ =>
      (-1) ^ k * (x ^ pentagonal (-(k : ℤ)) - x ^ pentagonal ((k : ℤ) + 1)) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 hx).mul_left 2) fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    calc ‖x ^ pentagonal (-(k : ℤ)) - x ^ pentagonal ((k : ℤ) + 1)‖
        ≤ ‖x ^ pentagonal (-(k : ℤ))‖ + ‖x ^ pentagonal ((k : ℤ) + 1)‖ := norm_sub_le _ _
      _ ≤ ‖x‖ ^ k + ‖x‖ ^ k := by
          rw [norm_pow, norm_pow]
          exact add_le_add (pow_le_pow_of_le_one h0 hx.le (pent_ge_neg k))
            (pow_le_pow_of_le_one h0 hx.le (pent_ge_pos k))
      _ = 2 * ‖x‖ ^ k := by ring
  have htail : Filter.Tendsto (fun k : ℕ => (-1 : ℂ) ^ (k + 1) * x ^ ((k + 1) * (3 * k + 4) / 2) *
      ∑' n : ℕ, x ^ ((k + 1) * n) * ∏ i ∈ Finset.range (n + 1), (1 - x ^ (k + i + 1)))
      Filter.atTop (𝓝 0) := by
    have hlim : Filter.Tendsto
        (fun k : ℕ => ‖x‖ ^ (k + 1) * ((1 - ‖x‖)⁻¹ * Real.exp ((1 - ‖x‖)⁻¹)))
        Filter.atTop (𝓝 0) := by
      have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 hx).comp
        (Filter.tendsto_add_atTop_nat 1)).mul_const ((1 - ‖x‖)⁻¹ * Real.exp ((1 - ‖x‖)⁻¹))
      rw [zero_mul] at this
      exact this
    refine squeeze_zero_norm (fun k => ?_) hlim
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
    refine mul_le_mul ?_ (tsum_of_norm_bounded hgeo (hE k)) (norm_nonneg _) (pow_nonneg h0 _)
    apply pow_le_pow_of_le_one h0 hx.le
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    nlinarith
  exact Pentagonal.tprod_one_sub_pow (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx) hsum
    (mult_shift hx) hrhs htail

set_option maxHeartbeats 1000000 in
theorem pent_hasSum {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun m : ℕ => PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ) * x ^ m)
      (∏' n : ℕ, (1 - x ^ (n + 1))) := by
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  have hc : ∀ m : ℕ, ‖PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ)‖ ≤ 1 := by
    intro m
    by_cases h : m ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := h
      simp [Int.coe_negOnePow]
    · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h, norm_zero]
      exact zero_le_one
  have hs : Summable fun m : ℕ => PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ) * x ^ m := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one h0 hx) fun m => ?_
    rw [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ)‖ * ‖x‖ ^ m ≤ 1 * ‖x‖ ^ m :=
          mul_le_mul_of_nonneg_right (hc m) (pow_nonneg h0 m)
      _ = ‖x‖ ^ m := one_mul _
  have hZ := (pentagonal_injective.hasSum_iff
    (f := fun m : ℕ => PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ) * x ^ m)
    (fun m hm => by simp only [PowerSeries.coeff_pentagonalSeries_eq_zero ℂ hm, zero_mul])).mpr
    hs.hasSum
  have hZ' := (neg_injective.hasSum_iff
    (f := (fun m : ℕ => PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ) * x ^ m) ∘ pentagonal)
    (fun y hy => absurd ⟨-y, neg_neg y⟩ hy)).mpr hZ
  have hN : HasSum (fun k : ℕ => (-1 : ℂ) ^ k * (x ^ pentagonal (-(k : ℤ)) -
      x ^ pentagonal ((k : ℤ) + 1)))
      (∑' m : ℕ, PowerSeries.coeff m (PowerSeries.pentagonalSeries ℂ) * x ^ m) := by
    convert hZ'.nat_add_neg_add_one using 1
    funext n
    have e1 : (-(n : ℤ)).natAbs = n := by omega
    have e2 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    simp only [Function.comp_apply, neg_neg, PowerSeries.coeff_pentagonalSeries_pentagonal,
      Int.coe_negOnePow, e1, e2, pow_succ]
    ring
  rw [pent_tprod hx, hN.tsum_eq]
  exact hs.hasSum

theorem Delta_eq : RamanujanTau.Δ = PowerSeries.X * (PowerSeries.pentagonalSeries ℤ) ^ 24 := by
  have hm := PowerSeries.WithPiTopology.multipliable_one_sub_X_pow ℤ
  rw [RamanujanTau.Δ, tprod_pnat_eq_tprod_succ
    (f := fun n => ((1 : PowerSeries ℤ) - PowerSeries.X ^ n) ^ 24)]
  rw [hm.tprod_pow 24, PowerSeries.WithPiTopology.tprod_one_sub_X_pow ℤ]

theorem map_pent : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.pentagonalSeries ℤ) =
    PowerSeries.pentagonalSeries ℂ := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases h : n ∈ Set.range pentagonal
  · obtain ⟨k, rfl⟩ := h
    simp [Int.coe_negOnePow]
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ h, PowerSeries.coeff_pentagonalSeries_eq_zero ℂ h,
      map_zero]

set_option maxHeartbeats 1000000 in
theorem hsDelta (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) RamanujanTau.Δ) *
      qq τ ^ m) (ModularForm.discriminant τ) := by
  have hx : ‖qq τ‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  rw [Delta_eq, map_mul, PowerSeries.map_X, map_pow, map_pent, ModularForm.discriminant_eq_q_prod]
  have e : ∏' n : ℕ, (1 - ModularForm.eta_q n τ) ^ 24 = (∏' n : ℕ, (1 - qq τ ^ (n + 1))) ^ 24 :=
    (mult_shift hx 0).tprod_pow 24
  rw [e]
  exact R_mul (R_X _) (R_pow (pent_hasSum hx) 24)

/-! Modular forms: Ramanujan's differential equations. -/

theorem slash4 (γ : SL(2, ℤ)) :
    (ModularForm.E₄ : ℍ → ℂ) ∣[(4 : ℤ)] γ = ModularForm.E₄ :=
  SlashInvariantForm.slash_action_eqn ModularForm.E₄ (Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)

theorem slash6 (γ : SL(2, ℤ)) :
    (ModularForm.E₆ : ℍ → ℂ) ∣[(6 : ℤ)] γ = ModularForm.E₆ :=
  SlashInvariantForm.slash_action_eqn ModularForm.E₆ (Matrix.SpecialLinearGroup.mapGL ℝ γ)
    (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)

theorem sd4_slash (γ : SL(2, ℤ)) :
    Derivative.serreDerivative ((4 : ℤ) : ℂ) ModularForm.E₄ ∣[(6 : ℤ)] γ =
      Derivative.serreDerivative ((4 : ℤ) : ℂ) ModularForm.E₄ := by
  have h := Derivative.serreDerivative_slash_invariant (k := 4)
    (ModularFormClass.holo ModularForm.E₄) (slash4 γ)
  rw [show (4 : ℤ) + 2 = 6 by norm_num] at h
  exact h

theorem sd6_slash (γ : SL(2, ℤ)) :
    Derivative.serreDerivative ((6 : ℤ) : ℂ) ModularForm.E₆ ∣[(8 : ℤ)] γ =
      Derivative.serreDerivative ((6 : ℤ) : ℂ) ModularForm.E₆ := by
  have h := Derivative.serreDerivative_slash_invariant (k := 6)
    (ModularFormClass.holo ModularForm.E₆) (slash6 γ)
  rw [show (6 : ℤ) + 2 = 8 by norm_num] at h
  exact h

theorem hsS4 (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m (thC Q4 - PowerSeries.C (((4 : ℤ) : ℂ) * 12⁻¹) *
      (Q2 * Q4)) * qq τ ^ m) (Derivative.serreDerivative ((4 : ℤ) : ℂ) ModularForm.E₄ τ) := by
  have hD : HasSum (fun m => PowerSeries.coeff m (thC Q4) * qq τ ^ m)
      (Derivative.normalizedDerivOfComplex ModularForm.E₄ τ) := hsD_ps hsE4 τ
  convert R_sub hD (R_Cmul (((4 : ℤ) : ℂ) * 12⁻¹) (R_mul (hsE2 τ) (hsE4 τ))) using 1
  rw [Derivative.serreDerivative_apply]
  ring

theorem hsS6 (τ : ℍ) :
    HasSum (fun m => PowerSeries.coeff m (thC Q6 - PowerSeries.C (((6 : ℤ) : ℂ) * 12⁻¹) *
      (Q2 * Q6)) * qq τ ^ m) (Derivative.serreDerivative ((6 : ℤ) : ℂ) ModularForm.E₆ τ) := by
  have hD : HasSum (fun m => PowerSeries.coeff m (thC Q6) * qq τ ^ m)
      (Derivative.normalizedDerivOfComplex ModularForm.E₆ τ) := hsD_ps hsE6 τ
  convert R_sub hD (R_Cmul (((6 : ℤ) : ℂ) * 12⁻¹) (R_mul (hsE2 τ) (hsE6 τ))) using 1
  rw [Derivative.serreDerivative_apply]
  ring

theorem bdd4 : UpperHalfPlane.IsBoundedAtImInfty
    (Derivative.serreDerivative ((4 : ℤ) : ℂ) ModularForm.E₄) :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion
    (c := fun m => PowerSeries.coeff m (thC Q4 - PowerSeries.C (((4 : ℤ) : ℂ) * 12⁻¹) *
      (Q2 * Q4))) one_pos (fun τ => by simpa only [smul_eq_mul, qq] using hsS4 τ)

theorem bdd6 : UpperHalfPlane.IsBoundedAtImInfty
    (Derivative.serreDerivative ((6 : ℤ) : ℂ) ModularForm.E₆) :=
  UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion
    (c := fun m => PowerSeries.coeff m (thC Q6 - PowerSeries.C (((6 : ℤ) : ℂ) * 12⁻¹) *
      (Q2 * Q6))) one_pos (fun τ => by simpa only [smul_eq_mul, qq] using hsS6 τ)

noncomputable def F6 : ModularForm 𝒮ℒ 6 where
  toFun := Derivative.serreDerivative ((4 : ℤ) : ℂ) ModularForm.E₄
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ sd4_slash γ
  holo' := Derivative.serreDerivative_mdifferentiable _ (ModularFormClass.holo ModularForm.E₄)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hb := bdd4
    rw [← sd4_slash γ] at hb
    exact hb

noncomputable def F8 : ModularForm 𝒮ℒ 8 where
  toFun := Derivative.serreDerivative ((6 : ℤ) : ℂ) ModularForm.E₆
  slash_action_eq' := fun _ ⟨γ, hγ⟩ => hγ ▸ sd6_slash γ
  holo' := Derivative.serreDerivative_mdifferentiable _ (ModularFormClass.holo ModularForm.E₆)
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have hb := bdd6
    rw [← sd6_slash γ] at hb
    exact hb

theorem F6_eq : ∃ a : ℂ, a • ModularForm.E₆ = F6 :=
  (finrank_eq_one_iff_of_nonzero' ModularForm.E₆ (EisensteinSeries.E_ne_zero _ ⟨3, rfl⟩)).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_six_rank_one) F6

theorem rank8 : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 :=
  (ModularForm.rank_eq_one_add_rank_cuspForm (by norm_num) ⟨4, rfl⟩).trans
    ((congrArg (1 + ·) (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))).trans
      (by norm_cast))

theorem F8_eq : ∃ a : ℂ, a • (ModularForm.E₄.mul ModularForm.E₄) = F8 :=
  (finrank_eq_one_iff_of_nonzero' (ModularForm.E₄.mul ModularForm.E₄)
    (ModularForm.mul_ne_zero ⟨1, one_mem_strictPeriods_SL, one_pos⟩
      (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩) (EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩))).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp rank8) F8

set_option maxHeartbeats 1000000 in
theorem I3 : PowerSeries.C (3 : ℤ) * thZ P4 = P2 * P4 - P6 := by
  obtain ⟨a, ha⟩ := F6_eq
  have h1 : thC Q4 - PowerSeries.C (((4 : ℤ) : ℂ) * 12⁻¹) * (Q2 * Q4) = PowerSeries.C a * Q6 := by
    refine HS_uniq F6 (fun τ => hsS4 τ) (fun τ => ?_)
    have e : F6 τ = a * ModularForm.E₆ τ := by
      first
        | exact (DFunLike.congr_fun ha τ).symm
        | (rw [← ha]; rfl)
    rw [e]
    exact R_Cmul a (hsE6 τ)
  have hc : ∀ n : ℕ, (n : ℂ) * (e4c n : ℂ) - ((4 : ℤ) : ℂ) * 12⁻¹ *
      ((PowerSeries.coeff n (P2 * P4) : ℤ) : ℂ) = a * (e6c n : ℂ) := by
    intro n
    have h := congrArg (PowerSeries.coeff n) h1
    rwa [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, cth, cQ4, cQ24, cQ6] at h
  have ha3 : a = -(1 / 3) := by
    have h := hc 0
    rw [c0P24, e4c0, e6c0] at h
    push_cast at h
    linear_combination -h
  ext n
  have h := hc n
  rw [ha3] at h
  push_cast at h
  rw [PowerSeries.coeff_C_mul, cthZ, map_sub, cP4, cP6]
  have h' : (((3 : ℤ) * ((n : ℤ) * e4c n) : ℤ) : ℂ) =
      ((PowerSeries.coeff n (P2 * P4) - e6c n : ℤ) : ℂ) := by
    push_cast
    linear_combination 3 * h
  exact_mod_cast h'

set_option maxHeartbeats 1000000 in
theorem I2 : PowerSeries.C (2 : ℤ) * thZ P6 = P2 * P6 - P4 * P4 := by
  obtain ⟨a, ha⟩ := F8_eq
  have h1 : thC Q6 - PowerSeries.C (((6 : ℤ) : ℂ) * 12⁻¹) * (Q2 * Q6) =
      PowerSeries.C a * (Q4 * Q4) := by
    refine HS_uniq F8 (fun τ => hsS6 τ) (fun τ => ?_)
    have e : F8 τ = a * (ModularForm.E₄ τ * ModularForm.E₄ τ) := by
      first
        | exact (DFunLike.congr_fun ha τ).symm
        | (rw [← ha]; rfl)
    rw [e]
    exact R_Cmul a (R_mul (hsE4 τ) (hsE4 τ))
  have hc : ∀ n : ℕ, (n : ℂ) * (e6c n : ℂ) - ((6 : ℤ) : ℂ) * 12⁻¹ *
      ((PowerSeries.coeff n (P2 * P6) : ℤ) : ℂ) =
      a * ((PowerSeries.coeff n (P4 * P4) : ℤ) : ℂ) := by
    intro n
    have h := congrArg (PowerSeries.coeff n) h1
    rwa [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, cth, cQ6, cQ26, cQ44] at h
  have ha2 : a = -(1 / 2) := by
    have h := hc 0
    rw [c0P26, c0P44, e6c0] at h
    push_cast at h
    linear_combination -h
  ext n
  have h := hc n
  rw [ha2] at h
  push_cast at h
  rw [PowerSeries.coeff_C_mul, cthZ, map_sub, cP6]
  have h' : (((2 : ℤ) * ((n : ℤ) * e6c n) : ℤ) : ℂ) =
      ((PowerSeries.coeff n (P2 * P6) - PowerSeries.coeff n (P4 * P4) : ℤ) : ℂ) := by
    push_cast
    linear_combination 2 * h
  exact_mod_cast h'

set_option maxHeartbeats 1000000 in
theorem I1 : PowerSeries.C (1728 : ℤ) * RamanujanTau.Δ = P4 ^ 3 - P6 ^ 2 := by
  have h1 : PowerSeries.map (Int.castRingHom ℂ) RamanujanTau.Δ =
      PowerSeries.C (1728⁻¹ : ℂ) * (Q4 ^ 3 - Q6 ^ 2) := by
    refine HS_uniq CuspForm.discriminant (fun τ => hsDelta τ) (fun τ => ?_)
    have e : CuspForm.discriminant τ =
        (1728⁻¹ : ℂ) * (ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2) := by
      rw [CuspForm.coe_discriminant, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
      ring
    rw [e]
    exact R_Cmul _ (R_sub (R_pow (hsE4 τ) 3) (R_pow (hsE6 τ) 2))
  ext n
  have h := congrArg (PowerSeries.coeff n) h1
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, eq_intCast, cQ46] at h
  rw [PowerSeries.coeff_C_mul]
  have h' : (((1728 : ℤ) * PowerSeries.coeff n RamanujanTau.Δ : ℤ) : ℂ) =
      ((PowerSeries.coeff n (P4 ^ 3 - P6 ^ 2) : ℤ) : ℂ) := by
    rw [Int.cast_mul, h, Int.cast_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (by norm_num : (1728 : ℂ) ≠ 0), one_mul]
  exact_mod_cast h'

end OMA.RTC

theorem OMA.solution : OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  show ∀ n : ℕ, (RamanujanTau.τ n : ZMod 5) = n * (ArithmeticFunction.sigma 1 n : ZMod 5) ∧ (RamanujanTau.τ n : ZMod 7) = n * (ArithmeticFunction.sigma 3 n : ZMod 7)
  exact fun n => ⟨OMA.RTC.mod5 OMA.RTC.I1 OMA.RTC.I2 n, OMA.RTC.mod7 OMA.RTC.I1 OMA.RTC.I2 OMA.RTC.I3 n⟩
