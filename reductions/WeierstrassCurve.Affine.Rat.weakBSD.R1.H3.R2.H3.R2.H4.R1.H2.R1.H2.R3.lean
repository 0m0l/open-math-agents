-- Credit: @MBimrose
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H2.R3
-- of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H2
-- Credit: the merged lemmas `scaled_moments` and `reflected_moment` of step `...H4.R1`
-- are imported and reused here (they are merged upstream).

/-!
# Reduction of `weakBSD.R1.H3.R2.H3.R2.H4.R1.H2.R1.H2` to the analytic-rank bound and a theta input

The target asks: for every error bar `B`, some permitted Mellin moment
`j ≤ finrank ℤ E.Point + log₂ #V` of the parity `e % 2` forced by the reflection law has a
*finite* `L`-coefficient sum whose size dominates `B j * exp (-(π c m / 2))`.

This file reduces it to TWO statements, and proves every other passage:

* `H1` (open): one permitted moment has a non-vanishing logarithmic Mellin moment at `s = 1`
  (the analytic-rank bound `j ≤ rank E + log₂ #V`, some moment nonzero).
* `H2` (proved upstream as ...H2.R1.H1): the theta/Poisson-summation identity, i.e. the pointwise `HasSum` of the
  `q`-expansion on the imaginary ray `t ↦ f (I * (c * t))`.  This is the classical
  `f(iy) = Σ a_n e^{-2π n y}` input; it is kept as a hypothesis with a citation rather than
  reproved here.  The truncation estimate `H2` of the parent reduction `...H2.R1.H2.R1` (an
  exponential *rate* uniform over the whole sequence `B`) is NOT assumed: the rate is produced
  below from `coeff_growth` and `weight_bound`.

Everything else is proved here, in this file:

* `moment_eq_tsum`: the Fubini interchange `∫_{t>1} (log t)^j • f(i c t) = Σ' n, a_{n+1} w_j(n+1)`
  under the absolute summability of the coefficient-weighted weights (the exact identity, hence
  the truncation error tends to zero; no rate is assumed).
* `coeff_growth`: `‖a_{n+1}‖ ≤ C * exp (π c (n+1) / 2)`, from the absolute summability of that
  `HasSum` at the interior height `c/4`.
* `weight_bound`: `∫_{t>1} (log t)^j e^{-2πc(n+1)t} ≤ j!/(π c (n+1))^{j+1} * e^{-πc(n+1)}`,
  with `log t ≤ t` and `e^{-bt} ≤ e^{-b/2} e^{-bt/2}` on `t ≥ 1`.
* `moment_summable`: the coefficient-weighted moment series is summable (geometric comparison).
* the truncation error tends to zero: `moment_eq_tsum` turns the moment into the sum of the
  termwise integrals, and `coeff_growth` + `weight_bound` + `moment_summable` make that series
  summable, so its partial sums converge to the moment.
* `halfLine_moment_ne_zero`: the reflection law doubles the half-line moment, so a non-zero
  Mellin derivative at `s = 1` forces a non-zero moment over `t > 1`.
* `main`: at a cutoff `M` with `B j * exp (-(π c M / 2)) < ‖∫_{t>1} (log t)^j • F t‖` and
  truncation error `< ‖∫‖ / 2`, the reverse triangle inequality puts the finite
  `L`-coefficient sum above `B j * exp (-(π c M / 2))`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R3

open Filter MeasureTheory Set UpperHalfPlane
open scoped Topology

/-- A complex integral of a real integrand is the cast of the real integral. -/
lemma int_cast_eq (F : ℝ → ℝ) :
    (∫ t in Ioi (1 : ℝ), (F t : ℂ)) = Complex.ofReal (∫ t in Ioi (1 : ℝ), F t) :=
  integral_ofReal

/-- The open arithmetic-analytic residual: the modular form attached to `E` has a
non-vanishing logarithmic Mellin moment of some order `j` at `s = 1`, of the parity
`e % 2` forced by the reflection law, and of order at most
`finrank ℤ E.Point + log₂ #(Sha divisible by all 2-powers)`.
This is the analytic-rank bound ("some permitted moment of order ≤ rank + log₂ #V
does not vanish"); it is strictly weaker than the target, which additionally demands
that finitely many `L`-coefficients beat every exponentially decaying error bar. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∀ (c : ℝ) (e : ℕ), 0 < c →
    let F (t : ℝ) := f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))
    (∀ t > 0, F t⁻¹ = (-1 : ℂ)^e * ((t : ℂ)^2 * F t)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    ∃ j ≤ Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V), j % 2 = e % 2 ∧
      iteratedDeriv j (mellin F) 1 ≠ 0

/-- The theta/Poisson-summation input, kept as a hypothesis: the pointwise `HasSum` of the
`q`-expansion of `f` on the imaginary ray `t ↦ f (I * (c * t))`, with `q = e^{-2π c t}`.
This is the classical identity `f(iy) = Σ a_n e^{2π i n (iy)}` (Landsberg-Schaar/Jacobi theta
transformation, or Poisson summation on the theta kernel); upstream it is derived inside the
merged step `...H2.R1.H1` from Mathlib's `ModularForm.hasSum_qExpansion`.  It is the only
analytic input of this file besides `H1`. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (c : ℝ), 0 < c →
    ∀ (t : ℝ), 0 < t →
      HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
        (Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)) : ℂ))
        (f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))

/-- (A) Growth of the q-expansion coefficients at height `c/4`. -/
theorem coeff_growth {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c : ℝ} (hc : 0 < c)
    (hq : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
        (Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)) : ℂ))
        (f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(qExpansion 1 f).coeff (n+1)‖ ≤ C * Real.exp (Real.pi * c * ((n:ℝ)+1) / 2) := by
  classical
  set r : ℝ := Real.exp (-(Real.pi * c / 2)) with hrdef
  have hr0 : 0 < r := Real.exp_pos _
  have hq := hq (1/4 : ℝ) (by norm_num)
  have hterm : ∀ n : ℕ,
      (Real.exp (-(2 * Real.pi * c * ((n:ℝ) + 1) * (1/4 : ℝ)))) = r ^ (n+1) := by
    intro n
    have h1 : -(2 * Real.pi * c * ((n:ℝ) + 1) * (1/4 : ℝ))
        = -(Real.pi * c * ((n:ℝ) + 1) / 2) := by ring
    rw [h1, hrdef, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hq' : HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) * (r ^ (n+1) : ℂ))
      (f (ofComplex (Complex.I * ((c * (1/4 : ℝ) : ℝ) : ℂ)))) := by
    refine hq.congr_fun ?_
    intro n
    simp only [hterm n, Complex.ofReal_pow]
  have hsumC : Summable (fun n : ℕ => (qExpansion 1 f).coeff (n+1) * (r ^ (n+1) : ℂ)) :=
    hq'.summable
  have hnorm : Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff (n+1)‖ * r ^ (n+1)) := by
    have h := hsumC.norm
    refine h.congr ?_
    intro n
    have h1 : ‖((qExpansion 1 f).coeff (n+1)) * (r ^ (n+1) : ℂ)‖
        = ‖(qExpansion 1 f).coeff (n+1)‖ * r ^ (n+1) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0.le]
    exact h1
  refine ⟨∑' n : ℕ, ‖(qExpansion 1 f).coeff (n+1)‖ * r ^ (n+1), tsum_nonneg ?_, ?_⟩
  · intro n
    exact mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)
  · intro n
    have hle : ‖(qExpansion 1 f).coeff (n+1)‖ * r ^ (n+1)
        ≤ ∑' k : ℕ, ‖(qExpansion 1 f).coeff (k+1)‖ * r ^ (k+1) :=
      hnorm.le_tsum n (fun k _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
    have hrne : r ^ (n+1) ≠ 0 := by positivity
    have hdiv : ‖(qExpansion 1 f).coeff (n+1)‖ ≤
        (∑' k : ℕ, ‖(qExpansion 1 f).coeff (k+1)‖ * r ^ (k+1)) / r ^ (n+1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith [hle]
    refine hdiv.trans (le_of_eq ?_)
    rw [← hterm n, Real.exp_neg, div_inv_eq_mul,
      show 2 * Real.pi * c * ((n:ℝ)+1) * (1/4 : ℝ) = Real.pi * c * ((n:ℝ)+1) / 2 by ring]

/-- Pointwise domination used for the Mellin weight bound: for `t ≥ 1` and `q > 0`,
`(log t)^j * exp(-(2 q t)) ≤ exp(-q) * (t^j * exp(-(q t)))`. -/
lemma log_pow_mul_exp_neg_two_le {q : ℝ} (hq : 0 < q) (j : ℕ) :
    ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      (Real.log t)^j * Real.exp (-(2*q*t))
        ≤ Real.exp (-q) * (t^j * Real.exp (-(q*t))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
  have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hlogt : Real.log t ≤ t := by
    have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
    linarith
  have hpow : (Real.log t)^j ≤ t^j := pow_le_pow_left₀ hlog0 hlogt j
  have hexp_le : Real.exp (-(q*t)) ≤ Real.exp (-q) := by
    apply Real.exp_le_exp.mpr
    have hqt : q ≤ q*t := by nlinarith [hq, ht1]
    linarith
  have h2exp : Real.exp (-(2*q*t)) = Real.exp (-(q*t)) * Real.exp (-(q*t)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [h2exp]
  calc (Real.log t)^j * (Real.exp (-(q*t)) * Real.exp (-(q*t)))
      ≤ t^j * (Real.exp (-q) * Real.exp (-(q*t))) := by
        apply mul_le_mul hpow _ _ _
        · exact mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos _).le
        · positivity
        · positivity
    _ = Real.exp (-q) * (t^j * Real.exp (-(q*t))) := by ring

/-- The elementary bound in the auxiliary variable `q = π c n`. -/
lemma weight_bound_aux {q : ℝ} (hq : 0 < q) (j : ℕ) :
    (∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2*q*t)))
      ≤ (Nat.factorial j : ℝ) / q^(j+1) * Real.exp (-q) := by
  -- integrability of `t ↦ t^j * exp(-(q t))` on `Ioi 0`
  have hg_int : IntegrableOn (fun t : ℝ => t^j * Real.exp (-(q*t))) (Ioi (0 : ℝ)) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j:ℝ)) (b := q)
      (by have hj : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j; linarith) one_pos hq
    simpa [Real.rpow_one, Real.rpow_natCast, neg_mul] using h
  have hg_int1 : IntegrableOn (fun t : ℝ => t^j * Real.exp (-(q*t))) (Ioi (1 : ℝ)) :=
    hg_int.mono_set (Ioi_subset_Ioi zero_le_one)
  have hG_int : IntegrableOn (fun t : ℝ => Real.exp (-q) * (t^j * Real.exp (-(q*t))))
      (Ioi (1 : ℝ)) :=
    hg_int1.const_mul (Real.exp (-q))
  -- nonnegativity of the original integrand on `Ioi 1`
  have hf_nonneg : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
      (fun t : ℝ => (Real.log t)^j * Real.exp (-(2*q*t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht)
    exact mul_nonneg (pow_nonneg hlog0 j) (Real.exp_pos _).le
  -- step 1: compare on `Ioi 1`
  have hstep1 :
      (∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2*q*t)))
        ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-q) * (t^j * Real.exp (-(q*t))) :=
    integral_mono_of_nonneg hf_nonneg hG_int (log_pow_mul_exp_neg_two_le hq j)
  rw [integral_const_mul] at hstep1
  -- step 2: extend the integration domain from `Ioi 1` to `Ioi 0`
  have hg_nonneg0 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t^j * Real.exp (-(q*t))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (pow_nonneg ht.le j) (Real.exp_pos _).le
  have hsub : Ioi (1 : ℝ) ≤ᵐ[volume] Ioi (0 : ℝ) :=
    ae_of_all _ (Ioi_subset_Ioi zero_le_one)
  have hstep2 :
      (∫ t in Ioi (1 : ℝ), t^j * Real.exp (-(q*t)))
        ≤ ∫ t in Ioi (0 : ℝ), t^j * Real.exp (-(q*t)) :=
    setIntegral_mono_set hg_int hg_nonneg0 hsub
  -- step 3: evaluate the Gamma integral
  have hgamma : (∫ t in Ioi (0 : ℝ), t^j * Real.exp (-(q*t)))
      = (Nat.factorial j : ℝ) / q^(j+1) := by
    have hk : (0 : ℝ) < (j:ℝ) + 1 := by positivity
    have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (j:ℝ) + 1) (r := q) hk hq
    have h1 : ((j:ℝ) + 1) - 1 = (j:ℝ) := by ring
    rw [h1] at key
    have hcongr : (∫ t in Ioi (0 : ℝ), t^j * Real.exp (-(q*t)))
        = ∫ t in Ioi (0 : ℝ), t^((j:ℝ)) * Real.exp (-(q*t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      simp [Real.rpow_natCast]
    rw [hcongr, key]
    have hGamma : Real.Gamma ((j:ℝ) + 1) = (Nat.factorial j : ℝ) := by
      have h := Real.Gamma_nat_eq_factorial j
      simpa [Nat.cast_add, Nat.cast_one] using h
    rw [hGamma]
    rw [show (1/q : ℝ) = q⁻¹ by ring, Real.inv_rpow hq.le]
    have hcast : (j:ℝ) + 1 = ((j+1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, Real.rpow_natCast, div_eq_mul_inv, mul_comm]
  -- assemble
  calc (∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2*q*t)))
      ≤ Real.exp (-q) * (∫ t in Ioi (1 : ℝ), t^j * Real.exp (-(q*t))) := hstep1
    _ ≤ Real.exp (-q) * (∫ t in Ioi (0 : ℝ), t^j * Real.exp (-(q*t))) := by
        exact mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
    _ = Real.exp (-q) * ((Nat.factorial j : ℝ) / q^(j+1)) := by rw [hgamma]
    _ = (Nat.factorial j : ℝ) / q^(j+1) * Real.exp (-q) := by ring

/-- (B) The elementary weight bound. -/
theorem weight_bound {c : ℝ} (hc : 0 < c) (j : ℕ) :
    ∀ n : ℕ, 1 ≤ n →
      (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*(n:ℝ)*t)))
      ≤ (Nat.factorial j : ℝ) / (Real.pi * c * (n:ℝ))^(j+1) * Real.exp (-(Real.pi*c*(n:ℝ))) := by

  intro n hn
  have hn0 : (0 : ℝ) < (n:ℝ) := by exact_mod_cast hn
  have hq : 0 < Real.pi * c * (n:ℝ) := by positivity
  have harg : ∀ t : ℝ, 2*Real.pi*c*(n:ℝ)*t = 2*(Real.pi*c*(n:ℝ))*t := by
    intro t
    ring
  have hcongr :
      (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*(n:ℝ)*t)))
        = ∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*(Real.pi*c*(n:ℝ))*t)) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    show (Real.log t)^j * Real.exp (-(2*Real.pi*c*(n:ℝ)*t))
        = (Real.log t)^j * Real.exp (-(2*(Real.pi*c*(n:ℝ))*t))
    rw [harg t]
  rw [hcongr]
  exact weight_bound_aux hq j

/-- (C) Summability of the coefficient-weighted moment series. -/
theorem moment_summable {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c : ℝ} (hc : 0 < c) (j : ℕ)
    (hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖(qExpansion 1 f).coeff (n+1)‖ ≤ C * Real.exp (Real.pi * c * ((n:ℝ)+1) / 2))
    (hW : ∀ n : ℕ, 1 ≤ n →
      (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*(n:ℝ)*t)))
      ≤ (Nat.factorial j : ℝ) / (Real.pi * c * (n:ℝ))^(j+1) * Real.exp (-(Real.pi*c*(n:ℝ)))) :
    Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff (n+1)‖ *
      (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)))) := by
  obtain ⟨C, hC0, hCb⟩ := hC
  have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc
  set b : ℝ := Real.exp (-(Real.pi*c/2)) with hb
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hb1 : b < 1 := by
    rw [hb, Real.exp_lt_one_iff]
    nlinarith [hpc]
  -- nonnegativity of the weight integrand on `Ioi 1`
  have hw0 : ∀ n : ℕ, 0 ≤ (∫ t in Ioi (1:ℝ),
      (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) := by
    intro n
    refine setIntegral_nonneg measurableSet_Ioi ?_
    intro t ht
    exact mul_nonneg (pow_nonneg (Real.log_pos ht).le j) (Real.exp_pos _).le
  have hnonneg : ∀ n : ℕ, 0 ≤ ‖(qExpansion 1 f).coeff (n+1)‖ *
      (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) :=
    fun n => mul_nonneg (norm_nonneg _) (hw0 n)
  -- the geometric majorant
  have hgeom : Summable (fun n : ℕ => b^(n+1)) :=
    (summable_nat_add_iff (f := fun m : ℕ => b^m) 1).mpr
      (summable_geometric_of_lt_one hb0 hb1)
  have hmaj : Summable (fun n : ℕ =>
      (C * (Nat.factorial j : ℝ) * (Real.pi*c)⁻¹^(j+1)) * b^(n+1)) :=
    hgeom.mul_left _
  refine Summable.of_nonneg_of_le hnonneg ?_ hmaj
  intro n
  -- cast bookkeeping for the `hW` hypothesis at `n+1`
  have hcast : ((n+1 : ℕ) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
  have hWn := hW (n+1) (Nat.succ_le_succ (Nat.zero_le n))
  rw [hcast] at hWn
  -- positivity side facts
  have hk1 : (1:ℝ) ≤ (n:ℝ) + 1 := by
    have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith
  have hkpos : 0 < (n:ℝ) + 1 := lt_of_lt_of_le one_pos hk1
  have hexp_shift : Real.exp (Real.pi*c*((n:ℝ)+1)/2) * Real.exp (-(Real.pi*c*((n:ℝ)+1)))
      = b^(n+1) := by
    rw [hb, ← Real.exp_add]
    have harg : Real.pi*c*((n:ℝ)+1)/2 + -(Real.pi*c*((n:ℝ)+1))
        = ((n+1:ℕ):ℝ) * (-(Real.pi*c/2)) := by
      rw [hcast]; ring
    rw [harg, Real.exp_nat_mul]
  -- comparison of the inverse powers
  have hPle : Real.pi*c ≤ Real.pi*c*((n:ℝ)+1) := by
    calc Real.pi*c = Real.pi*c*1 := by ring
      _ ≤ Real.pi*c*((n:ℝ)+1) := by gcongr
  have hpowle : (Real.pi*c)^(j+1) ≤ (Real.pi*c*((n:ℝ)+1))^(j+1) :=
    pow_le_pow_left₀ hpc.le hPle (j+1)
  have hfac : (Nat.factorial j : ℝ) / (Real.pi*c*((n:ℝ)+1))^(j+1)
      ≤ (Nat.factorial j : ℝ) * (Real.pi*c)⁻¹^(j+1) := by
    have hinv : (Real.pi*c*((n:ℝ)+1))⁻¹^(j+1) ≤ (Real.pi*c)⁻¹^(j+1) := by
      simpa only [← inv_pow] using inv_anti₀ (pow_pos hpc (j+1)) hpowle
    rw [div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg j.factorial)
  have hbn : 0 ≤ b^(n+1) := pow_nonneg hb0 _
  calc ‖(qExpansion 1 f).coeff (n+1)‖ *
        (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)))
      ≤ (C * Real.exp (Real.pi*c*((n:ℝ)+1)/2)) *
        (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) :=
        mul_le_mul_of_nonneg_right (hCb n) (hw0 n)
    _ ≤ (C * Real.exp (Real.pi*c*((n:ℝ)+1)/2)) *
        ((Nat.factorial j : ℝ) / (Real.pi*c*((n:ℝ)+1))^(j+1)
          * Real.exp (-(Real.pi*c*((n:ℝ)+1)))) :=
        mul_le_mul_of_nonneg_left hWn (mul_nonneg hC0 (Real.exp_pos _).le)
    _ = C * ((Nat.factorial j : ℝ) / (Real.pi*c*((n:ℝ)+1))^(j+1)) * b^(n+1) := by
        rw [← hexp_shift]; ring
    _ ≤ C * ((Nat.factorial j : ℝ) * (Real.pi*c)⁻¹^(j+1)) * b^(n+1) := by
        apply mul_le_mul_of_nonneg_right _ hbn
        exact mul_le_mul_of_nonneg_left hfac hC0
    _ = (C * (Nat.factorial j : ℝ) * (Real.pi*c)⁻¹^(j+1)) * b^(n+1) := by ring

/-- Bridge: a non-zero derivative of the Mellin transform at `s = 1` forces the
moment over the half line `t > 1` to be non-zero (via the reflection law, which
doubles the half-line moment to the whole half-line `t > 0`). -/
lemma halfLine_moment_ne_zero {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c : ℝ} (hc : 0 < c) {e j : ℕ} (hpar : j % 2 = e % 2)
    (hrefl : ∀ t > 0, (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) t⁻¹ =
      (-1 : ℂ)^e * ((t : ℂ)^2 * (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) t))
    (hM : iteratedDeriv j
      (mellin (fun t : ℝ => f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))) 1 ≠ 0) :
    (∫ t in Ioi (1 : ℝ),
      (Real.log t)^j • f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) ≠ 0 := by
  obtain ⟨hi, hd⟩ :=
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.scaled_moments f hc j
  have hre : _ := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1.reflected_moment hrefl hpar hi
  intro h
  rw [hd, hre, h, mul_zero] at hM
  exact hM rfl

/-- (D) Interchange of the integral and the q-expansion sum. -/
theorem moment_eq_tsum {N : ℕ} [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    {c : ℝ} (hc : 0 < c) (j : ℕ)
    (hq : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
        (Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)) : ℂ))
        (f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))))
    (hs : Summable (fun n : ℕ => ‖(qExpansion 1 f).coeff (n+1)‖ *
      (∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))))) :
    (∫ t in Ioi (1:ℝ), ((Real.log t)^j : ℂ) • f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))))
      = ∑' n : ℕ, (qExpansion 1 f).coeff (n+1) *
          ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ) := by
  -- abbreviations
  set b : ℕ → ℝ := fun n => 2 * Real.pi * c * ((n:ℝ) + 1) with hb
  set g : ℕ → ℝ → ℝ := fun n t => (Real.log t)^j * Real.exp (-(b n * t)) with hg
  set F : ℕ → ℝ → ℂ := fun n t => (qExpansion 1 f).coeff (n+1) * (g n t : ℂ) with hF
  have hbpos : ∀ n : ℕ, 0 < b n := by
    intro n
    simp only [hb]
    have h1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have h2 : (0:ℝ) < 2 * Real.pi * c * ((n:ℝ) + 1) := by positivity
    exact h2
  -- (1) each term is integrable on `Ioi 1`
  have hg_int : ∀ n : ℕ, IntegrableOn (g n) (Ioi (1:ℝ)) := by
    intro n
    have hb' : 0 < b n := hbpos n
    have hjs : (-1:ℝ) < (j:ℝ) := by
      have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
      linarith
    have hdom0 : IntegrableOn (fun t : ℝ => t ^ (j:ℝ) * Real.exp (-(b n * t))) (Ioi 0) := by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (j:ℝ)) (b := b n) hjs one_pos hb'
      simpa only [Real.rpow_one, neg_mul] using h
    have hdom1 : IntegrableOn (fun t : ℝ => t ^ (j:ℝ) * Real.exp (-(b n * t))) (Ioi (1:ℝ)) :=
      hdom0.mono_set (Ioi_subset_Ioi (by norm_num))
    refine Integrable.mono' (μ := volume.restrict (Ioi (1:ℝ))) hdom1 ?_ ?_
    · exact ((Real.measurable_log.pow_const j).mul
        (Real.measurable_exp.comp ((measurable_const.mul measurable_id).neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : (1:ℝ) ≤ t := le_of_lt ht
      have h0 : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hle : Real.log t ≤ t := by
        have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
        linarith
      have hgval : g n t = (Real.log t)^j * Real.exp (-(b n * t)) := rfl
      have hpow : (Real.log t)^j ≤ t^j := pow_le_pow_left₀ h0 hle j
      have hg0 : 0 ≤ g n t := by
        rw [hgval]
        exact mul_nonneg (pow_nonneg h0 j) (Real.exp_pos _).le
      rw [Real.norm_eq_abs, abs_of_nonneg hg0, hgval, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi (1:ℝ))) := by
    intro n
    have h := ((hg_int n).ofReal (𝕜 := ℂ)).const_mul ((qExpansion 1 f).coeff (n+1))
    exact h
  -- (2) the norms of the terms have summable integrals
  have hF_sum : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂(volume.restrict (Ioi (1:ℝ)))) := by
    refine hs.congr (fun n => ?_)
    have hae : ∀ᵐ t ∂(volume.restrict (Ioi (1:ℝ))), ‖F n t‖ = ‖(qExpansion 1 f).coeff (n+1)‖ * g n t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have h0 : 0 ≤ Real.log t := Real.log_nonneg (le_of_lt ht)
      have hg0 : 0 ≤ g n t := by
        simp only [hg]
        exact mul_nonneg (pow_nonneg h0 j) (Real.exp_pos _).le
      simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hg0]
    rw [integral_congr_ae hae, integral_const_mul]
  -- (3) Fubini / Tonelli for the series
  have hmain : ∑' n : ℕ, (∫ t, F n t ∂(volume.restrict (Ioi (1:ℝ))))
      = ∫ t, (∑' n : ℕ, F n t) ∂(volume.restrict (Ioi (1:ℝ))) :=
    integral_tsum_of_summable_integral_norm hF_int hF_sum
  -- (4) the individual integrals
  have hInt : ∀ n : ℕ, (∫ t, F n t ∂(volume.restrict (Ioi (1:ℝ))))
      = (qExpansion 1 f).coeff (n+1) *
          ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(b n * t))) : ℂ) := by
    intro n
    have hcoe : (∫ t in Ioi (1:ℝ), (g n t : ℂ))
        = ∫ t in Ioi (1:ℝ), ((Real.log t : ℂ)^j * (Real.exp (-(b n * t)) : ℂ)) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t _ => by
        simp only [hg]
        push_cast
        ring)
    rw [show (∫ t, F n t ∂(volume.restrict (Ioi (1:ℝ))))
        = ∫ t in Ioi (1:ℝ), ((qExpansion 1 f).coeff (n+1) * (g n t : ℂ)) from rfl]
    rw [integral_const_mul, hcoe]
  -- (5) the pointwise sum, a.e. on `Ioi 1`
  have hpt : (fun t => ∑' n : ℕ, F n t) =ᵐ[volume.restrict (Ioi (1:ℝ))]
      (fun t => ((Real.log t)^j : ℂ) • f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    have h2 : HasSum
        (fun n : ℕ => ((Real.log t)^j : ℂ) *
          ((qExpansion 1 f).coeff (n+1) * (Real.exp (-(b n * t)) : ℂ)))
        (((Real.log t)^j : ℂ) * f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) :=
      (hq t ht0).mul_left ((Real.log t)^j : ℂ)
    rw [smul_eq_mul, ← h2.tsum_eq]
    exact tsum_congr (fun n => by
      simp only [hF, hg]
      push_cast
      ring)
  -- (6) assemble
  have hRHS : (∑' n : ℕ, (qExpansion 1 f).coeff (n+1) *
        ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(b n * t))) : ℂ))
      = ∑' n : ℕ, (∫ t, F n t ∂(volume.restrict (Ioi (1:ℝ)))) :=
    tsum_congr (fun n => (hInt n).symm)
  rw [hRHS, hmain]
  exact (integral_congr_ae hpt).symm

theorem main : H1 →
    H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1.H2 := by
  intro h1 h2 E hE N hN f hf c e hc F he V w B hB
  obtain ⟨j, hj, hpar, hM⟩ := h1 E N f hf c e hc he
  -- the permitted moment does not vanish
  have hne : (∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) ≠ 0 :=
    halfLine_moment_ne_zero f hc hpar he hM
  -- the q-expansion, the two estimates, and the interchange
  have hq : ∀ t : ℝ, 0 < t →
      HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
        (Real.exp (-(2 * Real.pi * c * ((n:ℝ)+1) * t)) : ℂ))
        (f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) :=
    fun t ht => h2 N f c hc t ht
  have hsumm := moment_summable f hc j (coeff_growth f hc hq) (weight_bound hc j)
  have hD := moment_eq_tsum (N := N) (c := c) f hc j hq hsumm
  have hF : ∀ t : ℝ, F t = f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ))) := fun t => rfl
  have hw : ∀ j n : ℕ, w j n =
      ∫ t in Ioi (1 : ℝ), (Real.log t)^j * Real.exp (-(2 * Real.pi * c * n * t)) := fun j n => rfl
  -- the moment is the sum of the termwise integrals, so its truncations converge to it
  let P : ℕ → ℂ := fun m => ∑ n ∈ Finset.range m, (qExpansion 1 f).coeff (n+1) *
    ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ)
  have hwpos : ∀ n : ℕ, 0 ≤ ∫ t in Ioi (1:ℝ),
      (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)) := by
    intro n
    refine setIntegral_nonneg measurableSet_Ioi ?_
    intro t ht
    exact mul_nonneg (pow_nonneg (Real.log_nonneg (le_of_lt ht)) j) (Real.exp_pos _).le
  have hSumC : Summable (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
      ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ)) := by
    refine Summable.of_norm ?_
    refine hsumm.congr (fun n => ?_)
    have hcast : (∫ t in Ioi (1:ℝ),
        (↑(Real.log t)^j * ↑(Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ))
        = Complex.ofReal (∫ t in Ioi (1:ℝ),
          (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) := by
      rw [show (fun t : ℝ => (↑(Real.log t)^j * ↑(Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ))
          = fun t : ℝ => Complex.ofReal ((Real.log t)^j *
              Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) from by
            funext t; push_cast; ring]
      exact int_cast_eq (fun t => (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)))
    rw [hcast, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hwpos n)]
  have hHas : HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
      ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ))
      (∫ t in Ioi (1:ℝ), ((Real.log t)^j : ℂ) • f (ofComplex (Complex.I * ((c*t : ℝ) : ℂ)))) := by
    rw [hD]
    exact hSumC.hasSum
  have hHas' : HasSum (fun n : ℕ => (qExpansion 1 f).coeff (n+1) *
      ((∫ t in Ioi (1:ℝ), (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ))
      (∫ t in Ioi (1:ℝ), (Real.log t)^j • F t) := by
    simpa [hF] using hHas
  have hP : Tendsto (fun m : ℕ =>
      ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - P m‖) atTop (𝓝 0) := by
    have h := hHas'.tendsto_sum_nat
    have h2 : Tendsto (fun m : ℕ => (∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - P m)
        atTop (𝓝 ((∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) -
          (∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t))) :=
      tendsto_const_nhds.sub h
    have h0 : (∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) -
        (∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) = 0 := sub_self _
    rw [h0] at h2
    simpa [P] using h2.norm
  have hLpos : 0 < ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ :=
    norm_pos_iff.mpr hne
  have hev1 : ∀ᶠ m : ℕ in atTop,
      ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - P m‖ <
        ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2 :=
    (tendsto_order.1 hP).2 _ (by linarith)
  -- the error bar dies geometrically at the same rate
  let r : ℝ := Real.exp (-(Real.pi * c / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hc])
  have hpow : Tendsto (fun m : ℕ => r ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have hre : ∀ m : ℕ, r ^ m = Real.exp (-(Real.pi * c * (m:ℝ) / 2)) := by
    intro m
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hev2 (β : ℝ) : ∀ᶠ m : ℕ in atTop, β * Real.exp (-(Real.pi * c * (m:ℝ) / 2)) <
      ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2 := by
    have ht : Tendsto (fun m : ℕ => β * r ^ m) atTop (𝓝 0) := by
      simpa using hpow.const_mul β
    have := (tendsto_order.1 ht).2 (‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2)
      (show (0:ℝ) < ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2 by linarith)
    filter_upwards [this] with m hm
    rwa [hre m] at hm
  obtain ⟨M, hMall⟩ := eventually_atTop.1 (hev1.and (hev2 (B j)))
  obtain ⟨hM1, hM2⟩ := hMall M le_rfl
  refine ⟨j, hj, hpar, M, ?_⟩
  set S : ℂ := P M with hSdef
  have hsplit : ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ ≤
      ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - S‖ + ‖S‖ := by
    have h := norm_add_le ((∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - S) S
    simpa using h
  have hkey : B j * Real.exp (-(Real.pi * c * (M:ℝ) / 2)) < ‖S‖ := by
    have hM1' : ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t) - S‖ <
        ‖(∫ t in Ioi (1 : ℝ), (Real.log t)^j • F t)‖ / 2 := hM1
    linarith
  -- replace the `q`-expansion coefficients by the `L`-function coefficients
  have hsum : (∑ n ∈ Finset.range M, (E.LFunction (n+1) : ℂ) * (w j (n+1) : ℂ)) = S := by
    simp only [hSdef, P, hw]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcast : (∫ t in Ioi (1:ℝ),
        (↑(Real.log t)^j * ↑(Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ))
        = Complex.ofReal (∫ t in Ioi (1:ℝ),
          (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) := by
      rw [show (fun t : ℝ => (↑(Real.log t)^j * ↑(Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) : ℂ))
          = fun t : ℝ => Complex.ofReal ((Real.log t)^j *
              Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t))) from by
            funext t; push_cast; ring]
      exact int_cast_eq (fun t => (Real.log t)^j * Real.exp (-(2*Real.pi*c*((n:ℝ)+1)*t)))
    rw [hf (n+1) (Nat.succ_le_succ (Nat.zero_le n))]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [← hcast]
  exact hsum ▸ hkey

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R1_H2_R1_H2_R3
