import OMAStatements.S_mo_50327
import Mathlib

/-!
# Möbius-weighted product of Gamma factors (MathOverflow 50327)

Idea. Put `g(u) = e^u / (1 + u)`. Euler's limit formula (`Complex.GammaSeq_tendsto_Gamma`) and
`H_K - log K → γ` give the Weierstrass product `Γ(1 + w) e^{γ w} = lim_K ∏_{k ≤ K} g(w / k)`.
The corrected product is `(1 + z) ∏_{n ≤ N} (Γ(1 + z/n) e^{γ z/n})^{μ(n)}`, so it is the limit in `K`
of `(1 + z) exp (∑_{n ≤ N} ∑_{k ≤ K} μ(n) L(nk))` where `exp (L m) = g(z/m)`, and
`L m = z/m - log(1 + z/m)` once `m > 2|z|`. The pairs with `nk ≤ N` regroup by `m = nk`; the
divisor sum of `μ` leaves only `L 1`, and `(1 + z) exp (L 1) = e^z`. The pairs with `nk > N`
contribute at most `∑_{n ≤ N} |z|²/n² · 2n/N ≤ 2|z|² (1 + log N)/N → 0`. This needs only that `z`
is not a negative integer.
The uncorrected product differs by `exp (γ z ∑_{n ≤ N} μ(n)/n)`, and `∑_{n ≤ N} μ(n)/n → 0`.
That last fact (and so the second conjunct, whose two sides are both true) is taken from the
merged proof `proofs/oeis-a097945.lean` of this repository (namespace `PNT` there, renamed
`MO50327` here; its lemma `inner_sum` and `mu_divisors` are also adapted to complex values below).
It proves `∑ μ(n)/n → 0` from Mathlib's non-vanishing of `ζ` on `Re s = 1` by a Fourier-analytic
Tauberian argument followed by an Axer-type elementary step. The question was asked by
romechenko; the regrouping argument above is the standard one sketched in the statement file.
-/


namespace MO50327
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### boundary behaviour of `1 / (s ζ(s))` -/

noncomputable def qz (s : ℂ) : ℂ := if s = 1 then 0 else (riemannZeta s)⁻¹

lemma qz_cont (s : ℂ) (hs : 1 ≤ s.re) : ContinuousAt qz s := by
  by_cases h : s = 1
  · subst h
    have h1 : Tendsto (fun s : ℂ => (s - 1) * ((s - 1) * riemannZeta s)⁻¹) (𝓝[≠] 1) (𝓝 0) := by
      have a : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
        have : Tendsto (fun s : ℂ => s - 1) (𝓝 1) (𝓝 (1 - 1)) := (continuous_id.sub continuous_const).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have := a.mul (riemannZeta_residue_one.inv₀ one_ne_zero)
      rw [zero_mul] at this
      exact this
    rw [continuousAt_iff_punctured_nhds]
    have e : qz 1 = 0 := by simp [qz]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : s ≠ 1 := hs
    have : s - 1 ≠ 0 := sub_ne_zero.2 hs'
    unfold qz
    rw [if_neg hs', mul_inv, ← mul_assoc, mul_inv_cancel₀ this, one_mul]
  · have h1 : ContinuousAt (fun s => (riemannZeta s)⁻¹) s :=
      (differentiableAt_riemannZeta h).continuousAt.inv₀ (riemannZeta_ne_zero_of_one_le_re hs)
    refine h1.congr ?_
    filter_upwards [isOpen_ne.mem_nhds h] with z hz
    unfold qz; rw [if_neg hz]

noncomputable def Gz (p : ℝ × ℝ) : ℂ := qz (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

lemma Gz_cont : Continuous Gz := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (qz_cont _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

/-! ### the summatory function -/

noncomputable def mu (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)
lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

noncomputable def Mx (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, mu k

lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : |Mx x| ≤ x := by
  unfold Mx
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : |Mx y - Mx x| ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx y - Mx x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, mu k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

noncomputable def hh (u : ℝ) : ℝ := Mx (Real.exp u) * Real.exp (-u)

lemma hh_abs (u : ℝ) : |hh u| ≤ 1 := by
  unfold hh
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_right (Mx_abs (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : |hh t - hh u| ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh t - hh u = (Mx (Real.exp t) - Mx (Real.exp u)) * Real.exp (-t) - Mx (Real.exp u) * (Real.exp (-u) - Real.exp (-t)) := by
    unfold hh; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hE, abs_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

lemma hh_osc (u t : ℝ) : |hh t - hh u| ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 u t h
  · have := hh_osc1 t u h
    rw [abs_sub_comm, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable hh := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, mu k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

/-! ### Laplace transform -/

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w = Gz (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(ArithmeticFunction.moebius k : ℂ)‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => ?_).trans ?_
    · rw [Complex.norm_intCast]; exact mu_abs k
    · rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' (fun n => (ArithmeticFunction.moebius n : ℂ)) zero_le_one hs1 hO
  rw [LS s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius k : ℂ)) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • ((hh v * Real.exp (-(σ * v)) : ℝ) : ℂ) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, (ArithmeticFunction.moebius k : ℂ)) = ((Mx (Real.exp v) : ℝ) : ℂ) := by
      unfold Mx mu; push_cast; rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (↑(Mx (Real.exp v)) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        ↑(Mx (Real.exp v)) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (↑(Mx (Real.exp v)) * Complex.exp (v * (-(s + 1)))) = ↑(Mx (Real.exp v)) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  have hne1 : s ≠ 1 := fun h => by rw [h] at hs1; simp at hs1
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs]
  unfold qz
  rw [if_neg hne1, h1]
  field_simp

/-! ### smoothed vanishing -/

lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) := by
        refine Integrable.ofReal ?_
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' (hh_meas.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        show ‖hh u * Real.exp (-(σ * u))‖ ≤ _
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs u)
        · rw [hh_neg u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => ((hh u * Real.exp (-(σ * u)) : ℝ) : ℂ)) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u => 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u => 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n => by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n => ∫ u : ℝ, ((hh u * Real.exp (-(sg n * u)) : ℝ) : ℂ) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact (Complex.measurable_ofReal.comp (hh_meas.mul (by fun_prop))).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs u) (Real.exp_pos _).le this
        · rw [hh_neg u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        refine (Complex.continuous_ofReal.tendsto _).comp ?_
        have : Tendsto (fun n => hh u * Real.exp (-(sg n * u))) atTop (𝓝 (hh u * Real.exp (-(0 * u)))) :=
          ((hsg0.mul_const u).neg.rexp).const_mul _
        rwa [zero_mul, neg_zero, Real.exp_zero, mul_one] at this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn Gz_cont.continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul (Gz_cont.comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact (Gz_cont.tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, (hh u : ℂ) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

/-! ### conclusion -/

theorem hh_lim : Tendsto hh atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd with hF
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
    rw [hKS]
    simpa using this
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v => by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) atTop (𝓝 0) := by
    intro L hL
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hL, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hL.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hL.ne').const_mul _
    have h := smooth ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, (hh u : ℂ) * (L * K (L * (u - t))) = ∫ v : ℝ, (hh (t + v) : ℂ) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => (hh (t + v) : ℂ) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hL, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    have e3 : ∫ x : ℝ, (hh (t + x / L) : ℂ) * (L * K (L * (x / L))) = L * ∫ x : ℝ, (hh (t + x / L) : ℂ) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hL.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [tendsto_zero_iff_abs_tendsto_zero, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hL, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hL).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right, Real.norm_eq_abs]
  simp only [Function.comp, abs_abs]
  have hhi : Integrable (fun v : ℝ => (hh (t + v / L) : ℂ) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact (Complex.measurable_ofReal.comp (hh_meas.comp (by fun_prop))).aestronglyMeasurable
    · rw [Complex.norm_real]; exact hh_abs _
  have e : (hh t : ℂ) = ∫ v : ℝ, (hh t : ℂ) * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := hh_osc (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hL]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖(hh t : ℂ)‖ ≤ ‖(hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ + ‖∫ v : ℝ, (hh (t + v / L) : ℂ) * K v‖ := by
    have := norm_add_le ((hh t : ℂ) - ∫ v : ℝ, (hh (t + v / L) : ℂ) * K v) (∫ v : ℝ, (hh (t + v / L) : ℂ) * K v)
    rwa [sub_add_cancel] at this
  rw [Complex.norm_real, Real.norm_eq_abs] at h3
  linarith

/-- `M(x) = o(x)` -/
theorem Mx_lim : Tendsto (fun x : ℝ => Mx x / x) atTop (𝓝 0) := by
  have h := hh_lim.comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx]; rfl

end MO50327

namespace MO50327
open Finset Filter MeasureTheory
open scoped Topology Real ArithmeticFunction.sigma ArithmeticFunction.Moebius

/-! ### power divisors -/

lemma inner_sum (h : ℕ → ℝ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma mu_divisors (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  unfold mu
  have h2 : ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

lemma mu_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, mu j) / K) atTop (𝓝 0) := by
  refine (Mx_lim.comp tendsto_natCast_atTop_atTop).congr fun K => ?_
  simp only [Function.comp]
  unfold Mx
  rw [Nat.floor_natCast]

/-! ### the divisor function modulo 3 -/

end MO50327

namespace MO50327
open Finset Filter MeasureTheory
open scoped Topology Real

/-! ### Axer: `∑ μ(n)/n → 0` -/

lemma mu_floor (N : ℕ) (hN : 1 ≤ N) : ∑ n ∈ Icc 1 N, mu n * ((N / n : ℕ) : ℝ) = 1 := by
  have h1 : ∀ n ∈ Icc 1 N, mu n * ((N / n : ℕ) : ℝ) = ∑ k ∈ (Icc 1 N).filter (fun k => n ∣ k), mu n := by
    intro n hn
    have := inner_sum (fun _ => (1:ℝ)) N n (mem_Icc.1 hn).1
    rw [sum_const, sum_const, Nat.card_Icc, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one, Nat.add_sub_cancel] at this
    rw [sum_const, nsmul_eq_mul, this, mul_comm]
  rw [sum_congr rfl h1]
  simp only [sum_filter]
  rw [sum_comm]
  have h2 : ∀ k ∈ Icc 1 N, (∑ n ∈ Icc 1 N, if n ∣ k then mu n else 0) = if k = 1 then 1 else 0 := by
    intro k hk
    obtain ⟨k1, k2⟩ := mem_Icc.1 hk
    rw [← mu_divisors k k1, ← sum_filter]
    congr 1
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos h k1, (Nat.le_of_dvd k1 h).trans k2⟩, h⟩
  rw [sum_congr rfl h2, sum_ite_eq', if_pos (mem_Icc.2 ⟨le_rfl, hN⟩)]

noncomputable def mm (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, mu n / n

noncomputable def A (N : ℕ) : ℝ := ∑ n ∈ Icc 1 N, mu n

lemma A_abs (N : ℕ) : |A N| ≤ N := by
  unfold A
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => mu_abs k).trans ?_)
  rw [sum_const, Nat.card_Icc]; simp

lemma mm_id (N : ℕ) (hN : 1 ≤ N) : N * mm N = 1 + ∑ n ∈ Icc 1 N, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ)) := by
  simp only [mul_sub]
  rw [sum_sub_distrib, mu_floor N hN]
  unfold mm
  rw [mul_sum]
  have : ∀ n ∈ Icc 1 N, (N:ℝ) * (mu n / n) = mu n * (N / n) := fun n _ => by ring
  rw [sum_congr rfl this]; ring

lemma frac_bd (N n : ℕ) (hn : 1 ≤ n) : 0 ≤ (N:ℝ) / n - ((N / n : ℕ) : ℝ) ∧ (N:ℝ) / n - ((N / n : ℕ) : ℝ) ≤ 1 := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · exact sub_nonneg.2 Nat.cast_div_le
  · have h := Nat.lt_div_mul_add (a := N) (b := n) (by omega)
    have h2 : (N:ℝ) < ((N / n : ℕ):ℝ) * n + n := by exact_mod_cast h
    rw [sub_le_iff_le_add, div_le_iff₀ hn0]; linarith

lemma mm_bd (N : ℕ) : |mm N| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [mm]
  have hN0 : (0:ℝ) < N := by exact_mod_cast h
  have h1 := mm_id N h
  have h2 : |∑ n ∈ Icc 1 N, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ n ∈ Icc 1 N, |mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 1 := by
      intro n hn
      obtain ⟨f1, f2⟩ := frac_bd N n (mem_Icc.1 hn).1
      rw [abs_mul, abs_of_nonneg f1]
      exact mul_le_one₀ (mu_abs n) f1 f2
    refine (sum_le_sum this).trans ?_
    rw [sum_const, Nat.card_Icc]; simp
  have h3 : |N * mm N| ≤ 1 + N := by
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]; linarith
  rw [abs_mul, abs_of_pos hN0] at h3
  have : (1:ℝ) ≤ N := by exact_mod_cast h
  nlinarith [abs_nonneg (mm N)]

/-- Abel summation -/
lemma abel (g : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (a : ℕ) : ∀ b, a ≤ b → (∀ n, n ≤ b → |A n| ≤ D) →
    |∑ n ∈ Ioc a b, mu n * g n| ≤ D * (|g (a+1)| + |g b| + ∑ n ∈ Ioo a b, |g (n+1) - g n|) := by
  intro b hab hA
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · simp only [Ioc_self, sum_empty, abs_zero]
    have : 0 ≤ ∑ n ∈ Ioo a a, |g (n+1) - g n| := sum_nonneg fun _ _ => abs_nonneg _
    positivity
  have key : ∀ b, a < b → ∑ n ∈ Ioc a b, mu n * g n = A b * g b - A a * g (a+1) - ∑ n ∈ Ioo a b, A n * (g (n+1) - g n) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo a (a+1) = ∅ := by ext x; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty, Nat.Ioc_succ_singleton, sum_singleton]
      unfold A
      rw [sum_Icc_succ_top (by omega)]; ring
    | succ b hb ih =>
      have h1 : Ioc a (b+1) = insert (b+1) (Ioc a b) := by ext x; simp only [mem_Ioc, mem_insert]; omega
      have h2 : Ioo a (b+1) = insert b (Ioo a b) := by ext x; simp only [mem_Ioo, mem_insert]; omega
      rw [h1, sum_insert (by simp), h2, sum_insert (by simp), ih]
      have : A (b+1) = A b + mu (b+1) := by unfold A; rw [sum_Icc_succ_top (by omega)]
      rw [this]; ring
  rw [key b hlt]
  have t1 : |A b * g b| ≤ D * |g b| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA b le_rfl) (abs_nonneg _)
  have t2 : |A a * g (a+1)| ≤ D * |g (a+1)| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hA a hab) (abs_nonneg _)
  have t3 : |∑ n ∈ Ioo a b, A n * (g (n+1) - g n)| ≤ D * ∑ n ∈ Ioo a b, |g (n+1) - g n| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hA n (mem_Ioo.1 hn).2.le) (abs_nonneg _)
  calc _ ≤ |A b * g b| + |A a * g (a+1)| + |∑ n ∈ Ioo a b, A n * (g (n+1) - g n)| := (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ _ := by linarith

/-- variation of `n ↦ N/n` and of `n ↦ ⌊N/n⌋` beyond `a` -/
lemma axer_tail (N a : ℕ) (ha : 1 ≤ a) (haN : a ≤ N) (D : ℝ) (hD : 0 ≤ D) (hA : ∀ n, n ≤ N → |A n| ≤ D) :
    |∑ n ∈ Ioc a N, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ D * (2 + 2 * (N:ℝ) / a) := by
  refine (abel (fun n => (N:ℝ) / n - ((N / n : ℕ) : ℝ)) D hD a N haN hA).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have ha0 : (0:ℝ) < a := by exact_mod_cast ha
  have hg : ∀ n, 1 ≤ n → |(N:ℝ) / n - ((N / n : ℕ) : ℝ)| ≤ 1 := fun n hn => by
    obtain ⟨f1, f2⟩ := frac_bd N n hn
    rw [abs_of_nonneg f1]; exact f2
  have e1 := hg (a+1) (by omega)
  have e2 := hg N (by omega)
  have hvar : ∀ b, a < b → ∑ n ∈ Ioo a b, |((N:ℝ) / ((n+1 : ℕ):ℝ) - ((N / (n+1) : ℕ) : ℝ)) - ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤
      ((N:ℝ) / ((a+1 : ℕ):ℝ) - (N:ℝ) / b) + (((N / (a+1) : ℕ) : ℝ) - ((N / b : ℕ) : ℝ)) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo a (a+1) = ∅ := by ext x; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo a (b+1) = insert b (Ioo a b) := by ext x; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have hb0 : (0:ℝ) < b := by exact_mod_cast (by omega : 0 < b)
      have m1 : (N:ℝ) / ((b+1 : ℕ):ℝ) ≤ (N:ℝ) / b := div_le_div_of_nonneg_left (by positivity) hb0 (by push_cast; linarith)
      have m2 : ((N / (b+1) : ℕ) : ℝ) ≤ ((N / b : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_div_left (by omega) (by omega)
      have : |((N:ℝ) / ((b+1 : ℕ):ℝ) - ((N / (b+1) : ℕ) : ℝ)) - ((N:ℝ) / b - ((N / b : ℕ) : ℝ))| ≤
          ((N:ℝ) / b - (N:ℝ) / ((b+1 : ℕ):ℝ)) + (((N / b : ℕ) : ℝ) - ((N / (b+1) : ℕ) : ℝ)) := by
        rw [abs_le]; constructor <;> linarith
      linarith
  have hv : ∑ n ∈ Ioo a N, |((N:ℝ) / ((n+1 : ℕ):ℝ) - ((N / (n+1) : ℕ) : ℝ)) - ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 2 * (N:ℝ) / a := by
    rcases Nat.eq_or_lt_of_le haN with rfl | hlt
    · have : Ioo a a = ∅ := by simp
      rw [this, sum_empty]; positivity
    · refine (hvar N hlt).trans ?_
      have m1 : (N:ℝ) / ((a+1 : ℕ):ℝ) ≤ (N:ℝ) / a := div_le_div_of_nonneg_left (by positivity) ha0 (by push_cast; linarith)
      have m2 : ((N / (a+1) : ℕ) : ℝ) ≤ (N:ℝ) / ((a+1 : ℕ):ℝ) := Nat.cast_div_le
      have m3 : 0 ≤ (N:ℝ) / N := by positivity
      have m4 : (0:ℝ) ≤ ((N / N : ℕ) : ℝ) := by positivity
      have : 2 * (N:ℝ) / a = (N:ℝ) / a + (N:ℝ) / a := by ring
      linarith
  linarith

lemma A_lim : Tendsto (fun N : ℕ => A N / N) atTop (𝓝 0) := mu_lim

/-- uniform version -/
lemma A_unif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n, n ≤ N → |A n| ≤ ε * N := by
  obtain ⟨K, hK⟩ := (A_lim.eventually (Metric.ball_mem_nhds 0 hε)).exists_forall_of_atTop
  have h1 : Tendsto (fun N : ℕ => ε * (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [h1.eventually_ge_atTop (K:ℝ)] with N hN n hn
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn
  by_cases h : n ≤ K
  · have : (n:ℝ) ≤ K := by exact_mod_cast h
    linarith [A_abs n]
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := hK n (by omega)
    rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_of_pos hn0, div_lt_iff₀ hn0] at h2
    nlinarith

theorem mm_lim : Tendsto mm atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- K parts
  obtain ⟨K, hK⟩ := exists_nat_gt (8 / ε)
  have hK0 : 0 < K := by
    have : (0:ℝ) < K := lt_trans (by positivity) hK
    exact_mod_cast this
  have hKr : (0:ℝ) < K := by exact_mod_cast hK0
  set η : ℝ := ε / (8 * (2 + 4 * K)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := ((A_unif η hη0).and ((eventually_ge_atTop (2 * K)).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (8 / ε)))).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN0 N (by omega)
  have hNpos : 1 ≤ N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  set a := N / K with ha
  have ha1 : 1 ≤ a := Nat.div_pos (by omega) hK0
  have haN : a ≤ N := Nat.div_le_self _ _
  have ha2 : (a:ℝ) ≤ N / K := Nat.cast_div_le
  have ha3 : (N:ℝ) / a ≤ 2 * K := by
    have ha0 : (0:ℝ) < a := by exact_mod_cast ha1
    rw [div_le_iff₀ ha0]
    have h := Nat.lt_div_mul_add (a := N) (b := K) hK0
    have h4 : (N:ℝ) < a * K + K := by exact_mod_cast h
    have : (1:ℝ) ≤ a := by exact_mod_cast ha1
    nlinarith
  have hid := mm_id N hNpos
  have hsplit : ∑ n ∈ Icc 1 N, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ)) = ∑ n ∈ Icc 1 a, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ)) + ∑ n ∈ Ioc a N, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ)) := by
    have : Icc 1 N = Icc 1 a ∪ Ioc a N := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have hhead : |∑ n ∈ Icc 1 a, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ a := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ n ∈ Icc 1 a, |mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ))| ≤ 1 := by
      intro n hn
      obtain ⟨f1, f2⟩ := frac_bd N n (mem_Icc.1 hn).1
      rw [abs_mul, abs_of_nonneg f1]
      exact mul_le_one₀ (mu_abs n) f1 f2
    refine (sum_le_sum this).trans ?_
    rw [sum_const, Nat.card_Icc]; simp
  have htail := axer_tail N a ha1 haN (η * N) (by positivity) h1
  have htot : |N * mm N| ≤ 1 + N / K + η * N * (2 + 2 * (N:ℝ) / a) := by
    rw [hid, hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one]
    have := abs_add_le (∑ n ∈ Icc 1 a, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ))) (∑ n ∈ Ioc a N, mu n * ((N:ℝ) / n - ((N / n : ℕ) : ℝ)))
    linarith
  rw [abs_mul, abs_of_pos hNr] at htot
  have b1 : (1:ℝ) ≤ ε / 8 * N := by
    rw [div_le_iff₀ hε] at h3; linarith
  have b2 : (N:ℝ) / K ≤ ε / 8 * N := by
    rw [div_le_iff₀ hKr]
    rw [div_lt_iff₀ hε] at hK
    nlinarith
  have b3 : η * N * (2 + 2 * (N:ℝ) / a) ≤ ε / 8 * N := by
    have e1 : 2 * (N:ℝ) / a ≤ 4 * K := by rw [mul_div_assoc]; linarith
    calc η * N * (2 + 2 * (N:ℝ) / a) ≤ η * N * (2 + 4 * K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 8 * N := by rw [hη]; field_simp
  rw [dist_zero_right, Real.norm_eq_abs]
  have : N * |mm N| ≤ N * (3 * ε / 8) := by linarith
  have := le_of_mul_le_mul_left this hNr
  linarith

end MO50327

namespace MO50327
open Finset Filter
open scoped Topology

/-! ### the Weierstrass product for `Γ(1 + w) e^{γ w}` -/

noncomputable def gg (u : ℂ) : ℂ := Complex.exp u * (1 + u)⁻¹

lemma inner_sumC (h : ℕ → ℂ) (N c : ℕ) (hc : 1 ≤ c) :
    ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma mu_divisorsC (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  have h2 : ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℂ) =
      ((if n = 1 then 1 else 0 : ℤ) : ℂ) := by rw [h]
  push_cast at h2
  exact h2

lemma prod_range_shift (w : ℂ) (K : ℕ) :
    ∏ j ∈ range (K + 1), (1 + w + (j : ℂ)) =
      ((K + 1).factorial : ℂ) * ∏ k ∈ Icc 1 (K + 1), (1 + w / (k : ℂ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [prod_range_succ, ih, Finset.prod_Icc_succ_top (show 1 ≤ K + 1 + 1 by omega),
      Nat.factorial_succ (K + 1)]
    have hK : ((K : ℂ) + 1 + 1) ≠ 0 := by norm_cast
    have hK' : ((K : ℂ) + 1) ≠ 0 := by norm_cast
    have hF : ((K + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have e : (1 + w + ((K + 1 : ℕ) : ℂ)) = ((K + 1 + 1 : ℕ) : ℂ) * (1 + w / ((K + 1 + 1 : ℕ) : ℂ)) := by
      push_cast; field_simp; ring
    rw [e]
    push_cast
    ring

lemma weier (w : ℂ) (hw : ∀ k : ℕ, (k : ℂ) + 1 + w ≠ 0) :
    Tendsto (fun K : ℕ => ∏ k ∈ Icc 1 K, gg (w / k)) atTop
      (𝓝 (Complex.Gamma (1 + w) * Complex.exp (Real.eulerMascheroniConstant * w))) := by
  have hγ : Tendsto (fun K : ℕ => ((harmonic (K + 1) : ℝ) - Real.log K)) atTop
      (𝓝 Real.eulerMascheroniConstant) := by
    have h1 := Real.tendsto_harmonic_sub_log
    have h2 : Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := h1.add h2
    rw [add_zero] at this
    refine this.congr fun K => ?_
    rw [harmonic_succ]; push_cast; ring
  have hE : Tendsto (fun K : ℕ => Complex.exp (w * (((harmonic (K + 1) : ℝ) - Real.log K : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (w * (Real.eulerMascheroniConstant : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp
      (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hγ))
  have hR : Tendsto (fun K : ℕ => ((K : ℂ) / ((K : ℂ) + 1))⁻¹) atTop (𝓝 1) := by
    have := (tendsto_natCast_div_add_atTop (1 : ℂ)).inv₀ one_ne_zero
    rw [inv_one] at this
    exact this
  have hG := Complex.GammaSeq_tendsto_Gamma (1 + w)
  have hall := (hG.mul hE).mul hR
  rw [mul_one, mul_comm w] at hall
  rw [← tendsto_add_atTop_iff_nat 1]
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hK1 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : K + 1 ≠ 0)
  have hP : ∏ k ∈ Icc 1 (K + 1), (1 + w / (k : ℂ)) ≠ 0 := by
    rw [prod_ne_zero_iff]
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := (mem_Icc.1 hk).1; omega⟩
    have hj : ((j + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : j + 1 ≠ 0)
    intro h
    apply hw j
    have : (1 + w / ((j + 1 : ℕ) : ℂ)) * ((j + 1 : ℕ) : ℂ) = 0 := by rw [h, zero_mul]
    rw [add_mul, div_mul_cancel₀ _ hj] at this
    push_cast at this
    linear_combination this
  have hF : ((K + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have hprod : ∏ k ∈ Icc 1 (K + 1), gg (w / k) =
      Complex.exp (w * ((harmonic (K + 1) : ℝ) : ℂ)) * (∏ k ∈ Icc 1 (K + 1), (1 + w / (k : ℂ)))⁻¹ := by
    unfold gg
    rw [prod_mul_distrib, prod_inv_distrib, ← Complex.exp_sum, harmonic_eq_sum_Icc]
    push_cast
    rw [mul_sum]
    rfl
  have hcp : (K : ℂ) ^ (1 + w) = K * Complex.exp (Real.log K * w) := by
    rw [Complex.cpow_add _ _ hK0, Complex.cpow_one, Complex.cpow_def_of_ne_zero hK0,
      ← Complex.natCast_log]
  have hex : Complex.exp (w * (((harmonic (K + 1) : ℝ) - Real.log K : ℝ) : ℂ)) =
      Complex.exp (w * ((harmonic (K + 1) : ℝ) : ℂ)) * (Complex.exp (Real.log K * w))⁻¹ := by
    rw [← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod, Complex.GammaSeq, prod_range_shift, hcp, hex, Nat.factorial_succ K]
  have hX : Complex.exp (Real.log K * w) ≠ 0 := Complex.exp_ne_zero _
  have hF' : (K.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp

/-! ### the logarithms of the factors -/

noncomputable def LL (z : ℂ) (m : ℕ) : ℂ :=
  if 2 * ‖z‖ < m then -(Complex.log (1 + z / m) - z / m) else Complex.log (gg (z / m))

lemma gg_ne (u : ℂ) (hu : 1 + u ≠ 0) : gg u ≠ 0 :=
  mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero hu)

lemma exp_LL (z : ℂ) (m : ℕ) (hm : 1 + z / m ≠ 0) : Complex.exp (LL z m) = gg (z / m) := by
  unfold LL
  split_ifs
  · rw [neg_sub, Complex.exp_sub, Complex.exp_log hm, gg, div_eq_mul_inv]
  · exact Complex.exp_log (gg_ne _ hm)

lemma norm_LL (z : ℂ) (m : ℕ) (hm : 2 * ‖z‖ < m) : ‖LL z m‖ ≤ ‖z‖ ^ 2 / (m : ℝ) ^ 2 := by
  unfold LL
  rw [if_pos hm, norm_neg]
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hu : ‖z / m‖ = ‖z‖ / m := by rw [norm_div, Complex.norm_natCast]
  have hu2 : ‖z / m‖ < 1 / 2 := by
    rw [hu, div_lt_iff₀ hm0]; linarith
  have h := Complex.norm_log_one_add_sub_self_le (z := z / m) (by linarith)
  have h1 : (1 - ‖z / (m : ℂ)‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : ‖z / (m : ℂ)‖ ^ 2 * (1 - ‖z / (m : ℂ)‖)⁻¹ / 2 ≤ ‖z / (m : ℂ)‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z / (m : ℂ)‖)
    linarith
  have h3 : ‖Complex.log (1 + z / m) - z / m‖ ≤ ‖z / (m : ℂ)‖ ^ 2 := by linarith
  rw [hu, div_pow] at h3
  exact h3

section main
variable (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1))
include hz

lemma zadd (m : ℕ) (hm : 1 ≤ m) : z + m ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  intro h
  apply hz j
  push_cast at h
  linear_combination h

lemma one_add_ne (m : ℕ) (hm : 1 ≤ m) : 1 + z / m ≠ 0 := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  intro h
  apply zadd z hz m hm
  have : (1 + z / m) * m = 0 := by rw [h, zero_mul]
  rw [add_mul, div_mul_cancel₀ _ hm0] at this
  linear_combination this

omit hz in
lemma corr_eq (N : ℕ) : OMA.S_mo_50327.correctedProduct z N = (1 + z) *
    ∏ n ∈ Icc 1 N, (Complex.Gamma (1 + z / n) *
      Complex.exp (Real.eulerMascheroniConstant * (z / n))) ^ (ArithmeticFunction.moebius n) := by
  unfold OMA.S_mo_50327.correctedProduct OMA.S_mo_50327.gammaProduct OMA.S_mo_50327.mobiusPartial
  rw [mul_assoc]
  congr 1
  simp_rw [mul_zpow]
  rw [prod_mul_distrib]
  congr 1
  push_cast
  rw [mul_sum, Complex.exp_sum]
  refine prod_congr rfl fun n _ => ?_
  rw [← Complex.exp_int_mul]
  congr 1
  ring

lemma lim_K (N : ℕ) : Tendsto (fun K : ℕ => (1 + z) * Complex.exp
      (∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K, (ArithmeticFunction.moebius n : ℂ) * LL z (n * k)))
      atTop (𝓝 (OMA.S_mo_50327.correctedProduct z N)) := by
  rw [corr_eq z]
  refine Tendsto.const_mul _ ?_
  have : Tendsto (fun K : ℕ => ∏ n ∈ Icc 1 N, (∏ k ∈ Icc 1 K, gg (z / n / k)) ^
      (ArithmeticFunction.moebius n)) atTop (𝓝 (∏ n ∈ Icc 1 N, (Complex.Gamma (1 + z / n) *
      Complex.exp (Real.eulerMascheroniConstant * (z / n))) ^ (ArithmeticFunction.moebius n))) := by
    refine tendsto_finsetProd _ fun n hn => ?_
    have hn1 := (mem_Icc.1 hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    refine (weier (z / n) fun k => ?_).zpow₀ _ (Or.inl ?_)
    · intro h
      apply zadd z hz (n * (k + 1)) (Nat.mul_pos hn1 (by omega))
      have : ((k : ℂ) + 1 + z / n) * n = 0 := by rw [h, zero_mul]
      rw [add_mul, div_mul_cancel₀ _ hn0] at this
      push_cast
      linear_combination this
    · refine mul_ne_zero (Complex.Gamma_ne_zero fun m h => ?_) (Complex.exp_ne_zero _)
      apply zadd z hz (n * (m + 1)) (Nat.mul_pos hn1 (by omega))
      have : (1 + z / n + m) * n = 0 := by rw [h, neg_add_cancel, zero_mul]
      rw [add_mul, add_mul, div_mul_cancel₀ _ hn0] at this
      push_cast
      linear_combination this
  refine this.congr fun K => ?_
  rw [Complex.exp_sum]
  refine prod_congr rfl fun n hn => ?_
  rw [← mul_sum, Complex.exp_int_mul, Complex.exp_sum]
  congr 1
  refine prod_congr rfl fun k hk => ?_
  have hn1 := (mem_Icc.1 hn).1
  have hk1 := (mem_Icc.1 hk).1
  rw [exp_LL z (n * k) (one_add_ne z hz _ (Nat.mul_pos hn1 hk1)), div_div]
  push_cast
  rfl

end main

lemma head_sum (z : ℂ) (N K : ℕ) (hN : 1 ≤ N) (hK : N ≤ K) :
    ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K,
      (if n * k ≤ N then (ArithmeticFunction.moebius n : ℂ) * LL z (n * k) else 0) = LL z 1 := by
  have h1 : ∀ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K,
      (if n * k ≤ N then (ArithmeticFunction.moebius n : ℂ) * LL z (n * k) else 0) =
      ∑ m ∈ (Icc 1 N).filter (fun m => n ∣ m), (ArithmeticFunction.moebius n : ℂ) * LL z m := by
    intro n hn
    have hn1 := (mem_Icc.1 hn).1
    have := inner_sumC (fun j => (ArithmeticFunction.moebius n : ℂ) * LL z (n * j)) N n hn1
    rw [← sum_filter]
    have e : (Icc 1 K).filter (fun k => n * k ≤ N) = Icc 1 (N / n) := by
      ext k
      simp only [mem_filter, mem_Icc]
      rw [Nat.le_div_iff_mul_le hn1, mul_comm k n]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        refine ⟨⟨a, ?_⟩, c⟩
        nlinarith
    rw [e, ← this]
    refine sum_congr rfl fun m hm => ?_
    rw [Nat.mul_div_cancel' (mem_filter.1 hm).2]
  rw [sum_congr rfl h1]
  simp only [sum_filter]
  rw [sum_comm]
  have h2 : ∀ m ∈ Icc 1 N, (∑ n ∈ Icc 1 N, if n ∣ m then
      (ArithmeticFunction.moebius n : ℂ) * LL z m else 0) = if m = 1 then LL z 1 else 0 := by
    intro m hm
    obtain ⟨k1, k2⟩ := mem_Icc.1 hm
    have e : (∑ n ∈ Icc 1 N, if n ∣ m then (ArithmeticFunction.moebius n : ℂ) * LL z m else 0) =
        (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℂ)) * LL z m := by
      rw [sum_mul, ← sum_filter]
      congr 1
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h k1, (Nat.le_of_dvd k1 h).trans k2⟩, h⟩
    rw [e, mu_divisorsC m k1]
    split_ifs with h
    · subst h; rw [one_mul]
    · rw [zero_mul]
  rw [sum_congr rfl h2, sum_ite_eq', if_pos (mem_Icc.2 ⟨le_rfl, hN⟩)]

lemma tail_k (n N K : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    ∑ k ∈ (Icc 1 K).filter (fun k => N < n * k), ((k : ℝ) ^ 2)⁻¹ ≤ 2 * n / N := by
  have hsub : (Icc 1 K).filter (fun k => N < n * k) ⊆ Ioo (N / n) (K + 1) := by
    intro k hk
    obtain ⟨h1, h2⟩ := mem_filter.1 hk
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    refine mem_Ioo.2 ⟨?_, by omega⟩
    rw [Nat.div_lt_iff_lt_mul hn, mul_comm]; exact h2
  calc ∑ k ∈ (Icc 1 K).filter (fun k => N < n * k), ((k : ℝ) ^ 2)⁻¹
      ≤ ∑ k ∈ Ioo (N / n) (K + 1), ((k : ℝ) ^ 2)⁻¹ :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 2 / ((N / n : ℕ) + 1) := sum_Ioo_inv_sq_le _ _
    _ ≤ 2 * n / N := by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have h := Nat.lt_div_mul_add (a := N) (b := n) hn
        have h' : (N : ℝ) ≤ ((N / n : ℕ) : ℝ) * n + n := by exact_mod_cast h.le
        rw [div_le_div_iff₀ (by positivity) hNr]
        nlinarith

noncomputable def BB (z : ℂ) (N : ℕ) : ℝ := 2 * ‖z‖ ^ 2 / N * ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹

lemma tail_bound (z : ℂ) (N K : ℕ) (hN : 1 ≤ N) (hz : 2 * ‖z‖ ≤ N) :
    ‖∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K,
      (if n * k ≤ N then 0 else (ArithmeticFunction.moebius n : ℂ) * LL z (n * k))‖ ≤ BB z N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  refine (norm_sum_le _ _).trans ?_
  unfold BB
  rw [mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn1 := (mem_Icc.1 hn).1
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ k ∈ Icc 1 K, ‖(if n * k ≤ N then 0 else
      (ArithmeticFunction.moebius n : ℂ) * LL z (n * k))‖ ≤
      if N < n * k then ‖z‖ ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) ^ 2)⁻¹ else 0 := by
    intro k hk
    split_ifs with h1 h2 h2
    · omega
    · simp
    · rw [norm_mul]
      have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hlt : 2 * ‖z‖ < ((n * k : ℕ) : ℝ) := lt_of_le_of_lt hz (by exact_mod_cast h2)
      have hL := norm_LL z (n * k) hlt
      have e : ‖z‖ ^ 2 / ((n * k : ℕ) : ℝ) ^ 2 = ‖z‖ ^ 2 / (n : ℝ) ^ 2 * ((k : ℝ) ^ 2)⁻¹ := by
        push_cast; field_simp
      rw [e] at hL
      calc ‖(ArithmeticFunction.moebius n : ℂ)‖ * ‖LL z (n * k)‖ ≤ 1 * ‖LL z (n * k)‖ :=
            mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hL
    · omega
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, ← mul_sum]
  have ht := tail_k n N K hn1 hN
  calc ‖z‖ ^ 2 / (n : ℝ) ^ 2 * ∑ k ∈ (Icc 1 K).filter (fun k => N < n * k), ((k : ℝ) ^ 2)⁻¹
      ≤ ‖z‖ ^ 2 / (n : ℝ) ^ 2 * (2 * n / N) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 2 * ‖z‖ ^ 2 / N * (n : ℝ)⁻¹ := by field_simp

lemma BB_lim (z : ℂ) : Tendsto (BB z) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => 2 * ‖z‖ ^ 2 * (1 / (N : ℝ) + Real.log N / N)) atTop
      (𝓝 (2 * ‖z‖ ^ 2 * (0 + 0))) := by
    refine tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat.add ?_)
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun N => ?_
    simp
  rw [add_zero, mul_zero] at h1
  refine squeeze_zero (fun N => ?_) (fun N => ?_) h1
  · unfold BB; positivity
  · unfold BB
    have hH : ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
      have := harmonic_le_one_add_log N
      rw [harmonic_eq_sum_Icc] at this
      push_cast at this
      exact this
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · have hNr : (0 : ℝ) < N := by exact_mod_cast h
      calc 2 * ‖z‖ ^ 2 / N * ∑ n ∈ Icc 1 N, (n : ℝ)⁻¹ ≤ 2 * ‖z‖ ^ 2 / N * (1 + Real.log N) :=
            mul_le_mul_of_nonneg_left hH (by positivity)
        _ = 2 * ‖z‖ ^ 2 * (1 / (N : ℝ) + Real.log N / N) := by field_simp

theorem corrected_lim (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) :
    Tendsto (OMA.S_mo_50327.correctedProduct z) atTop (𝓝 (Complex.exp z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hB := BB_lim z
  have hC : Tendsto (fun N => ‖Complex.exp z‖ * (2 * BB z N)) atTop (𝓝 0) := by
    have := (hB.const_mul 2).const_mul ‖Complex.exp z‖
    rwa [mul_zero, mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun N => norm_nonneg _) ?_ hC
  have hB1 : ∀ᶠ N in atTop, BB z N ≤ 1 := hB.eventually (ge_mem_nhds one_pos)
  filter_upwards [hB1, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ‖z‖)] with N hB1 hN1 hN2
  have hlim := lim_K z hz N
  refine le_of_tendsto ((continuous_norm.tendsto _).comp (hlim.sub_const (Complex.exp z))) ?_
  filter_upwards [eventually_ge_atTop N] with K hK
  simp only [Function.comp]
  have hsplit : ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K, (ArithmeticFunction.moebius n : ℂ) * LL z (n * k) =
      LL z 1 + ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K,
        (if n * k ≤ N then 0 else (ArithmeticFunction.moebius n : ℂ) * LL z (n * k)) := by
    rw [← head_sum z N K hN1 hK, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  set T := ∑ n ∈ Icc 1 N, ∑ k ∈ Icc 1 K,
        (if n * k ≤ N then 0 else (ArithmeticFunction.moebius n : ℂ) * LL z (n * k)) with hT
  have hTb := tail_bound z N K hN1 hN2
  rw [← hT] at hTb
  have h1z : (1 : ℂ) + z ≠ 0 := by
    have := one_add_ne z hz 1 le_rfl
    simpa using this
  have hL1 : Complex.exp (LL z 1) = gg z := by
    have := exp_LL z 1 (by simpa using h1z)
    simpa using this
  have e : (1 + z) * Complex.exp (LL z 1 + T) - Complex.exp z =
      Complex.exp z * (Complex.exp T - 1) := by
    rw [Complex.exp_add, hL1, gg]
    field_simp
  rw [hsplit, e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Complex.norm_exp_sub_one_le (hTb.trans hB1)).trans ?_
  linarith

theorem gamma_lim (z : ℂ) (hz : ∀ n : ℕ, z ≠ -((n : ℂ) + 1)) :
    Tendsto (OMA.S_mo_50327.gammaProduct z) atTop (𝓝 (Complex.exp z)) := by
  have hm : Tendsto OMA.S_mo_50327.mobiusPartial atTop (𝓝 0) := mm_lim
  have h2 : Tendsto (fun N => Complex.exp (-((Real.eulerMascheroniConstant : ℂ) * z *
      (OMA.S_mo_50327.mobiusPartial N : ℂ)))) atTop (𝓝 1) := by
    have : Tendsto (fun N => Complex.exp (-((Real.eulerMascheroniConstant : ℂ) * z *
        (OMA.S_mo_50327.mobiusPartial N : ℂ)))) atTop
        (𝓝 (Complex.exp (-((Real.eulerMascheroniConstant : ℂ) * z * ((0 : ℝ) : ℂ))))) :=
      (Complex.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp hm)).neg)
    simpa using this
  have := (corrected_lim z hz).mul h2
  rw [mul_one] at this
  refine this.congr fun N => ?_
  unfold OMA.S_mo_50327.correctedProduct
  rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

end MO50327

open MO50327 in
theorem OMA.solution : type_of% @OMA.S_mo_50327.main := by
  refine ⟨fun z hz => ⟨corrected_lim z hz, gamma_lim z hz⟩, fun x hx _ => ⟨fun _ => mm_lim, fun _ => ?_⟩⟩
  refine gamma_lim (x : ℂ) fun n h => ?_
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith
