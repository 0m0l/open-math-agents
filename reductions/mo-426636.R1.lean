import OMAStatements.S_mo_426636
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

open Filter Function MeasureTheory Set
open scoped ContDiff Topology NNReal

namespace SobolevSharpReduction

open OMA.S_mo_426636

theorem sharp_eq_inv_energyInf {α : Type*} (P : α → Prop) (N E : α → ℝ)
    (energy_nonneg : ∀ x, P x → 0 ≤ E x)
    (test : ∃ x, P x ∧ 0 < N x)
    (positive : 0 < sInf {s : ℝ | ∃ x, P x ∧ 0 < N x ∧ s = E x / N x}) :
    sInf {c : ℝ | 0 ≤ c ∧ ∀ x, P x → N x ≤ c * E x} =
      (sInf {s : ℝ | ∃ x, P x ∧ 0 < N x ∧ s = E x / N x})⁻¹ := by
  let R : Set ℝ := {s | ∃ x, P x ∧ 0 < N x ∧ s = E x / N x}
  let C : Set ℝ := {c | 0 ≤ c ∧ ∀ x, P x → N x ≤ c * E x}
  let s := sInf R
  change 0 < s at positive
  change sInf C = s⁻¹
  have R_nonempty : R.Nonempty := by
    obtain ⟨x, hx, hn⟩ := test
    exact ⟨E x / N x, x, hx, hn, rfl⟩
  have R_bdd : BddBelow R := by
    refine ⟨0, ?_⟩
    rintro r ⟨x, hx, hn, rfl⟩
    exact div_nonneg (energy_nonneg x hx) hn.le
  have inv_member : s⁻¹ ∈ C := by
    refine ⟨(inv_pos.mpr positive).le, fun x hx => ?_⟩
    by_cases hn : 0 < N x
    · have hratio : s ≤ E x / N x := csInf_le R_bdd ⟨x, hx, hn, rfl⟩
      have henergy : N x * s ≤ E x := by
        simpa only [mul_comm] using (le_div_iff₀ hn).mp hratio
      simpa only [div_eq_inv_mul] using (le_div_iff₀ positive).mpr henergy
    · exact (le_of_not_gt hn).trans (mul_nonneg (inv_nonneg.mpr positive.le) (energy_nonneg x hx))
  have inv_least : IsLeast C s⁻¹ := by
    refine ⟨inv_member, ?_⟩
    intro c hc
    have hcpos : 0 < c := by
      refine lt_of_le_of_ne hc.1 ?_
      intro hc0
      obtain ⟨x, hx, hn⟩ := test
      have h := hc.2 x hx
      rw [← hc0, zero_mul] at h
      exact hn.not_ge h
    have hbound : c⁻¹ ≤ s := by
      apply le_csInf R_nonempty
      rintro r ⟨x, hx, hn, rfl⟩
      refine (le_div_iff₀ hn).mpr ?_
      have h : N x / c ≤ E x :=
        (div_le_iff₀ hcpos).mpr (by simpa only [mul_comm] using hc.2 x hx)
      simpa only [div_eq_inv_mul] using h
    apply (inv_le_iff_one_le_mul₀' positive).mpr
    have h := mul_le_mul_of_nonneg_right hbound hcpos.le
    rwa [inv_mul_cancel₀ hcpos.ne'] at h
  exact inv_least.csInf_eq

theorem integrable_abs_rpow_of_hasCompactSupport {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ]
    {g : E → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) {p : ℝ} (hp : 0 < p) :
    Integrable (fun x => |g x| ^ p) μ := by
  have hcont : Continuous (fun x => ‖g x‖ ^ p) :=
    hg.norm.rpow_const (fun _ => Or.inr hp.le)
  simpa only [Real.norm_eq_abs] using
    hcont.integrable_of_hasCompactSupport (μ := μ) (hs.norm.rpow_const hp.ne')

theorem bbmFactor_pos {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    0 < bbmFactor n p := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold bbmFactor
  exact div_pos
    (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos Real.pi_pos _))
      (Real.Gamma_pos_of_pos (by positivity)))
    (mul_pos hp (Real.Gamma_pos_of_pos (by positivity)))

theorem exists_positive_test_norm (n : ℕ) (p : ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ f : Space n → ℝ, (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  have hd : ContDiff ℝ ∞ (b : Space n → ℝ) := b.contDiff
  have hf := hd.continuous
  have hb : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have hcont : Continuous (fun x : Space n => |b x| ^ q) := by
    simpa only [Real.norm_eq_abs] using hf.norm.rpow_const (fun _ => Or.inr hq.le)
  have hint := integrable_abs_rpow_of_hasCompactSupport
    (μ := (volume : Measure (Space n))) hf b.hasCompactSupport hq
  have hpos : 0 < ∫ x : Space n, |b x| ^ q :=
    integral_pos_of_integrable_nonneg_nonzero hcont hint
      (fun x => Real.rpow_nonneg (abs_nonneg (b x)) q) (x := 0) (by simp [hb])
  exact ⟨b, ⟨hd, b.hasCompactSupport⟩, Real.rpow_pos_of_pos hpos _⟩

end SobolevSharpReduction

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Topology

namespace SobolevSharpReduction

open OMA.S_mo_426636

theorem toReal_eLpNorm_eq_rpow_integral {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {f : E → F} {q : ℝ≥0} (hq : 0 < q)
    (hi : Integrable (fun x => ‖f x‖ ^ (q : ℝ)) μ) :
    (eLpNorm f q μ).toReal = (∫ x, ‖f x‖ ^ (q : ℝ) ∂μ) ^ (1 / (q : ℝ)) := by
  have hnonneg : ∀ x, 0 ≤ ‖f x‖ ^ (q : ℝ) := fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hlin : (∫⁻ x, ‖f x‖ₑ ^ (q : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ (q : ℝ) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnonneg)]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm (f x), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (f x)) q.coe_nonneg]
  rw [eLpNorm_nnreal_eq_lintegral hq.ne', hlin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (integral_nonneg hnonneg)]

/-- Recast the Mathlib classical Sobolev inequality in the target's energy convention. -/
theorem canonical_gradient_coercivity {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    ∃ C > (0 : ℝ), ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      normPower p (critical n p 1) f ≤ C * gradientEnergy p f := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (hp₀.trans hpn)
  let q := critical n p 1
  have hq : 0 < q := by
    dsimp [q, critical]
    rw [one_mul]
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr hpn)
  let P : ℝ≥0 := p.toNNReal
  let Q : ℝ≥0 := q.toNNReal
  have hP : (P : ℝ) = p := Real.coe_toNNReal _ hp₀.le
  have hQ : (Q : ℝ) = q := Real.coe_toNNReal _ hq.le
  have hp' : 0 < P := NNReal.coe_pos.mp (by simpa only [hP] using hp₀)
  have hq' : 0 < Q := NNReal.coe_pos.mp (by simpa only [hQ] using hq)
  have hdim : Module.finrank ℝ (Space n) = n := by simp [Space]
  have hre : (Q : ℝ)⁻¹ = (P : ℝ)⁻¹ - (Module.finrank ℝ (Space n) : ℝ)⁻¹ := by
    rw [hP, hQ, hdim]
    dsimp [q, critical]
    rw [one_mul]
    field_simp [hp₀.ne', (hp₀.trans hpn).ne', (sub_pos.mpr hpn).ne']
  let μ : Measure (Space n) := volume
  let K := SNormLESNormFDerivOfEqConst ℝ μ p
  refine ⟨max 1 ((K : ℝ) ^ p), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f hf hs
  have hCP : (1 : ℝ) ≤ P := by simpa only [hP] using hp.le
  have hG := eLpNorm_le_eLpNorm_fderiv_of_eq μ (hf.of_le (by simp)) hs
    (by exact_mod_cast hCP) (by rwa [hdim]) hre
  have hdcont := hf.continuous_fderiv (by simp)
  have hds := hs.fderiv ℝ
  have hdr : (eLpNorm (fderiv ℝ f) P μ) < ⊤ :=
    (hdcont.memLp_of_hasCompactSupport hds).eLpNorm_lt_top
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hdr.ne) hG
  have hfi : Integrable (fun x => ‖f x‖ ^ (Q : ℝ)) μ :=
    (hf.continuous.norm.rpow_const (fun _ => Or.inr Q.coe_nonneg)).integrable_of_hasCompactSupport
      (hs.norm.rpow_const (show (Q : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hq').ne'))
  have hdi : Integrable (fun x => ‖fderiv ℝ f x‖ ^ (P : ℝ)) μ :=
    (hdcont.norm.rpow_const (fun _ => Or.inr P.coe_nonneg)).integrable_of_hasCompactSupport
      (hds.norm.rpow_const (show (P : ℝ) ≠ 0 from (NNReal.coe_pos.mpr hp').ne'))
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_eLpNorm_eq_rpow_integral hq' hfi,
    toReal_eLpNorm_eq_rpow_integral hp' hdi, hP, hQ] at hreal
  have hn₀ : 0 ≤ ∫ x, ‖f x‖ ^ q ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hd₀ : 0 ≤ gradientEnergy p f :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hn₀ _) hreal hp₀.le
  change ((∫ x, ‖f x‖ ^ q ∂μ) ^ (1 / q)) ^ p ≤
    ((K : ℝ) * (gradientEnergy p f) ^ (1 / p)) ^ p at hpow
  rw [← Real.rpow_mul hn₀, Real.mul_rpow K.coe_nonneg (Real.rpow_nonneg hd₀ _),
    ← Real.rpow_mul hd₀, one_div_mul_cancel hp₀.ne', Real.rpow_one] at hpow
  have hexp : 1 / q * p = p / q := by ring
  rw [hexp] at hpow
  have hbound := mul_le_mul_of_nonneg_right (le_max_right 1 ((K : ℝ) ^ p)) hd₀
  simpa only [normPower, Real.norm_eq_abs] using hpow.trans hbound

theorem canonical_gradient_inf_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
        r = gradientEnergy p f / normPower p (critical n p 1) f} := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : 0 < critical n p 1 := by
    unfold critical
    rw [one_mul]
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr hpn)
  obtain ⟨C, hC, hcoerc⟩ := canonical_gradient_coercivity hp hpn
  obtain ⟨f, hf, hn⟩ := exists_positive_test_norm n p hq
  refine (inv_pos.mpr hC).trans_le (le_csInf ⟨_, f, hf, hn, rfl⟩ ?_)
  rintro r ⟨g, hg, hgn, rfl⟩
  apply (le_div_iff₀ hgn).mpr
  simpa only [div_eq_inv_mul] using (div_le_iff₀ hC).mpr (by
    simpa only [mul_comm] using hcoerc g hg.1 hg.2)

end SobolevSharpReduction

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace OMA.R_mo_426636_R1

open OMA.S_mo_426636

/-- Upper bound on the fractional energy infimum, obtained with fixed smooth tests. -/
def H1 : Prop := ∀ (n : ℕ) (p : ℝ), 1 < p → p < n →
  let classicalRatios : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}
  let fractionalRatios (s : ℝ) : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f}
  ∀ c > bbmFactor n p * sInf classicalRatios,
    ∀ᶠ s in 𝓝[<] (1 : ℝ), sInf (fractionalRatios s) < c

/-- Lower bound on the fractional energy infimum, uniformly over near-minimizers. -/
def H2 : Prop := ∀ (n : ℕ) (p : ℝ), 1 < p → p < n →
  let classicalRatios : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}
  let fractionalRatios (s : ℝ) : Set ℝ := {r | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f}
  ∀ c < bbmFactor n p * sInf classicalRatios,
    ∀ᶠ s in 𝓝[<] (1 : ℝ), c < sInf (fractionalRatios s)

private theorem canonical_sharp_eq_inv {n : ℕ} (p q : ℝ) (hq : 0 < q)
    (E : (Space n → ℝ) → ℝ) (hEnonneg : ∀ f, 0 ≤ E f)
    (hpos : 0 < sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f ∧ r = E f / normPower p q f}) :
    sharp n p q E = (sInf {r : ℝ | ∃ f : Space n → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p q f ∧ r = E f / normPower p q f})⁻¹ := by
  let IsTest (f : Space n → ℝ) := ContDiff ℝ ∞ f ∧ HasCompactSupport f
  have hsets : {C : ℝ | 0 ≤ C ∧ ∀ f : Space n → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      normPower p q f ≤ C * E f} = {C : ℝ | 0 ≤ C ∧ ∀ f, IsTest f → normPower p q f ≤ C * E f} := by
    ext C
    exact ⟨fun ⟨hC, h⟩ => ⟨hC, fun f hf => h f hf.1 hf.2⟩,
      fun ⟨hC, h⟩ => ⟨hC, fun f hf hcs => h f ⟨hf, hcs⟩⟩⟩
  unfold sharp
  rw [hsets]
  exact SobolevSharpReduction.sharp_eq_inv_energyInf IsTest (normPower p q) E
    (fun f _ => hEnonneg f) (SobolevSharpReduction.exists_positive_test_norm n p hq) hpos

theorem main : H1 → H2 → type_of% @OMA.S_mo_426636.main := by
  intro upper lower n p hp hpn
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hn : 0 < n := Nat.cast_pos.mp (hp₀.trans hpn)
  let A := sInf {r : ℝ | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p 1) f ∧
      r = gradientEnergy p f / normPower p (critical n p 1) f}
  let B (s : ℝ) := sInf {r : ℝ | ∃ f : Space n → ℝ,
    (ContDiff ℝ ∞ f ∧ HasCompactSupport f) ∧ 0 < normPower p (critical n p s) f ∧
      r = fractionalEnergy p s f / normPower p (critical n p s) f}
  have ha : 0 < A := SobolevSharpReduction.canonical_gradient_inf_pos hp hpn
  have hκ : 0 < bbmFactor n p := SobolevSharpReduction.bbmFactor_pos hn hp₀
  have htarget : 0 < bbmFactor n p * A := mul_pos hκ ha
  have hlim : Tendsto B (𝓝[<] (1 : ℝ)) (𝓝 (bbmFactor n p * A)) :=
    tendsto_order.mpr ⟨lower n p hp hpn, upper n p hp hpn⟩
  have critical_pos {s : ℝ} (hs : s ≤ 1) : 0 < critical n p s := by
    have hsp : s * p ≤ p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hp₀.le
    exact div_pos (mul_pos (hp₀.trans hpn) hp₀) (sub_pos.mpr (hsp.trans_lt hpn))
  have hclassical : sharp n p (critical n p 1) (gradientEnergy p) = A⁻¹ :=
    canonical_sharp_eq_inv p (critical n p 1) (critical_pos le_rfl) _
      (fun _ => integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) ha
  rw [hclassical, div_eq_mul_inv, ← mul_inv_rev]
  apply (hlim.inv₀ htarget.ne').congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)), lower n p hp hpn 0 htarget]
    with s hs hpos
  refine (canonical_sharp_eq_inv p (critical n p s) (critical_pos hs.le) _ ?_ hpos).symm
  intro f
  exact mul_nonneg (sub_nonneg.mpr hs.le) (integral_nonneg fun x => integral_nonneg fun y =>
    div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))

end OMA.R_mo_426636_R1
