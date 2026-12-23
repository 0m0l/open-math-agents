import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

/-! Ingredients of the dimension-one moving-cutoff estimate. -/
-- Credit: @ZJU-LAPUTA
-- Adapted from subfish-zhou/goldbach-lean (revision 9d4c3a4) by selecting declarations,
-- threading explicit hypotheses and proving interfaces for this reduction.
-- Apache-2.0 license text is included in the parent reduction.

namespace MathlibNt.SieveTheory.LinearSieve
end MathlibNt.SieveTheory.LinearSieve
namespace MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
end MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144Equation1410
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144Equation1410
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext
section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
namespace MathlibNt.SieveTheory.SwitchingPrinciple
open Real Finset
open MeasureTheory intervalIntegral
open scoped Classical
open scoped Asymptotics
namespace Internal
end Internal
open Internal
def HasDimensionOneLocalProductBound (S : BoundingSieve) (K : ℝ) : Prop :=
  ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
    ∏ p ∈ S.prodPrimes.primeFactors.filter
        (fun p : ℕ => z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂),
        (1 - S.nu p)⁻¹ ≤
      Real.log z₂ / Real.log z₁ * (1 + K / Real.log z₁)
noncomputable def suzukiLocalRatio
    (S : BoundingSieve) (w z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter
      (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
    (1 - S.nu p)⁻¹
noncomputable def suzukiSupportedBelow (S : BoundingSieve) (z : ℕ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun q => q < z)
end MathlibNt.SieveTheory.SwitchingPrinciple
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def sourceDiscreteEuler (S : BoundingSieve) (z : ℕ) : ℝ :=
  ∏ p ∈ suzukiSupportedBelow S z, (1 - S.nu p)
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
def suzukiSourceOuterCarrier (n D z : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p => p < z)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)
noncomputable def suzukiSourceV (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z =>
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p
  | n + 2, D, z =>
      ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p
@[simp]
theorem suzukiSourceV_one (S : BoundingSieve) (D z : ℕ) :
    suzukiSourceV S 1 D z =
      ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
        S.nu p * sourceDiscreteEuler S p := rfl
theorem suzukiSourceV_succ_of_pos
    (S : BoundingSieve) {n : ℕ} (hn : 0 < n) (D z : ℕ) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrier (n + 1) D z S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rfl
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
noncomputable def suzukiActualT (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | 1, D, z => suzukiSourceV S 1 D z
  | n + 2, D, z => suzukiSourceV S (n + 2) D z + suzukiActualT S n D z
@[simp]
theorem suzukiActualT_add_two (S : BoundingSieve) (n D z : ℕ) :
    suzukiActualT S (n + 2) D z =
      suzukiSourceV S (n + 2) D z + suzukiActualT S n D z := rfl
def suzukiActualParityCarrier (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun n => 1 ≤ n ∧ n % 2 = N % 2
theorem suzukiActualT_eq_parity_sum (S : BoundingSieve) (N D z : ℕ) :
    suzukiActualT S N D z =
      ∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z := by
  induction N using Nat.twoStepInduction with
  | zero =>
      symm
      apply Finset.sum_eq_zero
      intro n hn
      simp [suzukiActualParityCarrier] at hn
      omega
  | one =>
      have hc : suzukiActualParityCarrier 1 = {1} := by
        ext n
        simp [suzukiActualParityCarrier]
        omega
      rw [hc, Finset.sum_singleton] <;> rfl
  | more n ih ih1 =>
      rw [suzukiActualT_add_two, ih]
      simp only [suzukiActualParityCarrier, Finset.sum_filter,
        Finset.sum_range_succ]
      have hsame : (n + 2) % 2 = n % 2 := by omega
      have hflip : (n + 1) % 2 ≠ n % 2 := by omega
      simp [hsame, hflip]
      ring
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Finset
namespace MathlibNt.SieveTheory
namespace SwitchingPrinciple
open SuzukiFiniteContinuousLayers
noncomputable def suzukiVProduct (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
    (1 - S.nu p)
end SwitchingPrinciple
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
inductive ErrorSign
  | plus
  | minus
  deriving DecidableEq, Repr
namespace ErrorSign
def opposite : ErrorSign → ErrorSign
  | .plus => .minus
  | .minus => .plus
def ofDepth (N : ℕ) : ErrorSign := if Odd N then .plus else .minus
@[simp]
theorem ofDepth_of_odd {N : ℕ} (hN : Odd N) : ofDepth N = .plus := by
  simp [ofDepth, hN]
@[simp]
theorem ofDepth_of_even {N : ℕ} (hN : Even N) : ofDepth N = .minus := by
  have hnodd : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
  simp [ofDepth, hnodd]
def epsilon : ErrorSign → ℝ
  | .plus => 1
  | .minus => 0
end ErrorSign
structure Section13HatLayers where
  betaHat : ℝ
  Tplus : ℝ → ℝ
  Tminus : ℝ → ℝ
def Section13HatLayers.T (H : Section13HatLayers) : ErrorSign → ℝ → ℝ
  | .plus => H.Tplus
  | .minus => H.Tminus
def Section13HatLayers.kappaHat (_H : Section13HatLayers) : ℝ := 1
noncomputable def errorEnvelope
    (H : Section13HatLayers) (N : ℕ) (D d s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ s *
    s ^ (H.kappaHat - 1 + 1) * H.T (ErrorSign.ofDepth N) s
noncomputable def qD
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ s : ℝ) : ℝ :=
  (1 + s ^ d / Real.log D) ^ (s - 1) *
    (s - 1) ^ (H.kappaHat - 1 + 1) * H.T sign (s - 1) *
      (s / (s - 1)) ^ Δ
noncomputable def lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t *
    t ^ (H.kappaHat + 1) * H.T sign t
theorem errorEnvelope_odd {N : ℕ} (hN : Odd N) (H : Section13HatLayers) (D d s : ℝ) :
    errorEnvelope H N D d s =
      (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
  simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_odd hN,
    Section13HatLayers.T]
theorem equation14_14
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    qD H sign D d Δ t * t =
      (1 + t ^ d / Real.log D) ^ (t - 1) *
        (t - 1) ^ (H.kappaHat + 1) * H.T sign (t - 1) *
          (t / (t - 1)) ^ (1 + Δ) := by
  have ht0 : 0 < t := lt_trans (by norm_num) ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hratio : 0 < t / (t - 1) := div_pos ht0 htm0
  rw [qD]
  rw [show H.kappaHat - 1 + 1 = H.kappaHat by ring]
  rw [Real.rpow_add htm0, Real.rpow_add hratio]
  rw [Real.rpow_one, Real.rpow_one]
  field_simp
theorem equation14_15
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ t : ℝ)
    (ht : 1 < t) :
    lambda H sign D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) =
      qD H sign D d Δ t * t := by
  rw [lambda]
  norm_num
  exact (equation14_14 H sign D d Δ t ht).symm
theorem errorEnvelope_nonneg
    (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
    (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    0 ≤ errorEnvelope H N D d s := by
  unfold errorEnvelope
  have hbase : 0 ≤ 1 + s ^ d / Real.log D := (h2Sieve_errorBase_pos hD hs).le
  exact mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT
theorem lambda_pos
    (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
    (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 < t) (hT : 0 < H.T sign t) :
    0 < lambda H sign D d ε t := by
  unfold lambda
  have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht hε
  have hbase : 0 < 1 + (t + ε) ^ d / Real.log D := h2Sieve_errorBase_pos hD hte.le
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos ht _)) hT
def Claim14_6_MonotoneLambdaPremise
    (H : Section13HatLayers) (D d σ : ℝ) : Prop :=
  ∀ sign ε, ε = 0 ∨ ε = 1 →
    AntitoneOn (lambda H sign D d ε) (Icc (H.betaHat + sign.epsilon) σ)
def Claim14_6_MonotoneQPremise
    (H : Section13HatLayers) (D d Δ σ : ℝ) : Prop :=
  ∀ sign : ErrorSign,
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t)
      (Ioc (H.betaHat + sign.epsilon) σ)
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end
section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def weightedHat (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  s ^ 2 * H.T sign s
structure Section13HatContract (H : Section13HatLayers) (β : ℝ) : Prop where
  betaHat_eq : H.betaHat = β
  beta_gt_one : 1 < β
  continuous : ∀ sign, ContinuousOn (H.T sign) (Ioi 0)
  positive : ∀ sign s, 0 < s → 0 < H.T sign s
  initial_plus : ∀ s, 0 < s → s ≤ β + 1 → weightedHat H .plus s = β - 1
  initial_minus : ∀ s, 0 < s → s ≤ β → weightedHat H .minus s = β
  dde : ∀ sign s, β + sign.epsilon < s →
    HasDerivAt (weightedHat H sign) (-s * H.T sign.opposite (s - 1)) s
  weighted_tendsto_zero : ∀ sign,
    Tendsto (weightedHat H sign) atTop (𝓝 0)
@[simp]
theorem lambda_eq_perturb_mul_weightedHat
    (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) :
    lambda H sign D d ε t =
      (1 + (t + ε) ^ d / Real.log D) ^ t * weightedHat H sign t := by
  norm_num [lambda, weightedHat, Section13HatLayers.kappaHat]
  ac_rfl
theorem qD_mul_antitoneOn_of_factors
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hRatio : AntitoneOn (fun t : ℝ => (t / (t - 1)) ^ (1 + Δ)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1))
    (hRatio0 : ∀ t ∈ S, 0 ≤ (t / (t - 1)) ^ (1 + Δ))
    (hgt1 : ∀ t ∈ S, 1 < t) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  intro x hx y hy hxy
  change qD H sign.opposite D d Δ y * y ≤ qD H sign.opposite D d Δ x * x
  rw [← equation14_15 H sign.opposite D d Δ x (hgt1 x hx),
      ← equation14_15 H sign.opposite D d Δ y (hgt1 y hy)]
  exact AntitoneOn.mul_nonneg_on hLambda hRatio hLambda0 hRatio0 hx hy hxy
theorem qD_mul_antitoneOn_of_shifted_lambda
    (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ) {S : Set ℝ}
    (hΔ : -1 ≤ Δ) (hS : S ⊆ Ioi (1 : ℝ))
    (hLambda : AntitoneOn (fun t => lambda H sign.opposite D d 1 (t - 1)) S)
    (hLambda0 : ∀ t ∈ S, 0 ≤ lambda H sign.opposite D d 1 (t - 1)) :
    AntitoneOn (fun t => qD H sign.opposite D d Δ t * t) S := by
  apply qD_mul_antitoneOn_of_factors H sign D d Δ hLambda
  · exact (ratio_rpow_antitoneOn_Ioi hΔ).mono hS
  · exact hLambda0
  · intro t ht
    exact Real.rpow_nonneg
      (div_nonneg (zero_lt_one.trans (hS ht)).le (sub_nonneg.mpr (hS ht).le)) _
  · exact fun t ht => hS ht
def hatTailIntegrand (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  t * H.T sign.opposite (t - 1)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma integral_hatTailIntegrand_closedThreshold
    {H : Section13HatLayers} {β a b : ℝ} (hH : Section13HatContract H β)
    (sign : ErrorSign) (ha : β + sign.epsilon ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, hatTailIntegrand H sign t) =
      weightedHat H sign a - weightedHat H sign b := by
  let g : ℝ → ℝ := fun t => hatTailIntegrand H sign t
  let f : ℝ → ℝ := -weightedHat H sign
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have ha1 : 1 < a := by linarith [hH.beta_gt_one]
  have hTcont : ContinuousOn (H.T sign) (Icc a b) :=
    (hH.continuous sign).mono (by
      intro x hx
      exact (zero_lt_one.trans ha1).trans_le hx.1)
  have hfcont : ContinuousOn f (Icc a b) := by
    exact ((continuousOn_id.pow 2).mul hTcont).neg
  have hgcont : ContinuousOn g (Icc a b) := by
    apply continuousOn_id.mul
    exact (hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro x hx
        exact sub_pos.mpr (ha1.trans_le hx.1))
  have hderiv : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x := by
    intro x hx
    simpa [f, g, hatTailIntegrand, neg_mul] using
      (hH.dde sign x (lt_of_le_of_lt ha hx.1)).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    hfcont hderiv (hgcont.intervalIntegrable_of_Icc hab)
  change (∫ t in a..b, g t) = _
  rw [hFTC]
  change -weightedHat H sign b - (-weightedHat H sign a) = _
  ring
theorem lemma13_3_weightedTail_strict_closedRange
    {H : Section13HatLayers} {β θ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hθ : 0 ≤ θ) (hs : β + sign.epsilon ≤ s) (hsσ : s ≤ σ) :
    (∫ t in s..σ, ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) <
      weightedHat H sign s := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs1 : 1 < s := by linarith [hH.beta_gt_one]
  have hs0 : 0 < s := zero_lt_one.trans hs1
  have hWs : 0 < weightedHat H sign s :=
    mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)
  rcases hsσ.eq_or_lt with rfl | hsσlt
  · simpa using hWs
  · have hσ1 : 1 < σ := hs1.trans hsσlt
    have hWσ : 0 < weightedHat H sign σ := by
      have hσ0 : 0 < σ := zero_lt_one.trans hσ1
      exact mul_pos (sq_pos_of_pos hσ0) (hH.positive sign σ hσ0)
    have htailcont : ContinuousOn (hatTailIntegrand H sign) (Icc s σ) := by
      apply continuousOn_id.mul
      exact (hH.continuous sign.opposite).comp
        (continuousOn_id.sub continuousOn_const) (by
          intro t ht
          exact sub_pos.mpr (hs1.trans_le ht.1))
    have hratio : ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc s σ) :=
      (continuousOn_id.sub continuousOn_const).div continuousOn_id (by
        intro t ht
        exact ne_of_gt (hs0.trans_le ht.1))
    have hweightcont : ContinuousOn (fun t : ℝ => ((t - 1) / t) ^ θ) (Icc s σ) := by
      apply hratio.rpow continuousOn_const
      intro t ht
      left
      exact ne_of_gt (div_pos (sub_pos.mpr (hs1.trans_le ht.1))
        (hs0.trans_le ht.1))
    have hweightedcont : ContinuousOn
        (fun t : ℝ => ((t - 1) / t) ^ θ * hatTailIntegrand H sign t)
        (Icc s σ) := hweightcont.mul htailcont
    have hpoint : ∀ t ∈ Icc s σ,
        ((t - 1) / t) ^ θ * hatTailIntegrand H sign t ≤
          hatTailIntegrand H sign t := by
      intro t ht
      have ht1 : 1 < t := hs1.trans_le ht.1
      have ht0 : 0 < t := zero_lt_one.trans ht1
      have hbase0 : 0 ≤ (t - 1) / t := (div_pos (sub_pos.mpr ht1) ht0).le
      have hbase1 : (t - 1) / t ≤ 1 := (div_le_one ht0).2 (by linarith)
      have hw1 : ((t - 1) / t) ^ θ ≤ 1 := Real.rpow_le_one hbase0 hbase1 hθ
      have htail0 : 0 ≤ hatTailIntegrand H sign t :=
        (mul_pos ht0 (hH.positive sign.opposite (t - 1) (sub_pos.mpr ht1))).le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hw1 htail0
    have hmono :
        (∫ t in s..σ, ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) ≤
          ∫ t in s..σ, hatTailIntegrand H sign t :=
      intervalIntegral.integral_mono_on hsσ
        (hweightedcont.intervalIntegrable_of_Icc hsσ)
        (htailcont.intervalIntegrable_of_Icc hsσ) hpoint
    have hfinite := integral_hatTailIntegrand_closedThreshold hH sign hs hsσ
    have hunweighted :
        (∫ t in s..σ, hatTailIntegrand H sign t) < weightedHat H sign s := by
      rw [hfinite]
      linarith
    exact hmono.trans_lt hunweighted
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma continuousOn_qD_Icc_of_contract
    {H : Section13HatLayers} {β D d Δ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hs : 1 < s) :
    ContinuousOn (qD H sign D d Δ) (Icc s σ) := by
  unfold qD
  have hlog : 0 < Real.log D := Real.log_pos hD
  have htpos : ∀ t ∈ Icc s σ, 0 < t := fun t ht => (zero_lt_one.trans hs).trans_le ht.1
  have htmpos : ∀ t ∈ Icc s σ, 0 < t - 1 := fun t ht => sub_pos.mpr (hs.trans_le ht.1)
  have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Icc s σ) :=
    continuousOn_id.rpow continuousOn_const (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
  have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / Real.log D) (Icc s σ) :=
    continuousOn_const.add (htpow.div_const _)
  have hbasePos : ∀ t ∈ Icc s σ, 0 < 1 + t ^ d / Real.log D := by
    intro t ht
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
    linarith
  have houter : ContinuousOn
      (fun t : ℝ => (1 + t ^ d / Real.log D) ^ (t - 1)) (Icc s σ) :=
    hbase.rpow (continuousOn_id.sub continuousOn_const)
      (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
  have hshift : ContinuousOn (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1))
      (Icc s σ) :=
    (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
      (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
  have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Icc s σ) :=
    continuousOn_id.div (continuousOn_id.sub continuousOn_const)
      (fun t ht => ne_of_gt (htmpos t ht))
  have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Icc s σ) :=
    hratio.rpow continuousOn_const (fun t ht =>
      Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
  have hTshift : ContinuousOn (fun t : ℝ => H.T sign (t - 1)) (Icc s σ) := by
    exact (hH.continuous sign).comp (continuousOn_id.sub continuousOn_const) (by
      intro t ht
      exact sub_pos.mpr (hs.trans_le ht.1))
  exact ((houter.mul hshift).mul hTshift).mul hratioPow
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def perturbation (D d ε t : ℝ) : ℝ :=
  (1 + (t + ε) ^ d / Real.log D) ^ t
lemma tendsto_fixed_perturbation
    (d t : ℝ) :
    Tendsto (fun D : ℝ => perturbation D d 0 t) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun D : ℝ => t ^ d / Real.log D) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop (t ^ d)
  have hbase : Tendsto (fun D : ℝ => 1 + t ^ d / Real.log D) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hdiv
  simpa [perturbation] using hbase.rpow_const (Or.inl one_ne_zero)
noncomputable def perturbationSlope (D d ε t : ℝ) : ℝ :=
  Real.log (1 + (t + ε) ^ d / Real.log D) +
    t * (d * (t + ε) ^ (d - 1) / Real.log D) /
      (1 + (t + ε) ^ d / Real.log D)
lemma perturbationSlope_le
    {D d ε t σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (ht : 1 ≤ t) (htσ : t ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    perturbationSlope D d ε t ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := t + ε
  let u := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
  have hu0 : 0 ≤ u := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + u := by linarith
  have hBpos : 0 < 1 + u := lt_of_lt_of_le (by norm_num) hB1
  have hlogB : Real.log (1 + u) ≤ u := by
    linarith [Real.log_le_sub_one_of_pos hBpos]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + u) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hσ0 : 0 ≤ σ := ht0.trans htσ
  have hterm1 : (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show (t * (d * x ^ (d - 1) / Real.log D)) / (1 + u) =
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) by ring]
    calc
      t * ((d * x ^ (d - 1) / Real.log D) / (1 + u)) ≤
          t * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv ht0
      _ ≤ t * (d * x ^ d / Real.log D) := by
        gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by
        gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d :=
    Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, u] at *
  calc
    Real.log (1 + (t + ε) ^ d / Real.log D) +
        t * (d * (t + ε) ^ (d - 1) / Real.log D) /
          (1 + (t + ε) ^ d / Real.log D) ≤
        (t + ε) ^ d / Real.log D +
          σ * (d * (t + ε) ^ d / Real.log D) := add_le_add hlogB hterm1
    _ = (1 + σ * d) * (t + ε) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
      gcongr
lemma hasDerivAt_perturbation
    {D d ε t : ℝ} (hlog : 0 < Real.log D) (hte : 0 < t + ε) :
    HasDerivAt (perturbation D d ε)
      (perturbation D d ε t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D))) t := by
  let B : ℝ → ℝ := fun x => 1 + (x + ε) ^ d / Real.log D
  have hpow0 := ((hasDerivAt_id t).add_const ε).rpow_const
    (p := d) (Or.inl (ne_of_gt hte))
  have hpow : HasDerivAt (fun x : ℝ => (x + ε) ^ d)
      (d * (t + ε) ^ (d - 1)) t := by
    convert hpow0 using 1 <;> simp only [id_eq]; ring
  have hB : HasDerivAt B (d * (t + ε) ^ (d - 1) / Real.log D) t := by
    simpa [B] using hpow.div_const (Real.log D) |>.const_add 1
  have hBpos : 0 < B t := by
    dsimp [B]
    have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
    linarith
  have hout := hB.rpow (hasDerivAt_id t) hBpos
  have hout' : HasDerivAt (fun x => B x ^ x)
      ((d * (t + ε) ^ (d - 1) / Real.log D) * t * B t ^ (t - 1) +
        B t ^ t * Real.log (B t)) t := by
    simpa only [id_eq, one_mul] using hout
  have hfac := h2Sieve_rpow_deriv_factor (B := B t)
    (F := d * (t + ε) ^ (d - 1) / Real.log D) (t := t) hBpos
  rw [show perturbation D d ε = fun x => B x ^ x by rfl]
  change HasDerivAt (fun x => B x ^ x)
    (B t ^ t * (Real.log (B t) +
      t * (d * (t + ε) ^ (d - 1) / Real.log D) / B t)) t
  rw [← hfac]
  exact hout'
lemma hasDerivAt_lambda_of_contract
    {H : Section13HatLayers} {β D d ε t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (hte : 0 < t + ε)
    (hthreshold : β + sign.epsilon < t) :
    HasDerivAt (lambda H sign D d ε)
      (perturbation D d ε t *
        (weightedHat H sign t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) -
          t * H.T sign.opposite (t - 1))) t := by
  have hfun : lambda H sign D d ε =
      fun x => perturbation D d ε x * weightedHat H sign x := by
    funext x
    simp only [lambda_eq_perturb_mul_weightedHat, perturbation]
  rw [hfun]
  change HasDerivAt (perturbation D d ε * weightedHat H sign)
    (perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1))) t
  have hp := hasDerivAt_perturbation (d := d) hlog hte
  have hw := hH.dde sign t hthreshold
  have hprod := hp.mul hw
  rw [show perturbation D d ε t *
      (weightedHat H sign t *
        (Real.log (1 + (t + ε) ^ d / Real.log D) +
          t * (d * (t + ε) ^ (d - 1) / Real.log D) /
            (1 + (t + ε) ^ d / Real.log D)) -
        t * H.T sign.opposite (t - 1)) =
      perturbation D d ε t *
          (Real.log (1 + (t + ε) ^ d / Real.log D) +
            t * (d * (t + ε) ^ (d - 1) / Real.log D) /
              (1 + (t + ε) ^ d / Real.log D)) * weightedHat H sign t +
        perturbation D d ε t * (-t * H.T sign.opposite (t - 1)) by ring]
  exact hprod
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma hasDerivAt_shifted_perturbation
    {D d t : ℝ} (hlog : 0 < Real.log D) (ht : 1 < t) :
    HasDerivAt (fun x => perturbation D d 1 (x - 1))
      (perturbation D d 1 (t - 1) * perturbationSlope D d 1 (t - 1)) t := by
  simpa only [Function.comp_def, id_eq, one_mul, mul_one, perturbationSlope, sub_add_cancel] using
    ((hasDerivAt_perturbation (D := D) (d := d) (ε := 1)
      (t := t - 1) hlog (by linarith)).comp t ((hasDerivAt_id t).sub_const 1))
lemma perturbationSlope_shift_one_le
    {D d u σ : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d)
    (hu : 0 ≤ u) (huσ : u ≤ σ) :
    perturbationSlope D d 1 u ≤
      (1 + σ * d) * (σ + 1) ^ d / Real.log D := by
  let x := u + 1
  let z := x ^ d / Real.log D
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
  have hB1 : 1 ≤ 1 + z := by linarith
  have hlogB : Real.log (1 + z) ≤ z := by
    linarith [Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hB1)]
  have hxm : x ^ (d - 1) ≤ x ^ d :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hnum0 : 0 ≤ d * x ^ (d - 1) / Real.log D :=
    div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
  have hdiv : (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      d * x ^ (d - 1) / Real.log D := div_le_self hnum0 hB1
  have hσ0 : 0 ≤ σ := hu.trans huσ
  have hterm : u * (d * x ^ (d - 1) / Real.log D) / (1 + z) ≤
      σ * (d * x ^ d / Real.log D) := by
    rw [show u * (d * x ^ (d - 1) / Real.log D) / (1 + z) =
      u * ((d * x ^ (d - 1) / Real.log D) / (1 + z)) by ring]
    calc
      _ ≤ u * (d * x ^ (d - 1) / Real.log D) :=
        mul_le_mul_of_nonneg_left hdiv hu
      _ ≤ u * (d * x ^ d / Real.log D) := by gcongr
      _ ≤ σ * (d * x ^ d / Real.log D) := by gcongr
  have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
  have hxpow : x ^ d ≤ (σ + 1) ^ d := Real.rpow_le_rpow hx0 hxσ hd
  dsimp [perturbationSlope, x, z] at *
  calc
    Real.log (1 + (u + 1) ^ d / Real.log D) +
        u * (d * (u + 1) ^ (d - 1) / Real.log D) /
          (1 + (u + 1) ^ d / Real.log D) ≤
        (u + 1) ^ d / Real.log D +
          σ * (d * (u + 1) ^ d / Real.log D) := add_le_add hlogB hterm
    _ = (1 + σ * d) * (u + 1) ^ d / Real.log D := by ring
    _ ≤ (1 + σ * d) * (σ + 1) ^ d / Real.log D := by gcongr
lemma qD_mul_eq_short_minus
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (hH : Section13HatContract H β) (ht : 1 < t) (htop : t ≤ β + 2) :
    qD H ErrorSign.plus D d Δ t * t =
      (β - 1) * perturbation D d 1 (t - 1) *
        (t / (t - 1)) ^ (1 + Δ) := by
  rw [← equation14_15 H ErrorSign.plus D d Δ t ht]
  rw [lambda_eq_perturb_mul_weightedHat]
  rw [hH.initial_plus (t - 1) (by linarith) (by linarith)]
  simp only [perturbation]
  ring
lemma qD_mul_antitoneOn_short_minus
    {H : Section13HatLayers} {β D d Δ τ σ ρ : ℝ}
    (hH : Section13HatContract H β)
    (hd : 0 ≤ d) (_hΔ : -1 ≤ Δ) (hρ : 0 < ρ)
    (hlog : 0 < Real.log D)
    (hDlarge : (1 + σ * d) * (σ + 1) ^ d ≤ ρ * Real.log D)
    (hτlower : β ≤ τ) (hτupper : τ ≤ β + 2) (hτσ : τ ≤ σ)
    (hshort : ρ * (σ * (σ - 1)) ≤ 1 + Δ) :
    AntitoneOn (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc β τ) := by
  have hβ1 : 1 < β := hH.beta_gt_one
  let f : ℝ → ℝ := fun t =>
    (β - 1) * perturbation D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ)
  have hEq : ∀ t ∈ Ioc β τ, qD H ErrorSign.plus D d Δ t * t = f t := by
    intro t ht
    exact qD_mul_eq_short_minus hH (hβ1.trans ht.1) (ht.2.trans hτupper)
  have hf : AntitoneOn f (Icc β τ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc β τ)
    · intro t ht
      have ht1 : 1 < t := hβ1.trans_le ht.1
      exact ((((hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (h2Sieve_hasDerivAt_ratio_rpow ht1)).continuousAt.continuousWithinAt)
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have ht1 : 1 < t := hβ1.trans_le htI.1
      exact (((hasDerivAt_shifted_perturbation hlog ht1).const_mul (β - 1)).mul
        (h2Sieve_hasDerivAt_ratio_rpow ht1)).differentiableAt.differentiableWithinAt
    · intro t ht
      have htI : t ∈ Icc β τ := interior_subset ht
      have htβ : β < t := by
        rw [interior_Icc] at ht
        exact ht.1
      have ht1 : 1 < t := hβ1.trans htβ
      have htσ : t ≤ σ := htI.2.trans hτσ
      have hslope := perturbationSlope_shift_one_le (D := D) (d := d)
        (u := t - 1) (σ := σ) hlog hd (by linarith) (by linarith)
      have hC : (1 + σ * d) * (σ + 1) ^ d / Real.log D ≤ ρ :=
        (div_le_iff₀ hlog).2 (by simpa [mul_comm] using hDlarge)
      have hslopeρ : perturbationSlope D d 1 (t - 1) ≤ ρ := hslope.trans hC
      have htt : 0 < t * (t - 1) := mul_pos (zero_lt_one.trans ht1) (sub_pos.mpr ht1)
      have httσ : t * (t - 1) ≤ σ * (σ - 1) := by nlinarith
      have hratio : ρ ≤ (1 + Δ) / (t * (t - 1)) := by
        rw [le_div_iff₀ htt]
        calc
          ρ * (t * (t - 1)) ≤ ρ * (σ * (σ - 1)) :=
            mul_le_mul_of_nonneg_left httσ hρ.le
          _ ≤ 1 + Δ := hshort
      have hbracket : perturbationSlope D d 1 (t - 1) -
          (1 + Δ) / (t * (t - 1)) ≤ 0 := by linarith
      have hp0 : 0 ≤ perturbation D d 1 (t - 1) := by
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (zero_lt_one.trans ht1).le _) hlog.le
        simpa [perturbation] using (show 0 ≤ 1 + t ^ d / Real.log D by linarith)
      have hr0 : 0 ≤ (t / (t - 1)) ^ (1 + Δ) := Real.rpow_nonneg
        (div_nonneg (zero_lt_one.trans ht1).le (sub_pos.mpr ht1).le) _
      have hβ0 : 0 ≤ β - 1 := by linarith
      have hderiv : deriv f t =
          ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) := by
        have hraw := (((hasDerivAt_shifted_perturbation
          (D := D) (d := d) (t := t) hlog ht1).const_mul (β - 1)).mul
          (h2Sieve_hasDerivAt_ratio_rpow (Δ := Δ) (t := t) ht1)).deriv
        change deriv ((fun y => (β - 1) * perturbation D d 1 (y - 1)) *
          fun x => (x / (x - 1)) ^ (1 + Δ)) t = _
        rw [hraw]
        ring
      rw [hderiv]
      rw [show ((β - 1) * perturbation D d 1 (t - 1)) *
              perturbationSlope D d 1 (t - 1) * (t / (t - 1)) ^ (1 + Δ) +
            ((β - 1) * perturbation D d 1 (t - 1)) *
              (-((1 + Δ) * (t / (t - 1)) ^ (1 + Δ) / (t * (t - 1)))) =
          (β - 1) * perturbation D d 1 (t - 1) *
            (t / (t - 1)) ^ (1 + Δ) *
              (perturbationSlope D d 1 (t - 1) - (1 + Δ) / (t * (t - 1))) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hβ0 hp0) hr0) hbracket
  intro x hx y hy hxy
  change qD H ErrorSign.plus D d Δ y * y ≤ qD H ErrorSign.plus D d Δ x * x
  rw [hEq x hx, hEq y hy]
  exact hf ⟨hx.1.le, hx.2⟩ ⟨hy.1.le, hy.2⟩ hxy
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators
open MeasureTheory Set
namespace MathlibNt.SieveTheory.SwitchingPrinciple
namespace SuzukiLemma144KappaOne
noncomputable def claim14_5VProduct (S : BoundingSieve) (x : ℝ) : ℝ :=
  ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x),
    (1 - S.nu p)
noncomputable def claim14_5Scale
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    (D d Δ σ K s : ℝ) : ℝ :=
  claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
    errorEnvelope H N D d s * (Real.log D) ^ (-Δ)
def Claim14_5Bound
    (Tdisc : ℕ → ℝ → ℝ → ℝ) (S : BoundingSieve) (H : Section13HatLayers)
    (N : ℕ) (D z d Δ σ K s C145 : ℝ) : Prop :=
  Tdisc N D z ≤ C145 * claim14_5Scale S H N D d Δ σ K s
end SuzukiLemma144KappaOne
end MathlibNt.SieveTheory.SwitchingPrinciple
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def suzukiSupportedBelowPowerReal
    (S : BoundingSieve) (x : ℝ) : Finset ℕ :=
  S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x)
noncomputable def suzukiSourceOuterCarrierPowerReal
    (n D : ℕ) (x : ℝ) (P : Finset ℕ) : Finset ℕ :=
  (P.filter (fun p : ℕ => (p : ℝ) < x)).filter fun p =>
    D ≤ p ^ (n + 2) ∧ (Odd n → p ^ 3 < D)
theorem suzukiSupportedBelow_natCeil_eq_powerReal
    (S : BoundingSieve) {x : ℝ} {z : ℕ} (hx : 0 < x)
    (hz : z = ⌈x⌉₊) :
    suzukiSupportedBelow S z = suzukiSupportedBelowPowerReal S x := by
  ext p
  simp only [suzukiSupportedBelow, suzukiSupportedBelowPowerReal, mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]
theorem suzukiSupportedBelow_filter_natCeil_eq_powerReal
    (S : BoundingSieve) (P : ℕ → Prop) [DecidablePred P]
    {x : ℝ} {z : ℕ} (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter P =
      (suzukiSupportedBelowPowerReal S x).filter P := by
  rw [suzukiSupportedBelow_natCeil_eq_powerReal S hx hz]
theorem suzukiSourceBaseCarrier_natCeil_eq_powerReal
    (S : BoundingSieve) (D : ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) =
      (suzukiSupportedBelowPowerReal S x).filter (fun p => D ≤ p ^ 3) := by
  exact suzukiSupportedBelow_filter_natCeil_eq_powerReal S _ hx hz
theorem suzukiSourceOuterCarrier_natCeil_eq_powerReal
    (n D : ℕ) (P : Finset ℕ) {x : ℝ} {z : ℕ}
    (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceOuterCarrier n D z P =
      suzukiSourceOuterCarrierPowerReal n D x P := by
  ext p
  simp only [suzukiSourceOuterCarrier, suzukiSourceOuterCarrierPowerReal,
    mem_filter]
  rw [nat_lt_natCeil_iff_lt_real hx hz]
theorem suzukiSourceV_succ_natCeil_eq_powerReal
    (S : BoundingSieve) {n D z : ℕ} {x : ℝ}
    (hn : 0 < n) (hx : 0 < x) (hz : z = ⌈x⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D x S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
  rw [suzukiSourceV_succ_of_pos S hn]
  rw [suzukiSourceOuterCarrier_natCeil_eq_powerReal _ _ _ hx hz]
theorem suzukiSourceV_succ_natCeil_rpow_eq
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hn : 0 < n) (hD : 0 < D)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiSourceV S (n + 1) D z =
      ∑ p ∈ suzukiSourceOuterCarrierPowerReal
          (n + 1) D ((D : ℝ) ^ (1 / s)) S.prodPrimes.primeFactors,
        S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p :=
  suzukiSourceV_succ_natCeil_eq_powerReal S hn
    (natCast_rpow_one_div_pos hD s) hz
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Real Finset
namespace MathlibNt.SieveTheory.SwitchingPrinciple
noncomputable def suzukiPrimeMassBelow (S : BoundingSieve) (z : ℝ) : ℝ :=
  ∑ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z), S.nu p
theorem lemmaFourteenOne_localProduct_mass
    {S : BoundingSieve} {K z : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hz : 2 ≤ z) :
    suzukiPrimeMassBelow S z ≤
      Real.log (Real.log z / Real.log 2) +
        Real.log (1 + K / Real.log 2) := by
  classical
  let A := S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z)
  have hprime (p : ℕ) (hp : p ∈ A) : p.Prime := by
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hdiv (p : ℕ) (hp : p ∈ A) : p ∣ S.prodPrimes := by
    exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).2.1
  have hnu_pos (p : ℕ) (hp : p ∈ A) : 0 < S.nu p :=
    S.nu_pos_of_prime p (hprime p hp) (hdiv p hp)
  have hone_sub_pos (p : ℕ) (hp : p ∈ A) : 0 < 1 - S.nu p :=
    sub_pos.mpr (S.nu_lt_one_of_prime p (hprime p hp) (hdiv p hp))
  have hterm (p : ℕ) (hp : p ∈ A) :
      S.nu p ≤ -Real.log (1 - S.nu p) := by
    have hlog := Real.log_le_sub_one_of_pos (hone_sub_pos p hp)
    linarith
  have hmass_log :
      (∑ p ∈ A, S.nu p) ≤
        Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
    calc
      (∑ p ∈ A, S.nu p) ≤ ∑ p ∈ A, -Real.log (1 - S.nu p) := by
        exact Finset.sum_le_sum fun p hp => hterm p hp
      _ = ∑ p ∈ A, Real.log ((1 - S.nu p)⁻¹) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Real.log_inv]
      _ = Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := by
        rw [Real.log_prod]
        intro p hp
        exact inv_ne_zero (ne_of_gt (hone_sub_pos p hp))
  have hA :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z) = A := by
    ext p
    simp only [A, Finset.mem_filter]
    constructor
    · exact fun hp => ⟨hp.1, hp.2.2⟩
    · rintro ⟨hpS, hpz⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
      exact ⟨hpS, (by exact_mod_cast hpprime.two_le), hpz⟩
  have hprod_le :
      (∏ p ∈ A, (1 - S.nu p)⁻¹) ≤
        Real.log z / Real.log 2 * (1 + K / Real.log 2) := by
    have h := hlocal 2 z (by norm_num) hz
    simpa only [hA] using h
  have hprod_pos : 0 < ∏ p ∈ A, (1 - S.nu p)⁻¹ := by
    apply Finset.prod_pos
    intro p hp
    exact inv_pos.mpr (hone_sub_pos p hp)
  have hlog_le := Real.log_le_log hprod_pos hprod_le
  have hlog_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_z_pos : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz)
  have hfirst_pos : 0 < Real.log z / Real.log 2 := div_pos hlog_z_pos hlog_two_pos
  have hbound_pos :
      0 < Real.log z / Real.log 2 * (1 + K / Real.log 2) :=
    hprod_pos.trans_le hprod_le
  have hsecond_pos : 0 < 1 + K / Real.log 2 :=
    by nlinarith
  unfold suzukiPrimeMassBelow
  change (∑ p ∈ A, S.nu p) ≤ _
  calc
    (∑ p ∈ A, S.nu p) ≤ Real.log (∏ p ∈ A, (1 - S.nu p)⁻¹) := hmass_log
    _ ≤ Real.log (Real.log z / Real.log 2 * (1 + K / Real.log 2)) := hlog_le
    _ = Real.log (Real.log z / Real.log 2) + Real.log (1 + K / Real.log 2) := by
      rw [Real.log_mul (ne_of_gt hfirst_pos) (ne_of_gt hsecond_pos)]
end MathlibNt.SieveTheory.SwitchingPrinciple
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
noncomputable def suzukiElementaryMass (S : BoundingSieve) (n z : ℕ) : ℝ :=
  ∑ t ∈ (suzukiSupportedBelow S z).powersetCard n,
    ∏ p ∈ t, S.nu p
private theorem elementaryMass_recurrence (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S (n + 1) z =
      ∑ p ∈ suzukiSupportedBelow S z,
        S.nu p * suzukiElementaryMass S n p := by
  induction z with
  | zero =>
      unfold suzukiElementaryMass
      have hs : suzukiSupportedBelow S 0 = ∅ := by
        ext p
        simp [suzukiSupportedBelow]
      rw [hs, powersetCard_eq_empty.mpr (by simp)]
      simp
  | succ z ih =>
      by_cases hz : z ∈ S.prodPrimes.primeFactors
      · have hs : suzukiSupportedBelow S (z + 1) =
            insert z (suzukiSupportedBelow S z) := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter, mem_insert]
          constructor
          · rintro ⟨hpP, hpz⟩
            rcases Nat.lt_succ_iff.mp hpz with hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hpP, hlt⟩
          · rintro (rfl | ⟨hpP, hpz⟩)
            · exact ⟨hz, Nat.lt_succ_self _⟩
            · exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        have hnot : z ∉ suzukiSupportedBelow S z := by
          simp [suzukiSupportedBelow]
        unfold suzukiElementaryMass at ih
        unfold suzukiElementaryMass
        rw [hs, powersetCard_succ_insert hnot n]
        rw [sum_union]
        · rw [sum_insert hnot, ih]
          rw [sum_image]
          · have hsum :
                (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ insert z x, S.nu p) =
                S.nu z * (∑ x ∈ powersetCard n (suzukiSupportedBelow S z),
                  ∏ p ∈ x, S.nu p) := by
              rw [Finset.mul_sum]
              apply sum_congr rfl
              intro x hx
              have hzx : z ∉ x := fun hzx =>
                hnot ((mem_powersetCard.mp hx).1 hzx)
              rw [prod_insert hzx]
            rw [hsum]
            ring
          · intro a ha b hb hab
            have hza : z ∉ a := fun hza =>
              hnot ((mem_powersetCard.mp ha).1 hza)
            have hzb : z ∉ b := fun hzb =>
              hnot ((mem_powersetCard.mp hb).1 hzb)
            have h := congrArg (fun t : Finset ℕ => t.erase z) hab
            simpa [hza, hzb] using h
        · rw [disjoint_left]
          intro t htold htnew
          rw [mem_powersetCard] at htold
          rw [mem_image] at htnew
          rcases htnew with ⟨u, hu, rfl⟩
          exact hnot (htold.1 (mem_insert_self z u))
      · have hs : suzukiSupportedBelow S (z + 1) =
            suzukiSupportedBelow S z := by
          ext p
          simp only [suzukiSupportedBelow, mem_filter]
          constructor
          · rintro ⟨hpP, hpz⟩
            have hpne : p ≠ z := fun h => hz (h ▸ hpP)
            exact ⟨hpP, lt_of_le_of_ne (Nat.lt_succ_iff.mp hpz) hpne⟩
          · rintro ⟨hpP, hpz⟩
            exact ⟨hpP, hpz.trans (Nat.lt_succ_self z)⟩
        unfold suzukiElementaryMass at ih ⊢
        rw [hs]
        exact ih
private theorem elementaryMass_nonneg (S : BoundingSieve) (n z : ℕ) :
    0 ≤ suzukiElementaryMass S n z := by
  unfold suzukiElementaryMass
  apply sum_nonneg
  intro t ht
  apply prod_nonneg
  intro p hp
  have htSub := (mem_powersetCard.mp ht).1 hp
  exact h2Sieve_nu_nonneg_of_mem_primeFactors S (mem_filter.mp htSub).1
private theorem sourceDiscreteEuler_le_one (S : BoundingSieve) (z : ℕ) :
    sourceDiscreteEuler S z ≤ 1 := by
  unfold sourceDiscreteEuler
  apply prod_le_one
  · intro p hp
    have hpP := (mem_filter.mp hp).1
    have hlt := S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1
    linarith
  · intro p hp
    have hnu := h2Sieve_nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1
    linarith
theorem suzukiSourceV_le_elementaryMass
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤ suzukiElementaryMass S n z := by
  induction n using Nat.twoStepInduction generalizing D z with
  | zero =>
      simp [suzukiSourceV, suzukiElementaryMass]
  | one =>
      rw [suzukiSourceV_one, elementaryMass_recurrence S 0 z]
      have hsub :
          (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3) ⊆
            suzukiSupportedBelow S z := filter_subset _ _
      calc
        (∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
            S.nu p * sourceDiscreteEuler S p) ≤
            ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p => D ≤ p ^ 3),
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum
                intro p hp
                have hpP := (mem_filter.mp (mem_filter.mp hp).1).1
                have hnu := h2Sieve_nu_nonneg_of_mem_primeFactors S hpP
                have he := sourceDiscreteEuler_le_one S p
                simpa [suzukiElementaryMass, suzukiSupportedBelow] using
                  (mul_le_mul_of_nonneg_left he hnu)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S 0 p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (h2Sieve_nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (elementaryMass_nonneg S 0 p)
  | more n ih0 ih1 =>
      rw [suzukiSourceV_succ_of_pos S (n := n + 1) (by omega)]
      rw [elementaryMass_recurrence S (n + 1) z]
      have hsub :
          suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors ⊆
            suzukiSupportedBelow S z := by
        intro p hp
        exact (mem_filter.mp hp).1
      calc
        (∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
            S.nu p * suzukiSourceV S (n + 1) (D ⌈/⌉ p) p) ≤
            ∑ p ∈ suzukiSourceOuterCarrier (n + 2) D z S.prodPrimes.primeFactors,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum
                intro p hp
                exact mul_le_mul_of_nonneg_left (ih1 (D := D ⌈/⌉ p) (z := p))
                  (h2Sieve_nu_nonneg_of_mem_primeFactors S (mem_filter.mp (mem_filter.mp hp).1).1)
        _ ≤ ∑ p ∈ suzukiSupportedBelow S z,
              S.nu p * suzukiElementaryMass S (n + 1) p := by
                apply sum_le_sum_of_subset_of_nonneg hsub
                intro p hp _
                exact mul_nonneg
                  (h2Sieve_nu_nonneg_of_mem_primeFactors S (mem_filter.mp hp).1)
                  (elementaryMass_nonneg S (n + 1) p)
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
theorem suzukiElementaryMass_le_pow_div_factorial
    (S : BoundingSieve) (n z : ℕ) :
    suzukiElementaryMass S n z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial := by
  have hnu : ∀ p ∈ suzukiSupportedBelow S z, 0 ≤ S.nu p := by
    intro p hp
    have hpP := (mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hmul := LinearSieve.factorial_mul_sum_powersetCard_prod_le_pow_sum
    (suzukiSupportedBelow S z) S.nu hnu n
  have hfac : (0 : ℝ) < n.factorial := by positivity
  unfold suzukiElementaryMass
  apply (le_div_iff₀ hfac).2
  simpa [mul_comm] using hmul
theorem suzukiSourceV_le_pow_div_factorial
    (S : BoundingSieve) (n D z : ℕ) :
    suzukiSourceV S n D z ≤
      (∑ p ∈ suzukiSupportedBelow S z, S.nu p) ^ n / n.factorial :=
  (suzukiSourceV_le_elementaryMass S n D z).trans
    (suzukiElementaryMass_le_pow_div_factorial S n z)
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory
noncomputable def suzukiExponentialTail (L : ℝ) (M : ℕ) : ℝ :=
  ∑' n : ℕ, if M ≤ n then L ^ n / (n.factorial : ℝ) else 0
def SuzukiLemma141Majorant (S : BoundingSieve) (D z : ℕ) (L : ℝ) : Prop :=
  ∀ n : ℕ, suzukiSourceV S n D z ≤ L ^ n / (n.factorial : ℝ)
theorem suzukiActualT_le_exponentialTail_of_support
    (S : BoundingSieve) {N D z M : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hzero : ∀ n : ℕ, n < M → suzukiSourceV S n D z = 0)
    (h141 : SuzukiLemma141Majorant S D z L) :
    suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
  rw [suzukiActualT_eq_parity_sum]
  let f : ℕ → ℝ := fun n =>
    if M ≤ n then L ^ n / (n.factorial : ℝ) else 0
  have hf : Summable f := by
    have hfull : Summable (fun n : ℕ => L ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial L
    have hi := hfull.indicator (Set.Ici M)
    apply hi.congr
    intro n
    by_cases hMn : M ≤ n
    · have hnmem : n ∈ Set.Ici M := hMn
      simp [f, Set.indicator, hnmem, hMn]
    · have hnmem : n ∉ Set.Ici M := by simpa using hMn
      simp [f, Set.indicator, hnmem, hMn]
  calc
    (∑ n ∈ suzukiActualParityCarrier N, suzukiSourceV S n D z) =
        ∑ n ∈ suzukiActualParityCarrier N,
          (if M ≤ n then suzukiSourceV S n D z else 0) := by
      apply Finset.sum_congr rfl
      intro n hn
      by_cases hMn : M ≤ n
      · simp [hMn]
      · rw [if_neg hMn, hzero n (Nat.lt_of_not_ge hMn)]
    _ ≤ ∑ n ∈ suzukiActualParityCarrier N, f n := by
      apply Finset.sum_le_sum
      intro n hn
      by_cases hMn : M ≤ n
      · simpa [f, hMn] using h141 n
      · simp [f, hMn]
    _ ≤ ∑' n : ℕ, f n := by
      apply hf.sum_le_tsum (suzukiActualParityCarrier N)
      intro n hn
      by_cases hMn : M ≤ n
      · simp only [f, if_pos hMn]
        exact div_nonneg (pow_nonneg hL n) (by positivity)
      · simp [f, hMn]
    _ = suzukiExponentialTail L M := by
      simp only [suzukiExponentialTail, f]
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
theorem suzukiSourceLowerCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
        (fun p => D ≤ p ^ (n + 2)) = ∅ := by
  ext p
  constructor
  · intro hp
    simp only [Finset.mem_filter, suzukiSupportedBelowPowerReal] at hp
    rcases hp with ⟨⟨hpP, hplt⟩, hDpow⟩
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpP
    have hpowlt : p ^ (n + 2) < D :=
      h2Sieve_nat_pow_lt_of_lt_rpow_one_div hD hs hplt hpPrime.one_le (by
        exact_mod_cast hns)
    omega
  · intro hp
    simp at hp
theorem suzukiSourceOuterCarrier_rpow_eq_empty
    (S : BoundingSieve) {n D : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 0 < s) (hns : (n : ℝ) + 2 ≤ s) :
    suzukiSourceOuterCarrierPowerReal n D ((D : ℝ) ^ (1 / s))
        S.prodPrimes.primeFactors = ∅ := by
  have hempty := suzukiSourceLowerCarrier_rpow_eq_empty S hD hs hns
  ext prime
  constructor
  · intro hp
    have hpLower : prime ∈
        (suzukiSupportedBelowPowerReal S ((D : ℝ) ^ (1 / s))).filter
          (fun p => D ≤ p ^ (n + 2)) :=
      Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
    rw [hempty] at hpLower
    exact hpLower
  · intro hp
    simp at hp
theorem suzukiSourceV_eq_zero_below_natCeil_rpow
    (S : BoundingSieve) {n D z : ℕ} {s : ℝ}
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
    (hn : n ≤ ⌊s - 2⌋₊) :
    suzukiSourceV S n D z = 0 := by
  have hs0 : 0 < s := by linarith
  have hfloor : (⌊s - 2⌋₊ : ℝ) ≤ s - 2 :=
    Nat.floor_le (sub_nonneg.mpr hs)
  have hns : (n : ℝ) + 2 ≤ s := by
    have hcast : (n : ℝ) ≤ (⌊s - 2⌋₊ : ℕ) := by exact_mod_cast hn
    linarith
  cases n with
  | zero => rfl
  | succ k =>
      cases k with
      | zero =>
          rw [suzukiSourceV_one]
          rw [suzukiSourceBaseCarrier_natCeil_eq_powerReal S D
            (natCast_rpow_one_div_pos (by omega : 0 < D) s) hz]
          have hempty := suzukiSourceLowerCarrier_rpow_eq_empty
            (S := S) (n := 1) hD hs0 (by simpa using hns)
          rw [hempty]
          simp
      | succ k =>
          rw [suzukiSourceV_succ_natCeil_rpow_eq S
            (n := k + 1) (D := D) (z := z) (s := s)
            (by omega) (by omega) hz]
          have hempty := suzukiSourceOuterCarrier_rpow_eq_empty
            (S := S) (n := k + 2) hD hs0 (by
              norm_num at hns ⊢
              linarith)
          rw [hempty]
          simp
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
noncomputable def suzukiSourceL (z K : ℝ) : ℝ :=
  Real.log (Real.log z / Real.log 2) +
    Real.log (1 + K / Real.log 2)
theorem suzukiPrimeMassBelow_natCast (S : BoundingSieve) (z : ℕ) :
    (∑ p ∈ suzukiSupportedBelow S z, S.nu p) =
      suzukiPrimeMassBelow S (z : ℝ) := by
  unfold suzukiSupportedBelow suzukiPrimeMassBelow
  congr 1
  ext p
  simp
theorem suzukiLemma14_1_pointwise_of_localProduct
    (S : BoundingSieve) {K : ℝ} (n D z : ℕ)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hz : 2 ≤ z) :
    suzukiSourceV S n D z ≤
      suzukiSourceL (z : ℝ) K ^ n / (n.factorial : ℝ) := by
  let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
  have hA : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro p hp
    have hpP := (Finset.mem_filter.mp hp).1
    exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
      (Nat.mem_primeFactors.mp hpP).2.1).le
  have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hAL : A ≤ suzukiSourceL (z : ℝ) K := by
    dsimp only [A]
    rw [suzukiPrimeMassBelow_natCast S z]
    exact lemmaFourteenOne_localProduct_mass hlocal hzR
  have hpow : A ^ n ≤ suzukiSourceL (z : ℝ) K ^ n := by
    exact pow_le_pow_left₀ hA hAL n
  exact (suzukiSourceV_le_pow_div_factorial S n D z).trans
    (div_le_div_of_nonneg_right hpow (by positivity))
theorem suzukiLemma14_3_natCeil_uniform_explicit
    (S : BoundingSieve) {N D z : ℕ} {s K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 2 ≤ s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
          ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
        Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  let M := ⌊s - 2⌋₊ + 1
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hpow_gt_one : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    exact Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hzgt : 1 < z := by
    rw [hz, Nat.lt_ceil]
    simpa [one_div] using hpow_gt_one
  have hz2 : 2 ≤ z := by omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hzR : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal hzR
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L M := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      dsimp only [M] at hn
      exact suzukiSourceV_eq_zero_below_natCeil_rpow S hD hs hz (by omega)
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp :
      suzukiExponentialTail L M ≤
        L ^ M / (M.factorial : ℝ) * Real.exp L := by
    exact (suzuki_lemma14_2_infinite_tail L M hL).2
  exact htail.trans hexp
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def sourceSigma (D d : ℝ) : ℝ :=
  (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D))
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def Proposition131TailDecayContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
    4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / M ^ 2) * weightedHat H sign s
def FixedCompactPerturbationContract (d M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ), 2 + sign.epsilon ≤ s → s ≤ M →
      perturbation D d 0 (M + 2) ≤ 2 * perturbation D d 0 s
def Lemma133WeightedHeadContract
    (H : Section13HatLayers) (d Δ gap M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ), 2 + sign.epsilon ≤ s → s ≤ M →
      (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
        (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          (1 - gap / (4 * M)) * lambda H sign D d 0 s
noncomputable def claim146iiiFixedM (C gap : ℝ) : ℝ :=
  max 4 (16 * C / gap + 1)
lemma lambda_pos_of_source_range
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {D d s : ℝ} (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s) :
    0 < lambda H sign D d 0 s := by
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  rw [lambda_eq_perturb_mul_weightedHat]
  apply mul_pos
  · apply Real.rpow_pos_of_pos
    have : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (zero_le_one.trans hs1.le) _) hlog.le
    simpa only [add_zero] using (add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 1) this)
  · exact mul_pos (sq_pos_of_pos (zero_lt_one.trans hs1))
      (hH.positive sign s (zero_lt_one.trans hs1))
lemma lambda_fixed_endpoint_decay
    {H : Section13HatLayers} {d C M D s : ℝ}
    (sign : ErrorSign) (hM : 4 ≤ M) (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s)
    (h131 : weightedHat H sign (M + 2) ≤
      (C / M ^ 2) * weightedHat H sign s)
    (hpert : perturbation D d 0 (M + 2) ≤
      2 * perturbation D d 0 s)
    (hpos : ∀ sign t, 0 < t → 0 < H.T sign t) :
    lambda H sign D d 0 (M + 2) ≤
      (2 * C / M ^ 2) * lambda H sign D d 0 s := by
  have hMpos : 0 < M := by linarith
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hWend : 0 ≤ weightedHat H sign (M + 2) := by
    exact mul_nonneg (sq_nonneg _) (hpos sign (M + 2) (by linarith)).le
  have hPs : 0 ≤ perturbation D d 0 s := by
    exact Real.rpow_nonneg (by
      have hlog := (Real.log_pos hD).le
      have hu : 0 ≤ s ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg hspos.le _) hlog
      simpa [perturbation] using (show 0 ≤ 1 + s ^ d / Real.log D by linarith)) _
  rw [lambda_eq_perturb_mul_weightedHat, lambda_eq_perturb_mul_weightedHat]
  calc
    perturbation D d 0 (M + 2) * weightedHat H sign (M + 2) ≤
        (2 * perturbation D d 0 s) * weightedHat H sign (M + 2) :=
      mul_le_mul_of_nonneg_right hpert hWend
    _ ≤ (2 * perturbation D d 0 s) *
        ((C / M ^ 2) * weightedHat H sign s) :=
      mul_le_mul_of_nonneg_left h131 (mul_nonneg (by norm_num) hPs)
    _ = (2 * C / M ^ 2) *
        (perturbation D d 0 s * weightedHat H sign s) := by ring
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def Section13HatAsymptoticContract (H : Section13HatLayers) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M : ℝ), 4 ≤ M →
    weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
        weightedHat H sign M
theorem weightedHat_antitoneOn_Icc_closed
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s M : ℝ}
    (hs : 2 + sign.epsilon ≤ s) :
    AntitoneOn (weightedHat H sign) (Icc s M) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have hs0 : 0 < s := by linarith
  apply antitoneOn_of_deriv_nonpos (convex_Icc s M)
  · exact (continuousOn_id.pow 2).mul
      ((hH.continuous sign).mono (by
        intro x hx
        exact hs0.trans_le hx.1))
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    exact (hH.dde sign x (lt_of_le_of_lt hs hx'.1)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Ioo s M := by simpa only [interior_Icc] using hx
    rw [(hH.dde sign x (lt_of_le_of_lt hs hx'.1)).deriv]
    have hx0 : 0 ≤ x := (hs0.trans hx'.1).le
    have hs2 : 2 ≤ s := by linarith
    have hxm1 : 0 < x - 1 := by linarith [hs2, hx'.1]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx0)
      (le_of_lt (hH.positive sign.opposite (x - 1) hxm1))
theorem proposition131_source_strength_tail_decay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (M s : ℝ),
      4 ≤ M → 2 + sign.epsilon ≤ s → s ≤ M →
      weightedHat H sign (M + 2) ≤
        (C / (M * Real.log (Real.exp 1 * M)) ^ 2) *
          weightedHat H sign s := by
  obtain ⟨C, hC, hAdjacent⟩ := hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hmono : weightedHat H sign M ≤ weightedHat H sign s :=
    weightedHat_antitoneOn_Icc_closed hH sign hs
      (show s ∈ Icc s M by exact ⟨le_rfl, hsM⟩)
      (show M ∈ Icc s M by exact ⟨hsM, le_rfl⟩) hsM
  have hMpos : 0 < M := by linarith
  have hlog : 0 < Real.log (Real.exp 1 * M) :=
    lt_of_lt_of_le zero_lt_one (h2Sieve_log_e_mul_ge_one hM)
  have hcoef : 0 ≤ C /
      (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    div_nonneg hC (sq_nonneg _)
  exact (hAdjacent sign M hM).trans
    (mul_le_mul_of_nonneg_left hmono hcoef)
theorem section13HatAsymptoticContract_implies_proposition131TailDecay
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (hAsymp : Section13HatAsymptoticContract H) :
    Proposition131TailDecayContract H := by
  obtain ⟨C, hC, hstrong⟩ :=
    proposition131_source_strength_tail_decay hH hAsymp
  refine ⟨C, hC, ?_⟩
  intro sign M s hM hs hsM
  have hMpos : 0 < M := by linarith
  have hL : 1 ≤ Real.log (Real.exp 1 * M) := h2Sieve_log_e_mul_ge_one hM
  have hML : M ≤ M * Real.log (Real.exp 1 * M) := by
    nlinarith
  have hsq : M ^ 2 ≤ (M * Real.log (Real.exp 1 * M)) ^ 2 :=
    (sq_le_sq₀ hMpos.le (mul_nonneg hMpos.le (zero_le_one.trans hL))).2 hML
  have hcoef : C / (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C / M ^ 2 :=
    div_le_div_of_nonneg_left hC (sq_pos_of_pos hMpos) hsq
  have hWs : 0 ≤ weightedHat H sign s := by
    have hs0 : 0 < s := by
      have heps : 0 ≤ sign.epsilon := by
        cases sign <;> simp [ErrorSign.epsilon]
      linarith
    exact (mul_pos (sq_pos_of_pos hs0) (hH.positive sign s hs0)).le
  exact (hstrong sign M s hM hs hsM).trans
    (mul_le_mul_of_nonneg_right hcoef hWs)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def section10Pairing
    (R r : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * r s * R s - ∫ t in s - 1..s, r (t + 1) * R t
structure Section10DDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s → section10Pairing R adjoint s = 0
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def section13Phat (H : Section13HatLayers) (s : ℝ) : ℝ :=
  H.T .plus s - H.T .minus s
def section13Qhat (H : Section13HatLayers) (s : ℝ) : ℝ :=
  H.T .plus s + H.T .minus s
theorem section13Hat_hasDerivAt
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {s : ℝ} (hs : 2 + sign.epsilon < s) :
    HasDerivAt (H.T sign)
      (-(2 * H.T sign s + H.T sign.opposite (s - 1)) / s) s := by
  have hs0 : s ≠ 0 := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hw := hH.dde sign s hs
  have hsquare : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
    simpa using (hasDerivAt_pow 2 s)
  have hquot := hw.div hsquare (pow_ne_zero 2 hs0)
  have hfun : H.T sign =ᶠ[𝓝 s] weightedHat H sign / (fun x : ℝ => x ^ 2) := by
    filter_upwards [eventually_ne_nhds hs0] with x hx
    simp [weightedHat, hx]
  have hT := hquot.congr_of_eventuallyEq hfun
  apply hT.congr_deriv
  change
    ((-s * H.T sign.opposite (s - 1)) * s ^ 2 -
      (s ^ 2 * H.T sign s) * (2 * s)) / (s ^ 2) ^ 2 =
    -(2 * H.T sign s + H.T sign.opposite (s - 1)) / s
  field_simp [hs0]
  ring
theorem section13Qhat_dde
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (section13Qhat H)
      (-(2 * section13Qhat H s + section13Qhat H (s - 1)) / s) s := by
  have hp := section13Hat_hasDerivAt hH .plus (by
    show 2 + ErrorSign.epsilon .plus < s
    norm_num [ErrorSign.epsilon]
    exact hs)
  have hm := section13Hat_hasDerivAt hH .minus (by simp [ErrorSign.epsilon]; linarith)
  change HasDerivAt (fun x => H.T .plus x + H.T .minus x) _ s
  apply (hp.add hm).congr_deriv
  dsimp [section13Qhat,ErrorSign.opposite]
  ring
theorem section13Phat_dde
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (section13Phat H)
      (-(2 * section13Phat H s - section13Phat H (s - 1)) / s) s := by
  have hp := section13Hat_hasDerivAt hH .plus (by
    show 2 + ErrorSign.epsilon .plus < s
    norm_num [ErrorSign.epsilon]
    exact hs)
  have hm := section13Hat_hasDerivAt hH .minus (by simp [ErrorSign.epsilon]; linarith)
  change HasDerivAt (fun x => H.T .plus x - H.T .minus x) _ s
  apply (hp.sub hm).congr_deriv
  dsimp [section13Phat,ErrorSign.opposite]
  ring
theorem section13Qhat_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2) :
    ContinuousOn (section13Qhat H) (Ioi 0) := by
  change ContinuousOn (fun s => H.T .plus s + H.T .minus s) (Ioi 0)
  exact (hH.continuous .plus).add (hH.continuous .minus)
theorem section13Qhat_pos
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {s : ℝ} (hs : 0 < s) : 0 < section13Qhat H s := by
  exact add_pos (hH.positive .plus s hs) (hH.positive .minus s hs)
theorem section13_comparison_of_P_abs_le
    {H : Section13HatLayers} {ρ s : ℝ} (_hρ0 : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hP : |section13Phat H s| ≤ ρ * section13Qhat H s) :
    ((1 - ρ) / 2) * section13Qhat H s ≤ H.T .plus s ∧
      H.T .plus s ≤ ((1 + ρ) / 2) * section13Qhat H s ∧
    ((1 - ρ) / 2) * section13Qhat H s ≤ H.T .minus s ∧
      H.T .minus s ≤ ((1 + ρ) / 2) * section13Qhat H s := by
  have habs := (abs_le).mp hP
  have hlo : -(ρ * section13Qhat H s) ≤ section13Phat H s := habs.1
  have hhi : section13Phat H s ≤ ρ * section13Qhat H s := habs.2
  have hplus : H.T .plus s = (section13Qhat H s + section13Phat H s) / 2 := by
    simp [section13Qhat, section13Phat]
  have hminus : H.T .minus s = (section13Qhat H s - section13Phat H s) / 2 := by
    simp [section13Qhat, section13Phat]
  rw [hplus, hminus]
  constructor
  · ring_nf at ⊢
    nlinarith
  constructor
  · ring_nf at ⊢
    nlinarith
  constructor
  · ring_nf at ⊢
    nlinarith
  · ring_nf at ⊢
    nlinarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def section10SignedPairing (b : ℝ) (R r : ℝ → ℝ) (s : ℝ) : ℝ :=
  s * r s * R s - b * ∫ t in s - 1..s, r (t + 1) * R t
theorem section10SignedPairing_hasDerivAt_zero
    {a b β s : ℝ} {R r : ℝ → ℝ}
    (hRcont : Continuous R) (hrcont : Continuous r)
    (_hs : β < s) (hs0 : s ≠ 0)
    (hR : HasDerivAt R (-(a * R s + b * R (s - 1)) / s) s)
    (hr : HasDerivAt (fun u => u * r u) (a * r s + b * r (s + 1)) s) :
    HasDerivAt (section10SignedPairing b R r) 0 s := by
  let f : ℝ → ℝ := fun t => r (t + 1) * R t
  have hf : Continuous f := (hrcont.comp (continuous_id.add continuous_const)).mul hRcont
  have hint := h2Sieve_movingWindow_hasDerivAt hf s
  have hprod := hr.mul hR
  have hout := hprod.sub (hint.const_mul b)
  have hev :
      ((fun u => u * r u) * R - fun y => b * ∫ t in y - 1..y, f t) =ᶠ[𝓝 s]
        section10SignedPairing b R r := by
    filter_upwards [] with u
    rfl
  have hout' := hout.congr_of_eventuallyEq hev.symm
  apply hout'.congr_deriv
  simp only [f, sub_add_cancel]
  field_simp [hs0]
  ring
theorem section10SignedPairing_eq_of_dde
    {a b β x y : ℝ} {R r : ℝ → ℝ}
    (hxy : x ≤ y) (hβ : 1 ≤ β) (hx : β < x)
    (hRcont : Continuous R) (hrcont : Continuous r)
    (hR : ∀ s, β < s →
      HasDerivAt R (-(a * R s + b * R (s - 1)) / s) s)
    (hr : ∀ s, 0 < s →
      HasDerivAt (fun u => u * r u) (a * r s + b * r (s + 1)) s) :
    section10SignedPairing b R r y = section10SignedPairing b R r x := by
  have hx0 : 0 < x := by
    linarith
  have hd : ∀ s ∈ Icc x y, HasDerivAt (section10SignedPairing b R r) 0 s := by
    intro s hs
    have hβs : β < s := hx.trans_le hs.1
    exact section10SignedPairing_hasDerivAt_zero hRcont hrcont hβs
      (ne_of_gt (hx0.trans_le hs.1)) (hR s hβs) (hr s (hx0.trans_le hs.1))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
    (HasDerivAt.continuousOn hd)
    (fun s hs => hd s ⟨hs.1.le, hs.2.le⟩)
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x y)
  norm_num at hFTC
  linarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def Section13HatExponentialDecay (H : Section13HatLayers) : Prop :=
  ∀ sign, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, |H.T sign s| ≤ C * Real.exp (-s)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def section13AdjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2
def section13AdjointMinus (_s : ℝ) : ℝ := 1
theorem section13AdjointPlus_dde (s : ℝ) :
    HasDerivAt (fun u => u * section13AdjointPlus u)
      (2 * section13AdjointPlus s + section13AdjointPlus (s + 1)) s := by
  have h := (hasDerivAt_id s).mul
    (((hasDerivAt_pow 2 s).sub ((hasDerivAt_id s).const_mul 2)).add_const (1 / 2))
  change HasDerivAt (id * fun u : ℝ => u ^ 2 - 2 * u + 1 / 2)
    (2 * section13AdjointPlus s + section13AdjointPlus (s + 1)) s
  apply h.congr_deriv
  norm_num [section13AdjointPlus]
  ring
theorem section13AdjointMinus_dde (s : ℝ) :
    HasDerivAt (fun u => u * section13AdjointMinus u)
      (2 * section13AdjointMinus s - section13AdjointMinus (s + 1)) s := by
  have heq : (fun u : ℝ => u * section13AdjointMinus u) = id := by
    funext u
    simp [section13AdjointMinus]
  rw [heq]
  apply (hasDerivAt_id s).congr_deriv
  norm_num [section13AdjointMinus]
structure Section13HatSourceContract (H : Section13HatLayers) : Prop
    extends Section13HatContract H 2 where
  t5 : Section13HatExponentialDecay H
theorem section13AdjointPlus_eventual_bounds :
    (∀ᶠ s : ℝ in atTop, |section13AdjointPlus s| ≤ 4 * s ^ 2) ∧
    (∀ᶠ s : ℝ in atTop, ∀ t ∈ Ι (s - 1) s,
      |section13AdjointPlus (t + 1)| ≤ 4 * s ^ 2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    rw [abs_of_nonneg]
    · dsimp [section13AdjointPlus]
      nlinarith
    · dsimp [section13AdjointPlus]
      nlinarith [sq_nonneg (s - 1)]
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with s hs
    intro t ht
    have hab : s - 1 ≤ s := by linarith
    have ht' : t ∈ Ioc (s - 1) s := by
      simpa [uIoc_of_le hab] using ht
    rw [abs_of_nonneg]
    · norm_num [section13AdjointPlus]
      have hprod : 0 ≤ (s - t) * (s + t) :=
        mul_nonneg (by linarith [ht'.2]) (by linarith [ht'.1])
      nlinarith
    · norm_num [section13AdjointPlus]
      ring_nf
      have ht1 : (1 : ℝ) ≤ t := by linarith [ht'.1]
      have hsq : (1 : ℝ) ≤ t ^ 2 := by
        calc
          (1 : ℝ) = 1 * 1 := by ring
          _ ≤ t * t := mul_le_mul ht1 ht1 (by norm_num) (by linarith)
          _ = t ^ 2 := by ring
      linarith
theorem section13AdjointMinus_eventual_bounds :
    (∀ᶠ s : ℝ in atTop, |section13AdjointMinus s| ≤ 1 * s ^ 2) ∧
    (∀ᶠ s : ℝ in atTop, ∀ t ∈ Ι (s - 1) s,
      |section13AdjointMinus (t + 1)| ≤ 1 * s ^ 2) := by
  constructor
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [section13AdjointMinus, abs_one, one_mul]
    nlinarith [sq_nonneg (s - 1)]
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    intro t _ht
    rw [section13AdjointMinus, abs_one, one_mul]
    nlinarith [sq_nonneg (s - 1)]
theorem section13Qhat_exponential_decay
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in atTop, |section13Qhat H s| ≤ C * Real.exp (-s) := by
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
  filter_upwards [hp, hm] with s hps hms
  calc
    |section13Qhat H s| ≤ |H.T .plus s| + |H.T .minus s| := by
      exact abs_add_le _ _
    _ ≤ Cp * Real.exp (-s) + Cm * Real.exp (-s) := add_le_add hps hms
    _ = (Cp + Cm) * Real.exp (-s) := by ring
theorem section13Phat_exponential_decay
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ s : ℝ in atTop, |section13Phat H s| ≤ C * Real.exp (-s) := by
  rcases hH.t5 .plus with ⟨Cp, hCp, hp⟩
  rcases hH.t5 .minus with ⟨Cm, hCm, hm⟩
  refine ⟨Cp + Cm, add_nonneg hCp hCm, ?_⟩
  filter_upwards [hp, hm] with s hps hms
  calc
    |section13Phat H s| ≤ |H.T .plus s| + |H.T .minus s| := abs_sub _ _
    _ ≤ Cp * Real.exp (-s) + Cm * Real.exp (-s) := add_le_add hps hms
    _ = (Cp + Cm) * Real.exp (-s) := by ring
theorem section10SignedPairing_tendsto_zero_of_exp_bound
    {R q : ℝ → ℝ} {b C K : ℝ}
    (hb : |b| ≤ 1) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hR : ∀ᶠ s in atTop, |R s| ≤ C * Real.exp (-s))
    (hq : ∀ᶠ s in atTop, |q s| ≤ K * s ^ 2)
    (hqwin : ∀ᶠ s in atTop, ∀ t ∈ Ι (s - 1) s, |q (t + 1)| ≤ K * s ^ 2) :
    Tendsto (section10SignedPairing b R q) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hrhs : Tendsto (fun s : ℝ =>
      (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))))
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 2 * Real.exp (-s)))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2) :
          Tendsto (fun s : ℝ => Real.exp 1 * (s ^ 2 * Real.exp (-s))) atTop
            (𝓝 (Real.exp 1 * 0)))
    have hsum := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).add h2
    have hmul : Tendsto (fun s : ℝ => (C * K) *
        (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))))
        atTop (𝓝 ((C * K) * (0 + 0))) := tendsto_const_nhds.mul hsum
    simpa using hmul
  apply squeeze_zero' (Eventually.of_forall fun s => norm_nonneg _)
    (show ∀ᶠ s in atTop,
      ‖section10SignedPairing b R q s‖ ≤
        (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))) from ?_)
    hrhs
  rcases eventually_atTop.1 hR with ⟨A, hA⟩
  filter_upwards [hq, hqwin, eventually_ge_atTop (max 1 (A + 1))] with s hqs hqw hs
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hAs : A + 1 ≤ s := le_trans (le_max_right _ _) hs
  have hs0 : 0 ≤ s := by linarith
  have hab : s - 1 ≤ s := by linarith
  have hint :
      ‖∫ t in s - 1..s, q (t + 1) * R t‖ ≤
        (K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s))) * |s - (s - 1)| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    have ht' : t ∈ Ioc (s - 1) s := by simpa [uIoc_of_le hab] using ht
    have hRt' : |R t| ≤ C * Real.exp (-t) := hA t (by linarith [ht'.1])
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |q (t + 1)| * |R t| ≤ (K * s ^ 2) * (C * Real.exp (-t)) :=
        mul_le_mul (hqw t ht) hRt' (abs_nonneg _) (mul_nonneg hK (sq_nonneg s))
      _ ≤ (K * s ^ 2) * (C * Real.exp 1 * Real.exp (-s)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (sq_nonneg s))
        calc
          C * Real.exp (-t) ≤ C * (Real.exp 1 * Real.exp (-s)) := by
            apply mul_le_mul_of_nonneg_left _ hC
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith [ht'.1])
          _ = C * Real.exp 1 * Real.exp (-s) := by ring
  rw [show |s - (s - 1)| = 1 by rw [abs_eq_self.mpr] <;> linarith, mul_one] at hint
  simp only [section10SignedPairing]
  calc
    ‖s * q s * R s - b * ∫ t in s - 1..s, q (t + 1) * R t‖ ≤
        ‖s * q s * R s‖ + ‖b * ∫ t in s - 1..s, q (t + 1) * R t‖ := norm_sub_le _ _
    _ ≤ (s * (K * s ^ 2) * (C * Real.exp (-s))) +
        (K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s))) := by
      gcongr
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hqs hs0) (hA s (by linarith))
          (abs_nonneg _) (mul_nonneg hs0 (mul_nonneg hK (sq_nonneg s)))
      · rw [norm_mul, Real.norm_eq_abs]
        calc
          |b| * ‖∫ t in s - 1..s, q (t + 1) * R t‖ ≤
              1 * ‖∫ t in s - 1..s, q (t + 1) * R t‖ :=
            mul_le_mul_of_nonneg_right hb (norm_nonneg _)
          _ ≤ K * s ^ 2 * (C * Real.exp 1 * Real.exp (-s)) := by simpa using hint
    _ = (C * K) * (s ^ 3 * Real.exp (-s) + Real.exp 1 * (s ^ 2 * Real.exp (-s))) := by ring
private def clampAboveTwo (R : ℝ → ℝ) (s : ℝ) : ℝ := R (max s 2)
private theorem clampAboveTwo_continuous {R : ℝ → ℝ}
    (hR : ContinuousOn R (Ioi 0)) : Continuous (clampAboveTwo R) := by
  change Continuous (R ∘ fun s : ℝ => max s 2)
  apply hR.comp_continuous (continuous_id.max continuous_const)
  intro s
  exact lt_of_lt_of_le (by norm_num) (le_max_right s 2)
private theorem pairing_clampAboveTwo {R q : ℝ → ℝ} {b s : ℝ} (hs : 3 < s) :
    section10SignedPairing b (clampAboveTwo R) q s = section10SignedPairing b R q s := by
  have hs2 : 2 ≤ s := by linarith
  simp only [section10SignedPairing, clampAboveTwo, max_eq_left hs2]
  have hi :
      (∫ t in s - 1..s, q (t + 1) * R (max t 2)) =
        ∫ t in s - 1..s, q (t + 1) * R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have hab : s - 1 ≤ s := by linarith
    have ht' : t ∈ Icc (s - 1) s := by simpa [uIcc_of_le hab] using ht
    have ht2 : 2 ≤ t := by linarith [ht'.1]
    simp [max_eq_left ht2]
  rw [hi]
theorem section10SignedPairing_eq_of_dde_on_section13_range
    {b x y : ℝ} {R q : ℝ → ℝ}
    (hxy : x ≤ y) (hx : 3 < x)
    (hRcont : ContinuousOn R (Ioi 0)) (hqcont : Continuous q)
    (hR : ∀ s, 3 < s → HasDerivAt R (-(2 * R s + b * R (s - 1)) / s) s)
    (hq : ∀ s, 0 < s → HasDerivAt (fun u => u * q u) (2 * q s + b * q (s + 1)) s) :
    section10SignedPairing b R q y = section10SignedPairing b R q x := by
  let Rc := clampAboveTwo R
  have hRccont : Continuous Rc := clampAboveTwo_continuous hRcont
  have hRc : ∀ s, 3 < s →
      HasDerivAt Rc (-(2 * Rc s + b * Rc (s - 1)) / s) s := by
    intro s hs
    have hs2 : 2 < s := by linarith
    have hsm2 : 2 < s - 1 := by linarith
    have hev : Rc =ᶠ[𝓝 s] R := by
      filter_upwards [eventually_gt_nhds hs2] with z hz
      simp [Rc, clampAboveTwo, max_eq_left hz.le]
    have hd := (hR s hs).congr_of_eventuallyEq hev
    apply hd.congr_deriv
    simp [Rc, clampAboveTwo, max_eq_left hs2.le, max_eq_left hsm2.le]
  have hc := section10SignedPairing_eq_of_dde hxy (by norm_num : (1 : ℝ) ≤ 3) hx
    hRccont hqcont hRc hq
  rw [pairing_clampAboveTwo (R := R) (q := q) (b := b) (s := y) (hx.trans_le hxy),
      pairing_clampAboveTwo (R := R) (q := q) (b := b) (s := x) hx] at hc
  exact hc
theorem section13Qhat_pairing_tendsto_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (section10SignedPairing 1 (section13Qhat H) section13AdjointPlus)
      atTop (𝓝 0) := by
  rcases section13Qhat_exponential_decay hH with ⟨C, hC, hdec⟩
  rcases section13AdjointPlus_eventual_bounds with ⟨hq, hqwin⟩
  exact section10SignedPairing_tendsto_zero_of_exp_bound (by norm_num) hC
    (by norm_num : (0 : ℝ) ≤ 4) hdec hq hqwin
theorem section13Phat_pairing_tendsto_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Tendsto (section10SignedPairing (-1) (section13Phat H) section13AdjointMinus)
      atTop (𝓝 0) := by
  rcases section13Phat_exponential_decay hH with ⟨C, hC, hdec⟩
  rcases section13AdjointMinus_eventual_bounds with ⟨hq, hqwin⟩
  exact section10SignedPairing_tendsto_zero_of_exp_bound (by norm_num) hC
    (by norm_num : (0 : ℝ) ≤ 1) hdec hq hqwin
theorem section13Qhat_pairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    section10SignedPairing 1 (section13Qhat H) section13AdjointPlus s = 0 := by
  let F := section10SignedPairing 1 (section13Qhat H) section13AdjointPlus
  have hzero : Tendsto F atTop (𝓝 0) := section13Qhat_pairing_tendsto_zero hH
  have hev : F =ᶠ[atTop] fun _ => F s := by
    filter_upwards [eventually_ge_atTop s] with y hy
    exact section10SignedPairing_eq_of_dde_on_section13_range hy hs
      (section13Qhat_continuousOn hH.toSection13HatContract)
      ((continuous_id.pow 2).sub (continuous_const.mul continuous_id) |>.add continuous_const)
      (fun u hu => (section13Qhat_dde hH.toSection13HatContract hu).congr_deriv (by ring))
      (fun u hu => (section13AdjointPlus_dde u).congr_deriv (by ring))
  have hconst : Tendsto F atTop (𝓝 (F s)) := tendsto_const_nhds.congr' hev.symm
  exact (tendsto_nhds_unique hzero hconst).symm
theorem section13Phat_pairing_zero
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    section10SignedPairing (-1) (section13Phat H) section13AdjointMinus s = 0 := by
  let F := section10SignedPairing (-1) (section13Phat H) section13AdjointMinus
  have hzero : Tendsto F atTop (𝓝 0) := section13Phat_pairing_tendsto_zero hH
  have hPcont : ContinuousOn (section13Phat H) (Ioi 0) :=
    (hH.continuous .plus).sub (hH.continuous .minus)
  have hqcont : Continuous section13AdjointMinus := continuous_const
  have hev : F =ᶠ[atTop] fun _ => F s := by
    filter_upwards [eventually_ge_atTop s] with y hy
    exact section10SignedPairing_eq_of_dde_on_section13_range hy hs hPcont hqcont
      (fun u hu => (section13Phat_dde hH.toSection13HatContract hu).congr_deriv (by ring))
      (fun u hu => (section13AdjointMinus_dde u).congr_deriv (by ring))
  have hconst : Tendsto F atTop (𝓝 (F s)) := tendsto_const_nhds.congr' hev.symm
  exact (tendsto_nhds_unique hzero hconst).symm
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def proposition131iiLowerProfile (C s : ℝ) : ℝ :=
  Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s)
def Proposition131iiUniformQuantitativeLower (H : Section13HatLayers) : Prop :=
  ∃ C M : ℝ, 0 ≤ C ∧ 3 ≤ M ∧
    ∀ (sign : ErrorSign) (s : ℝ), M ≤ s →
      proposition131iiLowerProfile C s ≤ H.T sign s
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators
open Finset
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiSourceL_mono
    {x y K : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    suzukiSourceL x K ≤ suzukiSourceL y K := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hlogxy : Real.log x ≤ Real.log y :=
    Real.strictMonoOn_log.monotoneOn hx0 hy0 hxy
  have hquotxy : Real.log x / Real.log 2 ≤ Real.log y / Real.log 2 := by
    exact div_le_div_of_nonneg_right hlogxy hlog2.le
  have hquotx : 0 < Real.log x / Real.log 2 :=
    div_pos (Real.log_pos hx) hlog2
  have hquoty : 0 < Real.log y / Real.log 2 := hquotx.trans_le hquotxy
  unfold suzukiSourceL
  gcongr
theorem suzukiSourceL_natCeil_rpow_le
    {D : ℕ} {s K : ℝ} (hD : 2 ≤ D) (hs : 2 ≤ s) :
    suzukiSourceL (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) K ≤
      suzukiSourceL (D : ℝ) K := by
  have hpow : (1 : ℝ) < (D : ℝ) ^ (1 / s) := by
    have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
    exact Real.one_lt_rpow hD1 (one_div_pos.mpr (by linarith))
  have hz1 : (1 : ℝ) < (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℕ) := by
    have hpow' : ((1 : ℕ) : ℝ) < (D : ℝ) ^ (1 / s) := by simpa using hpow
    exact_mod_cast ((Nat.lt_ceil).mpr hpow' : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊)
  apply suzukiSourceL_mono hz1
  exact_mod_cast claim145_natCeil_rpow_le hD hs
theorem claim14_5Scale_lower_of_proposition131ii
    (S : BoundingSieve) (H : Section13HatLayers)
    {N : ℕ} {D d Δ σ K C M s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hM : M ≤ s)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t) :
    claim14_5VProduct S D * (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) ≤
      claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hbase : 0 < 1 + s ^ d / Real.log D := by
    have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs.le _
    have : 0 ≤ s ^ d / Real.log D := div_nonneg hpow hlogD.le
    linarith
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p hpprime hpdiv).le
  have hfront : 0 ≤
      claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * σ)) := by
    positivity
  have htail : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hpowbase : 0 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.rpow_nonneg hbase.le _
  have hT := hprop (ErrorSign.ofDepth N) s hM
  unfold claim14_5Scale errorEnvelope
  norm_num [Section13HatLayers.kappaHat, Real.rpow_one]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hT (mul_nonneg hpowbase hs.le)) hfront)
    htail
theorem suzukiLemma14_3_le_claim145Scale_of_scalar_at
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ σ K C M C145 s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hσ : 0 < σ) (hs : 2 ≤ s) (hM : M ≤ s)
    (hKpos : 0 < K) (hC145 : 0 ≤ C145)
    (hprop : ∀ (sign : ErrorSign) (t : ℝ), M ≤ t →
      proposition131iiLowerProfile C t ≤ H.T sign t)
    (hsourceLarge : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2)
    (hscalar :
      Real.exp
          (suzukiSourceL (D : ℝ) K +
            (s - 2) *
              (1 + Real.log (suzukiSourceL (D : ℝ) K) - Real.log (s - 2))) ≤
        C145 *
          (claim14_5VProduct S (D : ℝ) *
            (Real.exp (Real.sqrt K) / (Real.log (D : ℝ) * σ)) *
            ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
              proposition131iiLowerProfile C s) *
            (Real.log (D : ℝ)) ^ (-Δ))) :
    suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ σ K s := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let LD : ℝ := suzukiSourceL (D : ℝ) K
  let Lz : ℝ := suzukiSourceL (z : ℝ) K
  have hD1 : 1 < D := by omega
  have hLzle : Lz ≤ LD := by
    simpa [z, Lz, LD] using
      suzukiSourceL_natCeil_rpow_le (D := D) (s := s) (K := K) hD hs
  have hLz0 : 0 < Lz := by
    have hz2 : 2 ≤ z := by
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast hD1)
          (one_div_pos.mpr (by linarith))
      have hz1nat : 1 < z := by
        dsimp [z]
        apply (Nat.lt_ceil).mpr
        simpa using hp
      omega
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogz : Real.log 2 ≤ Real.log (z : ℝ) := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (z : ℝ) by positivity) (by exact_mod_cast hz2)
    have hfirst : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
      apply Real.log_nonneg
      exact (le_div_iff₀ hlog2).2 (by simpa using hlogz)
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hKpos hlog2
      linarith
    dsimp [Lz, suzukiSourceL]
    linarith
  have hlargeZ : Real.exp 1 * Lz ≤ s - 2 :=
    (mul_le_mul_of_nonneg_left hLzle (Real.exp_pos 1).le).trans hsourceLarge
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := K)
    hlocal hD1 hs rfl
  have hlog := floorTail_le_claim145_logExponent hLz0 hlargeZ htail
  have hlogmono :
      Real.exp
          (Lz + (s - 2) * (1 + Real.log Lz - Real.log (s - 2))) ≤
        Real.exp
          (LD + (s - 2) * (1 + Real.log LD - Real.log (s - 2))) := by
    apply Real.exp_le_exp.mpr
    have hLD0 : 0 < LD := hLz0.trans_le hLzle
    have hlogs : Real.log Lz ≤ Real.log LD :=
      Real.strictMonoOn_log.monotoneOn hLz0 hLD0 hLzle
    have hsnonneg : 0 ≤ s - 2 := sub_nonneg.mpr hs
    nlinarith [mul_le_mul_of_nonneg_left hlogs hsnonneg]
  have hlower := claim14_5Scale_lower_of_proposition131ii
    S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ) (σ := σ)
      (K := K) (C := C) (M := M) (s := s)
      (by exact_mod_cast hD1) hσ (by linarith) hM hprop
  change suzukiActualT S N D z ≤ _
  exact hlog.trans (hlogmono.trans (hscalar.trans
    (mul_le_mul_of_nonneg_left hlower hC145)))
theorem claim14_5VProduct_lower_of_localProduct
    {S : BoundingSieve} {D K : ℝ} (hD : 2 ≤ D)
    (hlocal : HasDimensionOneLocalProductBound S K) :
    1 ≤ claim14_5VProduct S D *
      ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := by
  have hraw := hlocal 2 D (by norm_num) hD
  have hsets :
      S.prodPrimes.primeFactors.filter
          (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < D) =
        S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < D) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, _hp2, hpD⟩
      exact ⟨hp, hpD⟩
    · rintro ⟨hp, hpD⟩
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      exact ⟨hp, by exact_mod_cast hpprime.two_le, hpD⟩
  have hrewrite : suzukiLocalRatio S 2 D =
      (claim14_5VProduct S D)⁻¹ := by
    unfold suzukiLocalRatio claim14_5VProduct
    rw [hsets, Finset.prod_inv_distrib]
  have hraw' : (claim14_5VProduct S D)⁻¹ ≤
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) := by
    rw [← hrewrite]
    exact hlocal 2 D (by norm_num) hD
  have hVpos : 0 < claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_pos
    intro p hp
    have hpS : p ∈ S.prodPrimes.primeFactors := (Finset.mem_filter.mp hp).1
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpS
    have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hpS).2.1
    exact sub_pos.mpr (S.nu_lt_one_of_prime p hpprime hpdiv)
  have hmul := mul_le_mul_of_nonneg_left hraw' hVpos.le
  rw [mul_inv_cancel₀ (ne_of_gt hVpos)] at hmul
  simpa [mul_assoc] using hmul
end MathlibNt.SieveTheory
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1028
structure Proposition1020Xi (ξ : ℝ → ℝ) : Prop where
  continuous : Continuous ξ
  positive : ∀ s, 1 < s → 0 < ξ s
  equation : ∀ s, 1 < s → Real.exp (ξ s) - 1 = s * ξ s
  differentiableAt : ∀ s, 1 < s → DifferentiableAt ℝ ξ s
  etaSlopeLower : ∀ s, 1 < s → (1 / 2 : ℝ) < s - (s - 1) / ξ s
theorem Proposition1020Xi.hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    HasDerivAt ξ (1 / (s - (s - 1) / ξ s)) s := by
  have hpos : 0 < ξ s := hξ.positive s hs
  have hne : ξ s ≠ 0 := ne_of_gt hpos
  have hqpos : 0 < s - (s - 1) / ξ s :=
    lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs)
  have hqne : s - (s - 1) / ξ s ≠ 0 := ne_of_gt hqpos
  have hd : HasDerivAt ξ (deriv ξ s) s := (hξ.differentiableAt s hs).hasDerivAt
  have heq :
      (fun u : ℝ => Real.exp (ξ u) - 1) =ᶠ[𝓝 s]
        (fun u : ℝ => u * ξ u) := by
    filter_upwards [Ioi_mem_nhds hs] with u hu
    exact hξ.equation u hu
  have hleft : HasDerivAt (fun u : ℝ => Real.exp (ξ u) - 1)
      (Real.exp (ξ s) * deriv ξ s) s :=
    hd.exp.sub_const 1
  have hright : HasDerivAt (fun u : ℝ => u * ξ u)
      (ξ s + s * deriv ξ s) s := by
    simpa only [Pi.mul_def, id_eq, one_mul] using
      (hasDerivAt_id s).mul hd
  have hderivEq : Real.exp (ξ s) * deriv ξ s = ξ s + s * deriv ξ s := by
    exact hleft.unique (hright.congr_of_eventuallyEq heq)
  have hsourceEq := hξ.equation s hs
  have hexp : Real.exp (ξ s) = s * ξ s + 1 := by linarith
  have hmul : (deriv ξ s) * (s * ξ s - (s - 1)) = ξ s := by
    rw [hexp] at hderivEq
    linear_combination hderivEq
  have hdenEq : s * ξ s - (s - 1) = ξ s * (s - (s - 1) / ξ s) := by
    field_simp [hne]
  have hdenNe : s * ξ s - (s - 1) ≠ 0 := by
    rw [hdenEq]
    exact mul_ne_zero hne hqne
  have hdform : deriv ξ s = ξ s / (s * ξ s - (s - 1)) := by
    apply (eq_div_iff hdenNe).2
    simpa only [mul_comm] using hmul
  apply hd.congr_deriv
  rw [hdform]
  field_simp [hne, hqne, hdenNe]
theorem Proposition1020Xi.deriv_pos
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {s : ℝ} (hs : 1 < s) :
    0 < deriv ξ s := by
  rw [(hξ.hasDerivAt hs).deriv]
  exact one_div_pos.mpr
    (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) (hξ.etaSlopeLower s hs))
theorem proposition1020_secant_nonneg
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {t s : ℝ}
    (ht : 2 ≤ t) (hts : t ≤ s) :
    0 ≤ ξ s - ξ t := by
  rcases hts.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hcderiv⟩ := exists_hasDerivAt_eq_slope
      ξ (deriv ξ) hlt hξ.continuous.continuousOn
      (fun u hu => (hξ.differentiableAt u (by linarith [hu.1, ht])).hasDerivAt)
    have hcPos : 0 < deriv ξ c := hξ.deriv_pos (by linarith [hc.1, ht])
    rw [hcderiv] at hcPos
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hcPos).le
noncomputable def xiPhase (ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..s, ξ t
theorem xiPhase_hasDerivAt
    {ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) (s : ℝ) :
    HasDerivAt (xiPhase ξ) (ξ s) s := by
  exact (hξ.continuous.integral_hasStrictDerivAt 1 s).hasDerivAt
noncomputable def logEnvelopeMinus
    (R ξ : ℝ → ℝ) (c : ℝ) (s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s - c * s
theorem lemma1028_logEnvelopeMinus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopeMinus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s - c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s :=
    by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := hlog.add hphase |>.sub hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s - c =
        -R (s - 1) / (s * R s) + ξ s - c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  exact hsum.congr_deriv hcoeff
end Section10Lemma1028
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10CanonicalXi
noncomputable def eta (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, Real.exp (t * x)
lemma eta_eq_div {x : ℝ} (hx : x ≠ 0) : eta x = (Real.exp x - 1) / x := by
  rw [eta]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => Real.exp (u * x) / x) (Real.exp (t * x)) t := by
    intro t _
    have h := ((hasDerivAt_id t).mul_const x).exp.div_const x
    have h' : HasDerivAt (fun u : ℝ => Real.exp (u * x) / x)
        (Real.exp (t * x) * x / x) t := by
      simpa only [id_eq, one_mul] using h
    apply h'.congr_deriv
    field_simp [hx]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).intervalIntegrable 0 1)]
  norm_num only [one_mul, zero_mul, Real.exp_zero]
  field_simp [hx]
@[simp]
lemma eta_zero : eta 0 = 1 := by
  simp [eta, intervalIntegral.integral_const]
lemma eta_continuous : Continuous eta := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [continuousAt_iff_punctured_nhds, eta_zero]
    have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
    have ht : Tendsto eta (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      apply tendsto_congr' _ |>.mpr
        (show Tendsto (fun y : ℝ => y⁻¹ * (Real.exp y - 1)) (𝓝[≠] 0) (𝓝 1) by
          simpa only [zero_add, Real.exp_zero, inv_smul_eq_iff₀, smul_eq_mul] using h)
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [eta_eq_div hy]
      simp only [div_eq_mul_inv, mul_comm]
    exact ht
  · have hevent : eta =ᶠ[𝓝 x] (fun y : ℝ => (Real.exp y - 1) / y) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      exact eta_eq_div hy
    exact ((Real.continuous_exp.sub continuous_const).continuousAt.div continuousAt_id hx).congr_of_eventuallyEq
      hevent
lemma eta_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt eta (eta x - (eta x - 1) / x) x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hevent : eta =ᶠ[𝓝 x] (fun y : ℝ => (Real.exp y - 1) / y) := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    exact eta_eq_div hy
  have hd := (Real.hasDerivAt_exp x).sub_const 1 |>.div (hasDerivAt_id x) hx0
  apply (hd.congr_of_eventuallyEq hevent).congr_deriv
  rw [eta_eq_div hx0]
  simp only [id_eq]
  field_simp [hx0]
  ring
lemma eta_slope_gt_half {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < eta x - (eta x - 1) / x := by
  have hx0 : x ≠ 0 := ne_of_gt hx
  let F : ℝ → ℝ := fun t => Real.exp (t * x) * (t * x - 1) / x ^ 2
  have hF : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (t * Real.exp (t * x)) t := by
    intro t _
    dsimp [F]
    have h := ((((hasDerivAt_id t).mul_const x).exp.mul
      (((hasDerivAt_id t).mul_const x).sub_const 1)).div_const (x ^ 2))
    have h' : HasDerivAt F
        ((Real.exp (t * x) * x * (t * x - 1) + Real.exp (t * x) * x) / x ^ 2) t := by
      simpa only [F, Pi.mul_apply, id_eq, one_mul] using h
    apply h'.congr_deriv
    field_simp [hx0]
    ring
  have hint : (∫ t in (0 : ℝ)..1, t * Real.exp (t * x)) =
      eta x - (eta x - 1) / x := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1)]
    rw [eta_eq_div hx0]
    dsimp [F]
    norm_num only [one_mul, zero_mul, Real.exp_zero]
    field_simp [hx0]
    ring
  rw [← hint]
  have hpos : 0 < ∫ t in (0 : ℝ)..1, t * (Real.exp (t * x) - 1) := by
    apply intervalIntegral.integral_pos (by norm_num)
    · fun_prop
    · intro t ht
      exact mul_nonneg ht.1.le
        (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg ht.1.le hx.le)))
    · refine ⟨1, by simp, ?_⟩
      simpa using Real.one_lt_exp_iff.mpr hx
  have hid : (∫ t in (0 : ℝ)..1, t) = (1 / 2 : ℝ) := by
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => t * t / 2) (f' := fun t : ℝ => t)
      (fun t _ => by
        have h := ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2
        simpa [Pi.mul_apply] using h)
      (continuous_id.intervalIntegrable 0 1)
    norm_num at hi ⊢
    try exact hi
  rw [← hid]
  have hdecomp : (∫ t in (0 : ℝ)..1, t * Real.exp (t * x)) -
      (∫ t in (0 : ℝ)..1, t) =
      ∫ t in (0 : ℝ)..1, t * (Real.exp (t * x) - 1) := by
    have hi := intervalIntegral.integral_sub
      (f := fun t : ℝ => t * Real.exp (t * x)) (g := fun t : ℝ => t)
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_id.mul continuous_const))).intervalIntegrable (μ := volume) 0 1)
      (continuous_id.intervalIntegrable (μ := volume) 0 1)
    rw [← hi]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  linarith
lemma eta_strictMonoOn : StrictMonoOn eta (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) eta_continuous.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(eta_hasDerivAt hx).deriv]
  linarith [eta_slope_gt_half hx]
lemma eta_tendsto_atTop : Tendsto eta atTop atTop := by
  have hquot := Real.tendsto_exp_div_pow_atTop 1
  have hbase : Tendsto (fun x : ℝ => Real.exp x / x ^ 1 - 1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) hquot)
  apply tendsto_atTop_mono' atTop ?_ hbase
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  rw [eta_eq_div hx0]
  have hxinv : 1 / x ≤ 1 := by
    rw [div_le_one (by linarith : 0 < x)]
    exact hx
  simp only [pow_one]
  calc
    Real.exp x / x - 1 ≤ Real.exp x / x - 1 / x := sub_le_sub_left hxinv _
    _ = (Real.exp x - 1) / x := by ring
lemma eta_image_Ici : eta '' Ici (0 : ℝ) = Ici 1 := by
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    simpa using eta_strictMonoOn.monotoneOn (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  · intro y hy
    obtain ⟨b, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ y ≤ eta b := by
      have he := (tendsto_atTop.1 eta_tendsto_atTop y).and (eventually_ge_atTop (0 : ℝ))
      rcases he.exists with ⟨b, hby, hb0⟩
      exact ⟨b, hb0, hby⟩
    rcases hb with ⟨hb0, hby⟩
    have hy' : y ∈ Icc (eta 0) (eta b) := by simpa using ⟨hy, hby⟩
    rcases intermediate_value_Icc hb0 eta_continuous.continuousOn hy' with ⟨x, hx, hxy⟩
    exact ⟨x, hx.1, hxy⟩
noncomputable def etaOrderIso : (Ici (0 : ℝ)) ≃o (Ici (1 : ℝ)) :=
  (eta_strictMonoOn.orderIso eta (Ici 0)).trans
    (OrderIso.setCongr (eta '' Ici (0 : ℝ)) (Ici 1) eta_image_Ici)
noncomputable def xi (s : ℝ) : ℝ :=
  ((etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩ : Ici (0 : ℝ)) : ℝ)
lemma xi_continuous : Continuous xi := by
  exact continuous_subtype_val.comp
    (etaOrderIso.symm.continuous.comp
      ((continuous_id.max continuous_const).subtype_mk _))
lemma eta_xi (s : ℝ) : eta (xi s) = max s 1 := by
  change (etaOrderIso (etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩) : ℝ) = _
  rw [etaOrderIso.apply_symm_apply]
lemma xi_pos {s : ℝ} (hs : 1 < s) : 0 < xi s := by
  have hmono := eta_strictMonoOn
  have hxi0 : 0 ≤ xi s := (etaOrderIso.symm ⟨max s 1, le_max_right s 1⟩).property
  refine lt_of_le_of_ne hxi0 ?_
  intro hzero
  have hxiz : xi s = 0 := hzero.symm
  have : eta (xi s) = 1 := by rw [hxiz, eta_zero]
  rw [eta_xi, max_eq_left hs.le] at this
  linarith
lemma xi_equation {s : ℝ} (hs : 1 < s) :
    Real.exp (xi s) - 1 = s * xi s := by
  have hxp := xi_pos hs
  have h := eta_xi s
  rw [max_eq_left hs.le, eta_eq_div (ne_of_gt hxp)] at h
  field_simp [ne_of_gt hxp] at h
  linarith
lemma xi_differentiableAt {s : ℝ} (hs : 1 < s) : DifferentiableAt ℝ xi s := by
  have hxp := xi_pos hs
  have hd := eta_hasDerivAt hxp
  apply (hd.of_local_left_inverse xi_continuous.continuousAt ?_ ?_).differentiableAt
  · linarith [eta_slope_gt_half hxp]
  · filter_upwards [Ioi_mem_nhds hs] with y hy
    rw [eta_xi, max_eq_left hy.le]
lemma xi_etaSlopeLower {s : ℝ} (hs : 1 < s) :
    (1 / 2 : ℝ) < s - (s - 1) / xi s := by
  have hxp := xi_pos hs
  have heta : eta (xi s) = s := by rw [eta_xi, max_eq_left hs.le]
  have h := eta_slope_gt_half hxp
  rw [heta] at h
  exact h
theorem canonicalXi_proposition1020 : Section10Lemma1028.Proposition1020Xi xi where
  continuous := xi_continuous
  positive := fun s hs => @xi_pos s hs
  equation := fun s hs => @xi_equation s hs
  differentiableAt := fun s hs => @xi_differentiableAt s hs
  etaSlopeLower := fun s hs => @xi_etaSlopeLower s hs
end Section10CanonicalXi
end
section
open Set Filter Topology
namespace Section10CanonicalXi
noncomputable def xiSlope (s : ℝ) : ℝ :=
  s - (s - 1) / xi s
lemma xi_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt xi (xiSlope s)⁻¹ s := by
  have hxp := xi_pos hs
  have hd := eta_hasDerivAt hxp
  have hi := hd.of_local_left_inverse xi_continuous.continuousAt
    (by linarith [eta_slope_gt_half hxp]) (by
      filter_upwards [Ioi_mem_nhds hs] with y hy
      rw [eta_xi, max_eq_left hy.le])
  apply hi.congr_deriv
  change (eta (xi s) - (eta (xi s) - 1) / xi s)⁻¹ =
    (xiSlope s)⁻¹
  rw [eta_xi, max_eq_left hs.le]
  rfl
lemma xi_deriv {s : ℝ} (hs : 1 < s) :
    deriv xi s = (xiSlope s)⁻¹ :=
  (xi_hasDerivAt hs).deriv
lemma xiSlope_pos {s : ℝ} (hs : 1 < s) : 0 < xiSlope s := by
  dsimp only [xiSlope]
  linarith [xi_etaSlopeLower hs]
lemma xi_gt_one {s : ℝ} (hs : Real.exp 1 ≤ s) : 1 < xi s := by
  have hs1 : 1 < s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hx0 : 0 ≤ xi s := (xi_pos hs1).le
  by_contra h
  have hx1 : xi s ≤ 1 := le_of_not_gt h
  have heta_le := eta_strictMonoOn.monotoneOn hx0 (by norm_num : (0 : ℝ) ≤ 1) hx1
  have heta_s : eta (xi s) = s := by rw [eta_xi, max_eq_left hs1.le]
  have heta_one : eta 1 = Real.exp 1 - 1 := by
    rw [eta_eq_div (by norm_num : (1 : ℝ) ≠ 0)]
    ring
  rw [heta_s, heta_one] at heta_le
  linarith
lemma log_lt_xi {s : ℝ} (hs : Real.exp 1 ≤ s) : Real.log s < xi s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 1) hs
  have hs1 : 1 < s := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hx1 := xi_gt_one hs
  have heq := xi_equation hs1
  have hexp : s < Real.exp (xi s) := by nlinarith
  exact Real.exp_lt_exp.mp (by simpa only [Real.exp_log hspos] using hexp)
lemma two_lt_xi {s : ℝ} (hs : Real.exp 2 ≤ s) : 2 < xi s := by
  have he21 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  exact lt_of_le_of_lt (two_le_log hs) (log_lt_xi (he21.trans hs))
lemma xiSlope_eq {s : ℝ} (hs : 1 < s) :
    xiSlope s = (s * (xi s - 1) + 1) / xi s := by
  have hx0 : xi s ≠ 0 := ne_of_gt (xi_pos hs)
  dsimp only [xiSlope]
  field_simp [hx0]
  ring
lemma xi_deriv_sub_reciprocal_eq {s : ℝ} (hs : 1 < s) :
    deriv xi s - 1 / s =
      (s - 1) / (s * (s * (xi s - 1) + 1)) := by
  have hs0 : s ≠ 0 := by linarith
  have hx0 : xi s ≠ 0 := ne_of_gt (xi_pos hs)
  have hB : s * (xi s - 1) + 1 ≠ 0 := by
    intro h
    have := xiSlope_pos hs
    rw [xiSlope_eq hs, h] at this
    simp at this
  rw [xi_deriv hs, xiSlope_eq hs]
  field_simp [hs0, hx0, hB]
  ring
lemma xiSlope_ge_half {s : ℝ} (hs : Real.exp 2 ≤ s) : s / 2 ≤ xiSlope s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := h2Sieve_one_lt_of_exp_two_le hs
  have hx2 : 2 < xi s := two_lt_xi hs
  rw [xiSlope_eq hs1]
  apply (le_div_iff₀ (by linarith : 0 < xi s)).2
  nlinarith
lemma xi_deriv_le_two_div {s : ℝ} (hs : Real.exp 2 ≤ s) :
    deriv xi s ≤ 2 / s := by
  have hspos : 0 < s := lt_of_lt_of_le (Real.exp_pos 2) hs
  have hs1 : 1 < s := h2Sieve_one_lt_of_exp_two_le hs
  rw [xi_deriv hs1]
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (xiSlope_pos hs1) hspos).2
  nlinarith [xiSlope_ge_half hs]
end Section10CanonicalXi
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10CanonicalXi
private noncomputable def phaseThreshold : ℝ := Real.exp 2
private noncomputable def phaseLogConstant : ℝ := xi phaseThreshold + 3
private noncomputable def phaseConstant : ℝ :=
  xi phaseThreshold + Real.log phaseLogConstant
lemma xi_monotone : Monotone xi := by
  intro a b hab
  change ((etaOrderIso.symm ⟨max a 1, le_max_right a 1⟩ : Ici (0 : ℝ)) : ℝ) ≤
    ((etaOrderIso.symm ⟨max b 1, le_max_right b 1⟩ : Ici (0 : ℝ)) : ℝ)
  exact etaOrderIso.symm.monotone (max_le_max hab le_rfl)
lemma xi_sub_two_log_antitone :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici phaseThreshold) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici phaseThreshold)
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs))).const_mul 2 |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := lt_trans (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs
    exact ((xi_hasDerivAt (lt_trans (by
      dsimp [phaseThreshold]
      exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).differentiableAt.sub
        ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : phaseThreshold ≤ s := hs.le
    have hspos : 0 < s := lt_of_lt_of_le (by
      dsimp [phaseThreshold]
      exact Real.exp_pos 2) hs'
    have hs0 : s ≠ 0 := ne_of_gt hspos
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      have hd := ((xi_hasDerivAt (lt_trans (by
        dsimp [phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)).sub
          ((Real.hasDerivAt_log hs0).const_mul 2)).deriv
      have hfun : (xi - fun u : ℝ => 2 * Real.log u) =
          (fun u : ℝ => xi u - 2 * Real.log u) := by
        funext u
        rfl
      have hd' : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
          (xiSlope s)⁻¹ - 2 * s⁻¹ := by
        rw [← hfun]
        exact hd
      rw [hd', ← xi_deriv (lt_trans (by
        dsimp [phaseThreshold]
        exact Real.one_lt_exp_iff.mpr (by norm_num)) hs)]
      field_simp [hs0]
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')
lemma xi_le_two_log_add {s : ℝ} (hs : phaseThreshold ≤ s) :
    xi s ≤ xi phaseThreshold + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone (show phaseThreshold ∈ Ici phaseThreshold by simp)
    (show s ∈ Ici phaseThreshold from hs) hs
  have hlogA : Real.log phaseThreshold = 2 := by
    dsimp [phaseThreshold]
    rw [Real.log_exp]
  simp only at h
  rw [hlogA] at h
  linarith
lemma phaseLogConstant_gt_one : 1 < phaseLogConstant := by
  have hA1 : 1 < phaseThreshold := by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)
  have hx : 0 < xi phaseThreshold := xi_pos hA1
  dsimp [phaseLogConstant]
  linarith
lemma xi_le_coarse_phase {s : ℝ} (hs : phaseThreshold ≤ s) :
    xi s ≤ Real.log s + Real.log (Real.log (3 * s)) +
      Real.log phaseLogConstant := by
  have hspos : 0 < s := lt_of_lt_of_le (by
    dsimp [phaseThreshold]
    exact Real.exp_pos 2) hs
  have hs1 : 1 < s := lt_of_lt_of_le (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num)) hs
  have hlogs : 2 ≤ Real.log s := by
    rw [← Real.exp_log hspos] at hs
    dsimp [phaseThreshold] at hs
    exact Real.exp_le_exp.mp hs
  have h3spos : 0 < 3 * s := mul_pos (by norm_num) hspos
  have hlogmono : Real.log s ≤ Real.log (3 * s) :=
    Real.strictMonoOn_log.monotoneOn hspos h3spos (by nlinarith)
  have hlog3s : 1 < Real.log (3 * s) := lt_of_lt_of_le (by norm_num) hlogs |>.trans_le hlogmono
  have hxA0 : 0 ≤ xi phaseThreshold := (xi_pos (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hinv : 1 / s ≤ 1 := (div_le_one hspos).2 (by linarith)
  have hxi := xi_le_two_log_add hs
  have hprod : xi phaseThreshold + 2 * Real.log s + 1 ≤
      phaseLogConstant * Real.log (3 * s) := by
    dsimp [phaseLogConstant]
    nlinarith [mul_nonneg hxA0 (sub_nonneg.mpr hlog3s.le)]
  have harg : xi s + 1 / s ≤ phaseLogConstant * Real.log (3 * s) := by
    linarith
  have hargpos : 0 < xi s + 1 / s := add_pos (xi_pos hs1) (by positivity)
  have hLpos : 0 < phaseLogConstant := lt_trans (by norm_num) phaseLogConstant_gt_one
  have hlogpos : 0 < Real.log (3 * s) := lt_trans (by norm_num) hlog3s
  have hlogarg : Real.log (xi s + 1 / s) ≤
      Real.log (phaseLogConstant * Real.log (3 * s)) :=
    Real.strictMonoOn_log.monotoneOn hargpos (mul_pos hLpos hlogpos) harg
  have heq : Real.exp (xi s) = s * (xi s + 1 / s) := by
    calc
      Real.exp (xi s) = s * xi s + 1 := by linarith [xi_equation hs1]
      _ = s * (xi s + 1 / s) := by field_simp [ne_of_gt hspos]
  have hlogeq := congrArg Real.log heq
  rw [Real.log_exp, Real.log_mul (ne_of_gt hspos) (ne_of_gt hargpos)] at hlogeq
  rw [Real.log_mul (ne_of_gt hLpos) (ne_of_gt hlogpos)] at hlogarg
  linarith
lemma coarse_phase_uniform_on_Icc {s t : ℝ} (hs : phaseThreshold ≤ s)
    (ht : t ∈ Icc 1 s) :
    xi t ≤ Real.log s + Real.log (Real.log (3 * s)) + phaseConstant := by
  have hxA0 : 0 ≤ xi phaseThreshold := (xi_pos (by
    dsimp [phaseThreshold]
    exact Real.one_lt_exp_iff.mpr (by norm_num))).le
  have hbound := (xi_monotone ht.2).trans (xi_le_coarse_phase hs)
  dsimp [phaseConstant]
  linarith
end Section10CanonicalXi
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
open Section10CanonicalXi
noncomputable def lowerPhase (b c s : ℝ) : ℝ :=
  (∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1)
lemma lowerPhase_continuousOn {s₀ b c : ℝ} (hs₀ : 0 ≤ s₀) :
    ContinuousOn (lowerPhase b c) (Ici s₀) := by
  have hxi : Continuous (fun t : ℝ => xi (t / b)) :=
    xi_continuous.comp (continuous_id.div_const b)
  have hprimitive : Continuous (fun s : ℝ => ∫ t in b..s, xi (t / b)) :=
    intervalIntegral.continuous_primitive
      (fun a d => hxi.intervalIntegrable a d) b
  have harg : Continuous (fun s : ℝ => s + Real.exp 1) :=
    continuous_id.add continuous_const
  intro s hs
  have hne : s + Real.exp 1 ≠ 0 := by
    have : 0 < s + Real.exp 1 := add_pos_of_nonneg_of_pos (hs₀.trans hs) (Real.exp_pos 1)
    exact ne_of_gt this
  exact hprimitive.continuousAt.add
    ((harg.continuousAt.log hne).const_mul c) |>.continuousWithinAt
noncomputable def lowerWeighted (f : ℝ → ℝ) (b c s : ℝ) : ℝ :=
  f s * Real.exp (lowerPhase b c s)
lemma lowerWeighted_continuousOn {f : ℝ → ℝ} {s₀ b c : ℝ}
    (hs₀ : 0 ≤ s₀) (hf : ContinuousOn f (Ici s₀)) :
    ContinuousOn (lowerWeighted f b c) (Ici s₀) := by
  exact hf.mul ((Real.continuous_exp.comp_continuousOn
    (lowerPhase_continuousOn hs₀)))
end Section10Lemma1022
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
open Section10CanonicalXi
noncomputable def lowerKernel (b E c s : ℝ) : ℝ :=
  b / (s + E) *
    ∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)
def CanonicalKernelGrowth (b E : ℝ) : Prop :=
  ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
    0 < s + E ∧ 1 < lowerKernel b E c s
lemma lowerPhase_increment_ge {c s t : ℝ}
    (hc : 0 ≤ c) (hs : Real.exp 1 + 2 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t) ≤
      lowerPhase 1 c s - lowerPhase 1 c t := by
  have htpos : 0 < t + Real.exp 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith [ht.1]
  have hlog := log_sub_log_ge_endpoint_slope htpos ht.2
  have hxiInt_t : IntervalIntegrable xi volume 1 t :=
    xi_continuous.intervalIntegrable 1 t
  have hxiInt_ts : IntervalIntegrable xi volume t s :=
    xi_continuous.intervalIntegrable t s
  have hadd := intervalIntegral.integral_add_adjacent_intervals hxiInt_t hxiInt_ts
  have hsplit :
      (∫ u in (1 : ℝ)..s, xi u) - (∫ u in (1 : ℝ)..t, xi u) =
        ∫ u in t..s, xi u := by linarith
  have hconstInt : IntervalIntegrable (fun _ : ℝ => xi (s - 1)) volume t s :=
    continuous_const.intervalIntegrable t s
  have hmono : (s - t) * xi (s - 1) ≤ ∫ u in t..s, xi u := by
    have hi := intervalIntegral.integral_mono_on ht.2 hconstInt hxiInt_ts (by
      intro u hu
      exact xi_monotone (le_trans ht.1 hu.1))
    simpa [intervalIntegral.integral_const, mul_comm] using hi
  simp only [lowerPhase, div_one]
  have hclog := mul_le_mul_of_nonneg_left hlog hc
  calc
    xi (s - 1) * (s - t) + c / (s + Real.exp 1) * (s - t)
        ≤ (∫ u in t..s, xi u) +
            c * (Real.log (s + Real.exp 1) - Real.log (t + Real.exp 1)) := by
              have hcoeff : c / (s + Real.exp 1) * (s - t) =
                  c * ((s - t) / (s + Real.exp 1)) := by ring
              rw [hcoeff]
              exact add_le_add (by simpa [mul_comm] using hmono) hclog
    _ = (∫ u in (1 : ℝ)..s, xi u) + c * Real.log (s + Real.exp 1) -
          ((∫ u in (1 : ℝ)..t, xi u) + c * Real.log (t + Real.exp 1)) := by
            rw [← hsplit]
            ring
theorem canonicalKernelGrowth_one {E : ℝ} (hE : 1 ≤ E) :
    CanonicalKernelGrowth 1 E := by
  let c : ℝ := 4 * (E + 2)
  refine ⟨c, ?_, ?_⟩
  · dsimp [c]
    linarith
  filter_upwards [eventually_ge_atTop
      (max E (Real.exp 9 + Real.exp 1 + 2))] with s hs
  have hsE : E ≤ s := le_trans (le_max_left _ _) hs
  have hsbig : Real.exp 9 + Real.exp 1 + 2 ≤ s :=
    le_trans (le_max_right _ _) hs
  have hsbase : Real.exp 1 + 2 ≤ s := by
    have he9 : 0 < Real.exp 9 := Real.exp_pos 9
    linarith
  have hspos : 0 < s := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hdenE : 0 < s + E := by linarith
  have hdene : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
  have hcpos : 0 < c := by dsimp [c]; linarith
  let x : ℝ := xi (s - 1)
  let d : ℝ := c / (s + Real.exp 1)
  let A : ℝ := x + d
  have hsxm1 : Real.exp 9 ≤ s - 1 := by
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    linarith
  have hsxm1one : 1 < s - 1 := by
    have he9one : 1 < Real.exp 9 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith
  have hx9 : 9 < x := by
    dsimp [x]
    have hlog := log_lt_xi
      ((Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 9)).trans hsxm1)
    have hlog9 : 9 ≤ Real.log (s - 1) := by
      have hp : 0 < s - 1 := lt_of_lt_of_le (Real.exp_pos 9) hsxm1
      rw [← Real.exp_log hp] at hsxm1
      exact Real.exp_le_exp.mp hsxm1
    linarith
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hApos : 0 < A := by dsimp [A]; linarith
  have hratioLower : (1 / 2 : ℝ) ≤ (s - 1) / (s + Real.exp 1) := by
    apply (le_div_iff₀ hdene).2
    linarith [hsbase]
  have hdsm1 : 2 * (E + 2) ≤ d * (s - 1) := by
    calc
      2 * (E + 2) = c * (1 / 2) := by
        dsimp only [c]
        ring
      _ ≤ c * ((s - 1) / (s + Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hratioLower hcpos.le
      _ = d * (s - 1) := by
        dsimp only [d]
        simp only [div_eq_mul_inv]
        ac_rfl
  have hratioUpper : (s + E - 1) / (s + Real.exp 1) ≤ 2 := by
    apply (div_le_iff₀ hdene).2
    linarith [hsE, Real.exp_pos 1]
  have hdterm : d * (s + E - 1) ≤ 2 * c := by
    calc
      d * (s + E - 1) = c * ((s + E - 1) / (s + Real.exp 1)) := by
        dsimp only [d]
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ c * 2 := mul_le_mul_of_nonneg_left hratioUpper hcpos.le
      _ = 2 * c := mul_comm _ _
  let q : ℝ := d * (s - 1) - (E + 1)
  have hq : E + 3 ≤ q := by dsimp [q]; linarith
  have hqpos : 0 < q := by linarith
  have hxq : 9 * (E + 3) < x * q :=
    (mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ) ≤ 9)).trans_lt
      (mul_lt_mul_of_pos_right hx9 hqpos)
  have hmain : (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := by
    have hcmp : 2 * c ≤ 9 * (E + 3) := by
      dsimp only [c]
      linarith only [hE]
    have hgap : d * (s + E - 1) < x * q := (hdterm.trans hcmp).trans_lt hxq
    apply sub_pos.mp
    calc
      0 < x * q - d * (s + E - 1) := sub_pos.mpr hgap
      _ = (1 + d) * (1 + (s - 1) * x) - 1 - (s + E) * A := by
        dsimp only [A, q]
        ring
  have hxEq : Real.exp x - 1 = (s - 1) * x := by
    dsimp [x]
    exact xi_equation hsxm1one
  have hexpLower : (1 + d) * Real.exp x ≤ Real.exp A := by
    have h := Real.add_one_le_exp d
    have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos x).le
    rw [mul_comm (Real.exp x), ← Real.exp_add] at hm
    simpa [A, add_comm] using hm
  have hnumerator : (s + E) * A < Real.exp A - 1 := by
    calc
      (s + E) * A < (1 + d) * (1 + (s - 1) * x) - 1 := hmain
      _ = (1 + d) * Real.exp x - 1 := by rw [← hxEq]; ring
      _ ≤ Real.exp A - 1 := by linarith
  have hquotient : s + E < (Real.exp A - 1) / A :=
    (lt_div_iff₀ hApos).2 (by simpa [mul_comm] using hnumerator)
  have hphaseInt :
      (Real.exp A - 1) / A ≤
        ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) := by
    rw [← integral_exp_endpoint A s (ne_of_gt hApos)]
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable _ _
    · have hpcont : ContinuousOn (lowerPhase 1 c) (Icc (s - 1) s) :=
        (lowerPhase_continuousOn (show 0 ≤ s - 1 by linarith)).mono
          (by intro t ht; exact ht.1)
      have hpcontU : ContinuousOn (lowerPhase 1 c) (uIcc (s - 1) s) := by
        rwa [uIcc_of_le (sub_le_self s zero_le_one)]
      have hdiff : ContinuousOn
          (fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s) :=
        continuousOn_const.sub hpcontU
      have hccomp : ContinuousOn
          (fun u : ℝ => Real.exp (lowerPhase 1 c s - lowerPhase 1 c u))
          (uIcc (s - 1) s) := by
        change ContinuousOn
          (Real.exp ∘ fun u : ℝ => lowerPhase 1 c s - lowerPhase 1 c u)
          (uIcc (s - 1) s)
        exact Real.continuous_exp.comp_continuousOn hdiff
      exact hccomp.intervalIntegrable
    · intro t ht
      apply Real.exp_le_exp.mpr
      have hinc := lowerPhase_increment_ge hcpos.le hsbase ht
      simpa [A, x, d, add_mul] using hinc
  have hintgt : s + E <
      ∫ t in s - 1..s, Real.exp (lowerPhase 1 c s - lowerPhase 1 c t) :=
    lt_of_lt_of_le hquotient hphaseInt
  refine ⟨hdenE, ?_⟩
  rw [lowerKernel]
  norm_num only [one_div]
  simpa [div_eq_inv_mul] using (one_lt_div hdenE).2 hintgt
end Section10Lemma1022
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1022
open Section10CanonicalXi
lemma weighted_strict_growth
    {b E c s L : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (hden : 0 < s + E)
    (hs : 0 ≤ s - 1)
    (hfcont : ContinuousOn f (Icc (s - 1) s))
    (hlocal : (s + E) * f s ≥ b * ∫ t in s - 1..s, f t)
    (hkernel : 1 < lowerKernel b E c s)
    (hfloor : ∀ t ∈ Icc (s - 1) s, L ≤ lowerWeighted f b c t)
    (hL : 0 < L) :
    L < lowerWeighted f b c s := by
  have hphasecont : ContinuousOn (lowerPhase b c) (Icc (s - 1) s) :=
    (lowerPhase_continuousOn hs).mono (by intro t ht; exact ht.1)
  have hintegrableF : IntervalIntegrable f volume (s - 1) s :=
    by
      rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hfcont
      exact hfcont.intervalIntegrable
  have hminor : ∀ t ∈ Icc (s - 1) s,
      L * Real.exp (-lowerPhase b c t) ≤ f t := by
    intro t ht
    have hmul := mul_le_mul_of_nonneg_right (hfloor t ht)
      (Real.exp_pos (-lowerPhase b c t)).le
    simpa [lowerWeighted, mul_assoc, ← Real.exp_add] using hmul
  have hminorCont : ContinuousOn
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) (Icc (s - 1) s) :=
    (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn hphasecont.neg))
  have hminorIntegrable : IntervalIntegrable
      (fun t : ℝ => L * Real.exp (-lowerPhase b c t)) volume (s - 1) s := by
    rw [← uIcc_of_le (by linarith : s - 1 ≤ s)] at hminorCont
    exact hminorCont.intervalIntegrable
  have hminorInt := intervalIntegral.integral_mono_on (by linarith)
    hminorIntegrable hintegrableF hminor
  have hdiv : b * (∫ t in s - 1..s, f t) / (s + E) ≤ f s := by
    apply (div_le_iff₀ hden).2
    linarith
  have hweighted : lowerKernel b E c s * L ≤ lowerWeighted f b c s := by
    rw [lowerKernel, lowerWeighted]
    have hexpPos : 0 < Real.exp (lowerPhase b c s) := Real.exp_pos _
    have hfactor :
        (∫ t in s - 1..s, Real.exp (lowerPhase b c s - lowerPhase b c t)) =
          Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [← Real.exp_add]
      ring_nf
    rw [hfactor]
    calc
      (b / (s + E) *
          (Real.exp (lowerPhase b c s) *
            ∫ t in s - 1..s, Real.exp (-lowerPhase b c t))) * L
          = (b * (∫ t in s - 1..s,
              L * Real.exp (-lowerPhase b c t)) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                rw [intervalIntegral.integral_const_mul]
                ring
      _ ≤ (b * (∫ t in s - 1..s, f t) / (s + E)) *
              Real.exp (lowerPhase b c s) := by
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hminorInt hb.le)
                    hden.le) hexpPos.le
      _ ≤ f s * Real.exp (lowerPhase b c s) :=
        mul_le_mul_of_nonneg_right hdiv hexpPos.le
  nlinarith [mul_lt_mul_of_pos_right hkernel hL]
theorem lemma10_22_lower_barrier_eventually_of_kernel
    {b E s₀ : ℝ} {f : ℝ → ℝ}
    (hb : 0 < b) (_hE : 1 ≤ E)
    (hcanonical : CanonicalKernelGrowth b E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in b..s, xi (t / b)) -
        c * Real.log (s + Real.exp 1)) < f s := by
  rcases hcanonical with ⟨c, hc, hk⟩
  have hfuture : ∀ᶠ s in atTop,
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := hlocal.and hk
  rcases (eventually_atTop.1 hfuture) with ⟨S₁, hS₁⟩
  let S : ℝ := max S₁ (max (s₀ + 1) 1)
  have hSfuture : ∀ s, S ≤ s →
      (s + E) * f s ≥ b * ∫ t in s - 1..s, f t ∧
      (0 < s + E ∧ 1 < lowerKernel b E c s) := by
    intro s hs
    exact hS₁ s (le_trans (le_max_left _ _) hs)
  have hSbig : max (s₀ + 1) 1 ≤ S := le_max_right _ _
  have hSm1 : s₀ ≤ S - 1 := by
    linarith [le_trans (le_max_left (s₀ + 1) 1) hSbig]
  let g : ℝ → ℝ := lowerWeighted f b c
  have hgcont : ContinuousOn g (Ici (S - 1)) := by
    exact (lowerWeighted_continuousOn hs₀ hcont).mono
      (by intro t ht; exact hSm1.trans ht)
  obtain ⟨u, hu, humin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : S - 1 ≤ S))
    (hgcont.mono (by intro t ht; exact ht.1))
  let L : ℝ := g u
  have hLpos : 0 < L := by
    dsimp only [L, g, lowerWeighted]
    exact mul_pos (hpos u (hSm1.trans hu.1)) (Real.exp_pos _)
  have hinit : ∀ t ∈ Icc (S - 1) S, L ≤ g t := by
    intro t ht
    exact humin ht
  have hboost : ∀ s, S ≤ s →
      (∀ t ∈ Icc (s - 1) s, L ≤ g t) → L < g s := by
    intro s hs hfloor
    have hsdata := hSfuture s hs
    have hs₀' : s₀ ≤ s - 1 := by linarith
    have hsnonneg : 0 ≤ s - 1 := hs₀.trans hs₀'
    exact weighted_strict_growth hb hsdata.2.1 hsnonneg
      (hcont.mono (by intro t ht; exact hs₀'.trans ht.1)) hsdata.1 hsdata.2.2
      hfloor hLpos
  have htail : ∀ s, S ≤ s → L < g s :=
    least_downward_crossing hgcont hinit hboost
  let d : ℝ := max 0 (-Real.log L / Real.log (S + Real.exp 1))
  refine ⟨c + d, by dsimp [d]; linarith [le_max_left 0 (-Real.log L / Real.log (S + Real.exp 1))], ?_⟩
  filter_upwards [eventually_ge_atTop S] with s hs
  have hlogpos : 0 < Real.log (s + Real.exp 1) := Real.log_pos (by
    have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
  have hdnonneg : 0 ≤ d := le_max_left _ _
  have hbar := htail s hs
  dsimp only [g, lowerWeighted, lowerPhase] at hbar
  have hLlog : -d * Real.log (s + Real.exp 1) ≤ Real.log L := by
    have hSlog : 0 < Real.log (S + Real.exp 1) := Real.log_pos (by
      have : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
      linarith [le_trans (le_max_right (s₀ + 1) 1) hSbig])
    have hlogs : Real.log (S + Real.exp 1) ≤ Real.log (s + Real.exp 1) :=
      Real.strictMonoOn_log.monotoneOn
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < S + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by
          have hSone : 1 ≤ S := le_trans (le_max_right (s₀ + 1) 1) hSbig
          show 0 < s + Real.exp 1
          linarith [Real.exp_pos (1 : ℝ)])
        (by linarith)
    dsimp only [d]
    have hd : -Real.log L / Real.log (S + Real.exp 1) ≤ d := le_max_right _ _
    have hd' : -Real.log L ≤ d * Real.log (S + Real.exp 1) :=
      (div_le_iff₀ hSlog).mp hd
    have hmul := mul_le_mul_of_nonneg_left hlogs hdnonneg
    linarith
  have hrewrite :
      Real.exp (-(∫ t in b..s, xi (t / b)) - (c + d) * Real.log (s + Real.exp 1)) ≤
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) := by
    rw [← Real.exp_log hLpos]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have hfromWeighted :
      L * Real.exp (-(∫ t in b..s, xi (t / b)) - c * Real.log (s + Real.exp 1)) < f s := by
    have hepos := Real.exp_pos ((∫ t in b..s, xi (t / b)) + c * Real.log (s + Real.exp 1))
    have hmul :
        (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
          c * Real.log (s + Real.exp 1))) *
            Real.exp ((∫ t in b..s, xi (t / b)) +
              c * Real.log (s + Real.exp 1)) <
          f s * Real.exp ((∫ t in b..s, xi (t / b)) +
            c * Real.log (s + Real.exp 1)) := by
      have hcancel :
          (L * Real.exp (-(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1))) *
              Real.exp ((∫ t in b..s, xi (t / b)) +
                c * Real.log (s + Real.exp 1)) = L := by
        let phase : ℝ := (∫ t in b..s, xi (t / b)) +
          c * Real.log (s + Real.exp 1)
        have hneg : -(∫ t in b..s, xi (t / b)) -
            c * Real.log (s + Real.exp 1) = -phase := by
          dsimp [phase]
          ring
        rw [hneg]
        change (L * Real.exp (-phase)) * Real.exp phase = L
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [hcancel]
      exact hbar
    exact lt_of_mul_lt_mul_right hmul hepos.le
  exact lt_of_le_of_lt hrewrite hfromWeighted
theorem lemma10_22_lower_barrier_one
    {E s₀ : ℝ} {f : ℝ → ℝ}
    (hE : 1 ≤ E) (hs₀ : 0 ≤ s₀)
    (hcont : ContinuousOn f (Ici s₀))
    (hpos : ∀ s, s₀ ≤ s → 0 < f s)
    (hlocal : ∀ᶠ s in atTop,
      (s + E) * f s ≥ ∫ t in s - 1..s, f t) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ᶠ s in atTop,
      Real.exp (-(∫ t in (1 : ℝ)..s, xi t) -
        c * Real.log (s + Real.exp 1)) < f s := by
  simpa using lemma10_22_lower_barrier_eventually_of_kernel
    (b := (1 : ℝ)) (E := E) (s₀ := s₀) (f := f)
    (by norm_num) hE (canonicalKernelGrowth_one hE) hs₀ hcont hpos (by simpa using hlocal)
end Section10Lemma1022
end
section
open Set MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1017Comparison
noncomputable def adjointPlus (s : ℝ) : ℝ := s ^ 2 - 2 * s + 1 / 2
def adjointMinus (_s : ℝ) : ℝ := 1
theorem adjointPlus_pos {s : ℝ} (hs : 2 ≤ s) : 0 < adjointPlus s := by
  dsimp [adjointPlus]
  nlinarith [sq_nonneg (s - 1)]
structure SignedPQData (P Q : ℝ → ℝ) : Prop where
  continuousP : Continuous P
  continuousQ : Continuous Q
  positiveQ : ∀ s, 0 < s → 0 < Q s
  ddeP : ∀ s, 3 < s →
    HasDerivAt P (-(2 * P s - P (s - 1)) / s) s
  ddeQ : ∀ s, 3 < s →
    HasDerivAt Q (-(2 * Q s + Q (s - 1)) / s) s
  pairingP_zero : ∀ s, 3 ≤ s →
    s * adjointMinus s * P s +
      (∫ t in s - 1..s, adjointMinus (t + 1) * P t) = 0
  pairingQ_zero : ∀ s, 3 ≤ s →
    s * adjointPlus s * Q s -
      (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) = 0
theorem strict_adjoint_window
    {Q : ℝ → ℝ} (hQ : Continuous Q) (hQpos : ∀ t, 0 < t → 0 < Q t)
    {s : ℝ} (hs : 3 ≤ s) :
    adjointPlus s * (∫ t in s - 1..s, Q t) <
      ∫ t in s - 1..s, adjointPlus (t + 1) * Q t := by
  let g : ℝ → ℝ := fun t => (adjointPlus (t + 1) - adjointPlus s) * Q t
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    dsimp [g, adjointPlus]
    fun_prop
  have hnonneg : ∀ t ∈ Ioc (s - 1) s, 0 ≤ g t := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hdiff : 0 ≤ adjointPlus (t + 1) - adjointPlus s := by
      have h₁ : 0 ≤ t - (s - 1) := by linarith [ht.1]
      have h₂ : 0 ≤ t + (s - 1) := by linarith [ht.1]
      dsimp [adjointPlus]
      nlinarith [mul_nonneg h₁ h₂]
    exact mul_nonneg hdiff (hQpos t ht0).le
  have hc_mem : s - 1 / 2 ∈ Icc (s - 1) s := by constructor <;> linarith
  have hc_pos : 0 < g (s - 1 / 2) := by
    apply mul_pos
    · dsimp [adjointPlus]
      nlinarith
    · apply hQpos
      linarith
  have hgap : 0 < ∫ t in s - 1..s, g t :=
    intervalIntegral.integral_pos (by linarith) hcont hnonneg
      ⟨s - 1 / 2, hc_mem, hc_pos⟩
  have hQint : IntervalIntegrable Q volume (s - 1) s := hQ.intervalIntegrable _ _
  have hWint : IntervalIntegrable (fun t => adjointPlus (t + 1) * Q t)
      volume (s - 1) s := by
    apply Continuous.intervalIntegrable
    dsimp [adjointPlus]
    fun_prop
  have heq :
      (∫ t in s - 1..s, g t) =
        (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) -
          adjointPlus s * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub hWint (hQint.const_mul (adjointPlus s))]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [g]
    ring
  rw [heq] at hgap
  linarith
theorem claim10_18_one_step_strict
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ s : ℝ}
    (hρ : 0 < ρ) (hs : 3 ≤ s)
    (hwindow : ∀ t ∈ Icc (s - 1) s, |P t| ≤ ρ * Q t) :
    |P s| < ρ * Q s := by
  have hs0 : 0 < s := by linarith
  have hq : 0 < adjointPlus s := adjointPlus_pos (by linarith)
  have hQint : IntervalIntegrable Q volume (s - 1) s := h.continuousQ.intervalIntegrable _ _
  have hPint : IntervalIntegrable P volume (s - 1) s := h.continuousP.intervalIntegrable _ _
  have habsint : IntervalIntegrable (fun t => |P t|) volume (s - 1) s := hPint.norm
  have hrQint : IntervalIntegrable (fun t => ρ * Q t) volume (s - 1) s := hQint.const_mul ρ
  have hmono : (∫ t in s - 1..s, |P t|) ≤ ρ * (∫ t in s - 1..s, Q t) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) habsint hrQint hwindow
  have habs : |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| :=
    intervalIntegral.abs_integral_le_integral_abs (by linarith)
  have hQstrict := strict_adjoint_window h.continuousQ h.positiveQ hs
  have hQpair := h.pairingQ_zero s hs
  have hQwindow : (∫ t in s - 1..s, Q t) < s * Q s := by
    have hw : (∫ t in s - 1..s, adjointPlus (t + 1) * Q t) =
        s * adjointPlus s * Q s := by linarith
    rw [hw] at hQstrict
    nlinarith
  have hPpair := h.pairingP_zero s hs
  simp only [adjointMinus, one_mul, mul_one] at hPpair
  have hPeq : s * |P s| = |∫ t in s - 1..s, P t| := by
    have heq : s * P s = -(∫ t in s - 1..s, P t) := by linarith
    calc
      s * |P s| = |s * P s| := by rw [abs_mul, abs_of_pos hs0]
      _ = |∫ t in s - 1..s, P t| := by rw [heq, abs_neg]
  have hchain : s * |P s| < ρ * (s * Q s) := by
    rw [hPeq]
    calc
      |∫ t in s - 1..s, P t| ≤ ∫ t in s - 1..s, |P t| := habs
      _ ≤ ρ * (∫ t in s - 1..s, Q t) := hmono
      _ < ρ * (s * Q s) := mul_lt_mul_of_pos_left hQwindow hρ
  exact (mul_lt_mul_iff_right₀ hs0).mp (by simpa only [mul_left_comm ρ s] using hchain)
theorem compact_eta_and_one_step
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {a : ℝ} (ha : 4 ≤ a)
    (hpoint : ∀ t ∈ Icc (a - 1) a, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      (∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t) ∧
      |P a| < η * Q a := by
  obtain ⟨η₀, hη₀, hη₀1, hseed₀⟩ := compact_eta_extraction
    h.continuousP h.continuousQ (by linarith)
    (fun t ht => h.positiveQ t (by linarith [ht.1])) hpoint
  let η : ℝ := (η₀ + 1) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  have hη1 : η < 1 := by dsimp [η]; linarith
  have hseed : ∀ t ∈ Icc (a - 1) a, |P t| ≤ η * Q t := by
    intro t ht
    have hQt := h.positiveQ t (by linarith [ht.1])
    have hη₀η : η₀ ≤ η := by dsimp [η]; linarith
    exact (hseed₀ t ht).trans (mul_le_mul_of_nonneg_right hη₀η hQt.le)
  exact ⟨η, hη, hη1, hseed, claim10_18_one_step_strict h hη (by linarith) hseed⟩
end Section10Lemma1017Comparison
end
section
open Set MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1017Comparison
theorem propagate_one_unit
    {P Q : ℝ → ℝ} (h : SignedPQData P Q) {ρ a : ℝ}
    (hρ : 0 < ρ) (ha : 4 ≤ a)
    (hprev : ∀ t ∈ Icc (a - 1) a, |P t| ≤ ρ * Q t) :
    ∀ t ∈ Icc a (a + 1), |P t| ≤ ρ * Q t := by
  let F : ℝ → ℝ := fun t => |P t| - ρ * Q t
  have hFcont : Continuous F :=
    h.continuousP.abs.sub (continuous_const.mul h.continuousQ)
  have ha_strict : F a < 0 := by
    dsimp [F]
    have := claim10_18_one_step_strict h hρ (by linarith) hprev
    linarith
  intro x hx
  by_contra hfail
  have hFx : 0 < F x := by
    dsimp [F]
    push Not at hfail
    linarith
  let B : Set ℝ := Icc a x ∩ F ⁻¹' Ici 0
  have hBcompact : IsCompact B :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage hFcont)
  have hxB : x ∈ B := by
    constructor
    · exact ⟨hx.1, le_rfl⟩
    · exact hFx.le
  obtain ⟨c, hcB, hcmin⟩ :=
    hBcompact.exists_isMinOn ⟨x, hxB⟩ continuousOn_id
  have hcax : c ∈ Icc a x := hcB.1
  have hFc_nonneg : 0 ≤ F c := hcB.2
  have hac : a < c := by
    rcases lt_or_eq_of_le hcax.1 with hac | rfl
    · exact hac
    · linarith
  have hFc_nonpos : F c ≤ 0 := by
    by_contra hposnot
    have hFcpos : 0 < F c := lt_of_not_ge hposnot
    have hzmem : (0 : ℝ) ∈ Icc (F a) (F c) := ⟨ha_strict.le, hFcpos.le⟩
    obtain ⟨d, hdac, hFd⟩ :=
      (intermediate_value_Icc hac.le (hFcont.continuousOn)) hzmem
    have hdB : d ∈ B := by
      constructor
      · exact ⟨hdac.1, hdac.2.trans hcax.2⟩
      · simp [hFd]
    have hcd : c ≤ d := hcmin hdB
    have hdc : d < c := lt_of_le_of_ne hdac.2 (by
      intro hdc
      subst d
      linarith)
    linarith
  have hFc : F c = 0 := le_antisymm hFc_nonpos hFc_nonneg
  have hc_upper : c ≤ a + 1 := hcax.2.trans hx.2
  have hcwindow : ∀ t ∈ Icc (c - 1) c, |P t| ≤ ρ * Q t := by
    intro t ht
    have hFt : F t ≤ 0 := by
      by_cases hta : t ≤ a
      · have htprev : t ∈ Icc (a - 1) a := by
          constructor
          · linarith [ht.1, hc_upper]
          · exact hta
        dsimp [F]
        linarith [hprev t htprev]
      · have hat : a < t := lt_of_not_ge hta
        by_cases htc : t = c
        · simp [htc, hFc]
        · have htc_lt : t < c := lt_of_le_of_ne ht.2 htc
          by_contra hnot
          have hFt0 : 0 ≤ F t := le_of_not_ge hnot
          have htB : t ∈ B := by
            constructor
            · exact ⟨hat.le, htc_lt.le.trans hcax.2⟩
            · exact hFt0
          exact (not_le_of_gt htc_lt) (hcmin htB)
    dsimp [F] at hFt
    linarith
  have hc3 : 3 ≤ c := by linarith
  have hcstrict := claim10_18_one_step_strict h hρ hc3 hcwindow
  dsimp [F] at hFc
  linarith
theorem global_eta_of_compact_seed
    {P Q : ℝ → ℝ} (h : SignedPQData P Q)
    (hpoint : ∀ t ∈ Icc (3 : ℝ) 4, |P t| < Q t) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s → |P s| ≤ η * Q s := by
  obtain ⟨η, hη, hη1, hseed, _⟩ :=
    compact_eta_and_one_step h (a := (4 : ℝ)) (by norm_num) (by
      intro t ht
      apply hpoint t
      constructor <;> linarith [ht.1, ht.2])
  refine ⟨η, hη, hη1, ?_⟩
  have hcovered : ∀ n : ℕ, ∀ t ∈ Icc (3 : ℝ) (4 + n), |P t| ≤ η * Q t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        norm_num at ht
        apply hseed t
        constructor
        · norm_num
          exact ht.1
        · exact ht.2
    | succ n ih =>
        have ha : (4 : ℝ) ≤ 4 + n := by
          exact le_add_of_nonneg_right (Nat.cast_nonneg n)
        have hprev : ∀ t ∈ Icc ((4 + (n : ℝ)) - 1) (4 + n),
            |P t| ≤ η * Q t := by
          intro t ht
          apply ih t
          constructor
          · linarith [ht.1]
          · exact ht.2
        have hnext := propagate_one_unit h hη ha hprev
        intro t ht
        rw [Nat.cast_succ] at ht
        by_cases hta : t ≤ 4 + (n : ℝ)
        · exact ih t ⟨ht.1, hta⟩
        · apply hnext t
          constructor
          · exact le_of_not_ge hta
          · linarith [ht.2]
  intro s hs
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge (s - 4)
  exact hcovered n s ⟨hs, by exact_mod_cast (show s ≤ 4 + (n : ℝ) by linarith)⟩
theorem lemma10_17_global_uniform_eta
    {Tplus Tminus P Q : ℝ → ℝ} (h : SignedPQData P Q)
    (hP : P = fun s => Tplus s - Tminus s)
    (hQ : Q = fun s => Tplus s + Tminus s)
    (hp_pos : ∀ s ∈ Icc (3 : ℝ) 4, 0 < Tplus s)
    (hm_pos : ∀ s ∈ Icc (3 : ℝ) 4, 0 < Tminus s) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s → |P s| ≤ η * Q s := by
  apply global_eta_of_compact_seed h
  intro s hs
  rw [hP, hQ, abs_lt]
  constructor <;> linarith [hp_pos s hs, hm_pos s hs]
end Section10Lemma1017Comparison
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace BridgeAssembly
open Section10Lemma1017Comparison
def clampTwo (R : ℝ → ℝ) (s : ℝ) : ℝ := R (max s 2)
lemma clampTwo_continuous {R : ℝ → ℝ} (hR : ContinuousOn R (Ioi 0)) :
    Continuous (clampTwo R) := by
  change Continuous (R ∘ fun s : ℝ => max s 2)
  exact hR.comp_continuous (continuous_id.max continuous_const)
    (fun s => lt_of_lt_of_le (by norm_num) (le_max_right s 2))
lemma clampTwo_eq {R : ℝ → ℝ} {s : ℝ} (hs : 2 ≤ s) : clampTwo R s = R s := by
  simp [clampTwo, max_eq_left hs]
lemma signedPairing_continuous {b : ℝ} {R q : ℝ → ℝ}
    (hR : Continuous R) (hq : Continuous q) :
    Continuous (section10SignedPairing b R q) := by
  have hf : Continuous (fun t => q (t + 1) * R t) :=
    (hq.comp (continuous_id.add continuous_const)).mul hR
  change Continuous (fun s => s * q s * R s -
    b * ∫ t in s - 1..s, q (t + 1) * R t)
  exact ((continuous_id.mul hq).mul hR).sub
    (continuous_const.mul (movingWindow_continuous hf))
lemma pairing_clampTwo {b s : ℝ} {R q : ℝ → ℝ} (hs : 3 ≤ s) :
    section10SignedPairing b (clampTwo R) q s = section10SignedPairing b R q s := by
  have hs2 : 2 ≤ s := by linarith
  simp only [section10SignedPairing, clampTwo_eq hs2]
  have hi : (∫ t in s - 1..s, q (t + 1) * clampTwo R t) =
      ∫ t in s - 1..s, q (t + 1) * R t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (s - 1) s := by
      simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
    change q (t + 1) * clampTwo R t = q (t + 1) * R t
    rw [clampTwo_eq (by linarith [ht'.1] : 2 ≤ t)]
  rw [hi]
lemma clampTwo_hasDerivAt_P {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (clampTwo (section13Phat H))
      (-(2 * clampTwo (section13Phat H) s - clampTwo (section13Phat H) (s - 1)) / s) s := by
  have hev : clampTwo (section13Phat H) =ᶠ[𝓝 s] section13Phat H := by
    filter_upwards [eventually_gt_nhds (by linarith : 2 < s)] with z hz
    exact clampTwo_eq hz.le
  have hd := (section13Phat_dde hH.toSection13HatContract hs).congr_of_eventuallyEq hev
  apply hd.congr_deriv
  rw [clampTwo_eq (by linarith : 2 ≤ s), clampTwo_eq (by linarith : 2 ≤ s - 1)]
lemma clampTwo_hasDerivAt_Q {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {s : ℝ} (hs : 3 < s) :
    HasDerivAt (clampTwo (section13Qhat H))
      (-(2 * clampTwo (section13Qhat H) s + clampTwo (section13Qhat H) (s - 1)) / s) s := by
  have hev : clampTwo (section13Qhat H) =ᶠ[𝓝 s] section13Qhat H := by
    filter_upwards [eventually_gt_nhds (by linarith : 2 < s)] with z hz
    exact clampTwo_eq hz.le
  have hd := (section13Qhat_dde hH.toSection13HatContract hs).congr_of_eventuallyEq hev
  apply hd.congr_deriv
  rw [clampTwo_eq (by linarith : 2 ≤ s), clampTwo_eq (by linarith : 2 ≤ s - 1)]
theorem section13_signedPQData {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    SignedPQData (clampTwo (section13Phat H)) (clampTwo (section13Qhat H)) := by
  let P := clampTwo (section13Phat H)
  let Q := clampTwo (section13Qhat H)
  have hPc : Continuous P := clampTwo_continuous
    ((hH.continuous .plus).sub (hH.continuous .minus))
  have hQc : Continuous Q := clampTwo_continuous (section13Qhat_continuousOn hH.toSection13HatContract)
  refine ⟨hPc, hQc, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    change 0 < section13Qhat H (max s 2)
    exact section13Qhat_pos hH.toSection13HatContract
      (lt_of_lt_of_le (by norm_num) (le_max_right s 2))
  · intro s hs
    exact clampTwo_hasDerivAt_P hH hs
  · intro s hs
    exact clampTwo_hasDerivAt_Q hH hs
  · intro s hs
    have hz : ∀ u, 3 < u →
        section10SignedPairing (-1) P adjointMinus u = 0 := by
      intro u hu
      rw [pairing_clampTwo hu.le]
      change section10SignedPairing (-1) (section13Phat H) section13AdjointMinus u = 0
      exact section13Phat_pairing_zero hH hu
    have hzero : section10SignedPairing (-1) P adjointMinus 3 = 0 :=
      continuous_zero_at_three (signedPairing_continuous hPc continuous_const) hz
    have hall : section10SignedPairing (-1) P adjointMinus s = 0 := by
      rcases hs.eq_or_lt with rfl | hslt
      · exact hzero
      · exact hz s hslt
    simpa [section10SignedPairing] using hall
  · intro s hs
    have hqcont : Continuous adjointPlus :=
      (continuous_id.pow 2).sub (continuous_const.mul continuous_id) |>.add continuous_const
    have hz : ∀ u, 3 < u → section10SignedPairing 1 Q adjointPlus u = 0 := by
      intro u hu
      rw [pairing_clampTwo hu.le]
      change section10SignedPairing 1 (section13Qhat H) section13AdjointPlus u = 0
      exact section13Qhat_pairing_zero hH hu
    have hzero : section10SignedPairing 1 Q adjointPlus 3 = 0 :=
      continuous_zero_at_three (signedPairing_continuous hQc hqcont) hz
    have hall : section10SignedPairing 1 Q adjointPlus s = 0 := by
      rcases hs.eq_or_lt with rfl | hslt
      · exact hzero
      · exact hz s hslt
    simpa [section10SignedPairing] using hall
theorem section13_global_uniform_eta {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s, 3 ≤ s →
      |section13Phat H s| ≤ η * section13Qhat H s := by
  let Tp := clampTwo (H.T .plus)
  let Tm := clampTwo (H.T .minus)
  let P := clampTwo (section13Phat H)
  let Q := clampTwo (section13Qhat H)
  have hP : P = fun s => Tp s - Tm s := by
    funext s
    simp [P, Tp, Tm, clampTwo, section13Phat]
  have hQ : Q = fun s => Tp s + Tm s := by
    funext s
    simp [Q, Tp, Tm, clampTwo, section13Qhat]
  obtain ⟨η, hη, hη1, hbound⟩ :=
    lemma10_17_global_uniform_eta (section13_signedPQData hH) hP hQ
      (fun s _ => hH.positive .plus (max s 2) (by
        exact lt_of_lt_of_le (by norm_num) (le_max_right s 2)))
      (fun s _ => hH.positive .minus (max s 2) (by
        exact lt_of_lt_of_le (by norm_num) (le_max_right s 2)))
  refine ⟨η, hη, hη1, ?_⟩
  intro s hs
  simpa [P, Q, clampTwo_eq (by linarith : 2 ≤ s)] using hbound s hs
structure Section13HatSection10BridgeAtThree (H : Section13HatLayers) (sign : ErrorSign) where
  Qhat : ℝ → ℝ
  dde : Section10DDEApparatus Qhat 3
  K : ℝ
  one_le_K : 1 ≤ K
  hat_le : ∀ s, 3 ≤ s → H.T sign s ≤ K * Qhat s
  Q_le : ∀ s, 3 ≤ s → Qhat s ≤ K * H.T sign s
noncomputable def section13_bridgeAtThree {H : Section13HatLayers}
    (hH : Section13HatSourceContract H) (sign : ErrorSign) :
    Section13HatSection10BridgeAtThree H sign := by
  let hex := section13_global_uniform_eta hH
  let η := Classical.choose hex
  have hspec := Classical.choose_spec hex
  have hη : 0 < η := hspec.1
  have hη1 : η < 1 := hspec.2.1
  have hbound : ∀ s, 3 ≤ s →
      |section13Phat H s| ≤ η * section13Qhat H s := hspec.2.2
  let K : ℝ := 2 / (1 - η)
  have hden : 0 < 1 - η := by linarith
  have hK1 : 1 ≤ K := by dsimp [K]; apply (le_div_iff₀ hden).2; linarith
  have hcmp := fun s (hs : 3 ≤ s) => section13_comparison_of_P_abs_le hη.le hη1 (hbound s hs)
  refine ⟨section13Qhat H, ?_, K, hK1, ?_, ?_⟩
  · refine ⟨section13AdjointPlus, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (section13Qhat_continuousOn hH.toSection13HatContract).mono
        (by intro s hs; norm_num at hs ⊢; linarith)
    · intro s hs; exact section13Qhat_pos hH.toSection13HatContract (by linarith)
    · intro s hs; dsimp [section13AdjointPlus]; nlinarith [sq_nonneg (s - 1)]
    · intro s hs; exact section13Qhat_dde hH.toSection13HatContract hs
    · intro s _; exact section13AdjointPlus_dde s
    · intro s hs
      simpa [section10Pairing, section10SignedPairing] using section13Qhat_pairing_zero hH hs
  · intro s hs
    have hc := hcmp s hs
    have hupperK : (1 + η) / 2 ≤ 2 / (1 - η) := by
      apply (le_div_iff₀ hden).2
      nlinarith [sq_nonneg η]
    cases sign with
    | plus =>
        have hQ := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
        have hu := hc.2.1
        dsimp [K]
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact hupperK
    | minus =>
        have hQ := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
        have hu := hc.2.2.2
        dsimp [K]
        apply hu.trans
        apply mul_le_mul_of_nonneg_right _ hQ.le
        exact hupperK
  · intro s hs
    have hc := hcmp s hs
    cases sign with
    | plus =>
        have hl := hc.1
        dsimp [K]
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / (1 - η))
        field_simp [ne_of_gt hden] at this ⊢
        nlinarith
    | minus =>
        have hl := hc.2.2.1
        dsimp [K]
        have := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 / (1 - η))
        field_simp [ne_of_gt hden] at this ⊢
        nlinarith
end BridgeAssembly
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma section13AdjointPlus_window_lower
    {s t : ℝ} (hs : 4 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    section13AdjointPlus s ≤ section13AdjointPlus (t + 1) := by
  dsimp [section13AdjointPlus]
  have hprod : 0 ≤ (t - (s - 1)) * (t + (s - 1)) :=
    mul_nonneg (by linarith [ht.1]) (by linarith [ht.1, hs])
  nlinarith
theorem section13Qhat_lemma1022_local_premise
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        ∫ t in s - 1..s, section13Qhat H t := by
  filter_upwards [eventually_ge_atTop (4 : ℝ)] with s hs
  have hab : s - 1 ≤ s := by linarith
  have hqpos : 0 < section13AdjointPlus s := by
    dsimp [section13AdjointPlus]
    nlinarith [sq_nonneg (s - 1)]
  have hQcont : ContinuousOn (section13Qhat H) (Icc (s - 1) s) :=
    (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
      intro t ht
      exact (by linarith [ht.1] : 0 < t))
  have hleftInt : IntervalIntegrable
      (fun t => section13AdjointPlus s * section13Qhat H t) volume (s - 1) s :=
    by
      have hc : ContinuousOn
          (fun t : ℝ => section13AdjointPlus s * section13Qhat H t)
          (Icc (s - 1) s) :=
        (continuousOn_const : ContinuousOn
          (fun _t : ℝ => section13AdjointPlus s) (Icc (s - 1) s)).mul hQcont
      rw [← uIcc_of_le hab] at hc
      exact hc.intervalIntegrable
  have hrightInt : IntervalIntegrable
      (fun t => section13AdjointPlus (t + 1) * section13Qhat H t) volume (s - 1) s := by
    have hqcont : ContinuousOn (fun t : ℝ => section13AdjointPlus (t + 1))
        (Icc (s - 1) s) :=
      ((continuous_id.add continuous_const).pow 2 |>.sub
        (continuous_const.mul (continuous_id.add continuous_const)) |>.add
        continuous_const).continuousOn
    have hc := hqcont.mul hQcont
    rw [← uIcc_of_le hab] at hc
    exact hc.intervalIntegrable
  have hweighted :
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
        ∫ t in s - 1..s,
          section13AdjointPlus (t + 1) * section13Qhat H t := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hab hleftInt hrightInt
    intro t ht
    exact mul_le_mul_of_nonneg_right
      (section13AdjointPlus_window_lower hs ht)
      (section13Qhat_pos hH.toSection13HatContract (by linarith [ht.1])).le
  have hpair := section13Qhat_pairing_zero hH (by linarith : 3 < s)
  simp only [section10SignedPairing, one_mul, sub_eq_zero] at hpair
  have hsQ :
      (∫ t in s - 1..s, section13Qhat H t) ≤ s * section13Qhat H s := by
    apply (mul_le_mul_iff_of_pos_left hqpos).mp
    calc
      section13AdjointPlus s *
          (∫ t in s - 1..s, section13Qhat H t) ≤
          ∫ t in s - 1..s,
            section13AdjointPlus (t + 1) * section13Qhat H t := hweighted
      _ = section13AdjointPlus s * (s * section13Qhat H s) := by
        rw [← hpair]
        ring
  have hQpos := section13Qhat_pos hH.toSection13HatContract (by linarith : 0 < s)
  nlinarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def proposition131iiPhaseConstant : ℝ :=
  Section10CanonicalXi.xi (Real.exp 2) +
    Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3)
lemma proposition1023_coarse_phase_exported :
    ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) +
          proposition131iiPhaseConstant * s := by
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with s hs
  have hs1 : 1 ≤ s := (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hxiInt : IntervalIntegrable Section10CanonicalXi.xi volume (1 : ℝ) s :=
    Section10CanonicalXi.xi_continuous.intervalIntegrable 1 s
  let M := Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant
  have hMInt : IntervalIntegrable (fun _ : ℝ => M) volume 1 s :=
    continuous_const.intervalIntegrable 1 s
  have hmono : (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
      ∫ _t in (1 : ℝ)..s, M := by
    apply intervalIntegral.integral_mono_on hs1 hxiInt hMInt
    intro t ht
    have h := Section10CanonicalXi.coarse_phase_uniform_on_Icc hs ht
    change Section10CanonicalXi.xi t ≤
      Real.log s + Real.log (Real.log (3 * s)) + proposition131iiPhaseConstant at h
    exact h
  rw [intervalIntegral.integral_const] at hmono
  change (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M at hmono
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
    apply Real.log_nonneg
    have hlogs2 : 2 ≤ Real.log s := by
      rw [← Real.exp_log hspos] at hs
      exact Real.exp_le_exp.mp hs
    have hm := Real.strictMonoOn_log.monotoneOn hspos
      (mul_pos (by norm_num) hspos) (by nlinarith : s ≤ 3 * s)
    linarith
  have hA0 : 0 ≤ proposition131iiPhaseConstant := by
    unfold proposition131iiPhaseConstant
    have hx := Section10CanonicalXi.xi_pos
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2))
    have hl : 0 ≤ Real.log (Section10CanonicalXi.xi (Real.exp 2) + 3) :=
      Real.log_nonneg (by linarith)
    linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  calc
    (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤ (s - 1) * M := hmono
    _ ≤ s * M := by nlinarith
    _ = s * Real.log s + s * Real.log (Real.log (3 * s)) +
        proposition131iiPhaseConstant * s := by dsimp [M]; ring
theorem proposition131iiUniformQuantitativeLower_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Proposition131iiUniformQuantitativeLower H := by
  have hlocal := section13Qhat_lemma1022_local_premise hH
  have hlocal' : ∀ᶠ s : ℝ in atTop,
      (s + 1) * section13Qhat H s ≥
        1 * ∫ t in s - 1..s, section13Qhat H t := by
    simpa only [one_mul] using hlocal
  obtain ⟨c, hc, hbarrier⟩ :=
    Section10Lemma1022.lemma10_22_lower_barrier_one
      (E := (1 : ℝ)) (s₀ := (1 : ℝ))
      (f := section13Qhat H) (by norm_num) (by norm_num)
      (section13Qhat_continuousOn hH.toSection13HatContract |>.mono (by
        intro s hs
        exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (fun s hs => section13Qhat_pos hH.toSection13HatContract
        (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs))
      (by simpa only [one_mul] using hlocal')
  let A : ℝ := proposition131iiPhaseConstant
  have hphase : ∀ᶠ s : ℝ in atTop,
      (∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) ≤
        s * Real.log s + s * Real.log (Real.log (3 * s)) + A * s := by
    simpa [A] using proposition1023_coarse_phase_exported
  obtain ⟨η, hη, hη1, hcomparison⟩ :=
    BridgeAssembly.section13_global_uniform_eta hH
  let a : ℝ := (1 - η) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let C : ℝ := max 0 A + c * (1 + Real.exp 1) + |Real.log a|
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have htail : ∀ᶠ s : ℝ in atTop,
      ∀ sign : ErrorSign, proposition131iiLowerProfile C s ≤ H.T sign s := by
    filter_upwards [hbarrier, hphase, eventually_ge_atTop (3 : ℝ)] with s hbar hph hs
    have hspos : 0 < s := by linarith
    have harg : 0 < s + Real.exp 1 := add_pos hspos (Real.exp_pos 1)
    have hlogarg : Real.log (s + Real.exp 1) ≤ s + Real.exp 1 := by
      have h := Real.log_le_sub_one_of_pos harg
      linarith
    have hc0 : 0 ≤ c := le_trans (by norm_num) hc
    have hclog : c * Real.log (s + Real.exp 1) ≤ c * (1 + Real.exp 1) * s := by
      have hmul := mul_le_mul_of_nonneg_left hlogarg hc0
      have hce : c * Real.exp 1 ≤ c * Real.exp 1 * s := by
        nlinarith [mul_nonneg hc0 (Real.exp_pos 1).le]
      nlinarith
    have hA : A ≤ max 0 A := le_max_right 0 A
    have hmaxA0 : 0 ≤ max 0 A := le_max_left 0 A
    have habs0 : 0 ≤ |Real.log a| := abs_nonneg _
    have hlogA : -Real.log a ≤ |Real.log a| := neg_le_abs _
    have hlogScaled : -Real.log a ≤ |Real.log a| * s := by
      calc
        -Real.log a ≤ |Real.log a| := hlogA
        _ ≤ |Real.log a| * s := by nlinarith
    have hexponent :
        -s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s ≤
          Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1)) := by
      dsimp [C]
      nlinarith [mul_le_mul_of_nonneg_right hA hspos.le]
    have hbar' :
        Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
          c * Real.log (s + Real.exp 1)) < section13Qhat H s := by
      simpa using hbar
    have hprofileQ : proposition131iiLowerProfile C s <
        a * section13Qhat H s := by
      have hexp := Real.exp_le_exp.mpr hexponent
      have halog : Real.exp (Real.log a -
            ((∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) +
              c * Real.log (s + Real.exp 1))) =
          a * Real.exp (-(∫ t in (1 : ℝ)..s, Section10CanonicalXi.xi t) -
              c * Real.log (s + Real.exp 1)) := by
        rw [Real.exp_sub, Real.exp_log ha]
        rw [div_eq_mul_inv, ← Real.exp_neg]
        congr 2
        ring
      unfold proposition131iiLowerProfile
      rw [halog] at hexp
      exact hexp.trans_lt (mul_lt_mul_of_pos_left hbar' ha)
    intro sign
    have hcmp := section13_comparison_of_P_abs_le hη.le hη1 (hcomparison s hs)
    cases sign with
    | plus =>
        exact hprofileQ.le.trans hcmp.1
    | minus =>
        exact hprofileQ.le.trans hcmp.2.2.1
  rcases eventually_atTop.1 htail with ⟨M₀, hM₀⟩
  let M : ℝ := max 3 M₀
  refine ⟨C, M, hC, le_max_left _ _, ?_⟩
  intro sign s hs
  exact hM₀ s (le_trans (le_max_right 3 M₀) hs) sign
end MathlibNt.SieveTheory
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1028FirstCrossing
noncomputable def normalizedMinusBase
    (R ξ : ℝ → ℝ) (s : ℝ) : ℝ :=
  -R (s - 1) / (s * R s) + ξ s - 2 / s
structure FirstCrossingDDEApparatus (R : ℝ → ℝ) (β : ℝ) where
  adjoint : ℝ → ℝ
  beta_ge_one : 1 ≤ β
  continuous : ContinuousOn R (Ioi (β - 1))
  positive : ∀ s, β - 1 < s → 0 < R s
  original_dde : ∀ s, β < s →
    HasDerivAt R (-(2 * R s + R (s - 1)) / s) s
  adjoint_positive : ∀ s, β ≤ s → 0 < adjoint s
  adjoint_dde : ∀ s, 0 < s →
    HasDerivAt (fun u => u * adjoint u)
      (2 * adjoint s + adjoint (s + 1)) s
  pairing_zero : ∀ s, β < s →
    s * adjoint s * R s = ∫ t in s - 1..s, adjoint (t + 1) * R t
structure Section10CommonMajorant (R : ℝ → ℝ) where
  xi : ℝ → ℝ
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0
end Section10Lemma1028FirstCrossing
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly
namespace CutoffCorrectedRatio
abbrev CutoffMajorant := Section10Lemma1028FirstCrossing.Section10CommonMajorant
theorem section10_unitShift_after_cutoff
    {R : ℝ → ℝ} (hDDE : Section10DDEApparatus R 3)
    (Q : CutoffMajorant R) {s : ℝ} (hs : Q.cutoff ≤ s) :
    R s ≤ Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs0 : 0 < s := by linarith
  have hR : 0 < R s := hDDE.positive s (by linarith)
  have hA : 0 < Q.A := zero_lt_one.trans_le Q.one_le_A
  have hlog : 0 < Real.log (Real.exp 1 * s) := h2Sieve_log_e_mul_pos (by linarith)
  have hden : 0 < s * Real.log (Real.exp 1 * s) := mul_pos hs0 hlog
  have hmaj := Q.majorizes_log s hs
  have henv := Q.envelope_slope_nonpos s hs
  have hscaled :
      s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s ≤ R (s - 1) := by
    have hm := mul_le_mul_of_nonneg_left hmaj hs0.le
    have hm' := mul_le_mul_of_nonneg_right hm hR.le
    nlinarith
  have hraw : s * Real.log (Real.exp 1 * s) * R s ≤ Q.A * R (s - 1) := by
    calc
      s * Real.log (Real.exp 1 * s) * R s =
          Q.A * (s * ((1 / Q.A) * Real.log (Real.exp 1 * s)) * R s) := by
            field_simp [ne_of_gt hA]
      _ ≤ Q.A * R (s - 1) := mul_le_mul_of_nonneg_left hscaled hA.le
  calc
    R s ≤ (Q.A * R (s - 1)) / (s * Real.log (Real.exp 1 * s)) := by
      apply (le_div_iff₀ hden).2
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hraw
    _ = Q.A / (s * Real.log (Real.exp 1 * s)) * R (s - 1) := by ring
theorem section13Hat_unitShift_after_cutoff
    {H : Section13HatLayers} (sign : ErrorSign)
    (B : Section13HatSection10BridgeAtThree H sign)
    (Q : CutoffMajorant B.Qhat) {s : ℝ} (hs : Q.cutoff ≤ s) :
    H.T sign s ≤
      (B.K ^ 2 * Q.A) / (s * Real.log (Real.exp 1 * s)) * H.T sign (s - 1) := by
  have hs4 : 4 ≤ s := Q.four_le_cutoff.trans hs
  have hs3 : 3 ≤ s := by linarith
  have hsm3 : 3 ≤ s - 1 := by linarith
  have hq := section10_unitShift_after_cutoff B.dde Q hs
  have hK0 : 0 ≤ B.K := zero_le_one.trans B.one_le_K
  have hcoef0 : 0 ≤ Q.A / (s * Real.log (Real.exp 1 * s)) :=
    div_nonneg (zero_le_one.trans Q.one_le_A)
      (mul_nonneg (by linarith) (h2Sieve_log_e_mul_pos hs3).le)
  calc
    H.T sign s ≤ B.K * B.Qhat s := B.hat_le s hs3
    _ ≤ B.K * (Q.A / (s * Real.log (Real.exp 1 * s)) * B.Qhat (s - 1)) :=
      mul_le_mul_of_nonneg_left hq hK0
    _ ≤ B.K * (Q.A / (s * Real.log (Real.exp 1 * s)) *
        (B.K * H.T sign (s - 1))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (B.Q_le (s - 1) hsm3) hcoef0) hK0
    _ = (B.K ^ 2 * Q.A) / (s * Real.log (Real.exp 1 * s)) *
        H.T sign (s - 1) := by ring
theorem section13Hat_twoStep_after_cutoff
    {H : Section13HatLayers} (sign : ErrorSign)
    (B : Section13HatSection10BridgeAtThree H sign)
    (Q : CutoffMajorant B.Qhat) {M : ℝ} (hM : Q.cutoff ≤ M + 1) :
    H.T sign (M + 2) ≤
      (B.K ^ 2 * Q.A) ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) * H.T sign M := by
  have hM4 : 4 ≤ M + 1 := Q.four_le_cutoff.trans hM
  have h1 := section13Hat_unitShift_after_cutoff sign B Q hM
  have h2 := section13Hat_unitShift_after_cutoff sign B Q
    (hM.trans (by linarith : M + 1 ≤ M + 2))
  have hd1 : 0 < (M + 1) * Real.log (Real.exp 1 * (M + 1)) :=
    mul_pos (by linarith) (h2Sieve_log_e_mul_pos (by linarith))
  have hd2 : 0 < (M + 2) * Real.log (Real.exp 1 * (M + 2)) :=
    mul_pos (by linarith) (h2Sieve_log_e_mul_pos (by linarith))
  have hc2 : 0 ≤ (B.K ^ 2 * Q.A) /
      ((M + 2) * Real.log (Real.exp 1 * (M + 2))) := by
    exact div_nonneg
      (mul_nonneg (sq_nonneg _) (zero_le_one.trans Q.one_le_A)) hd2.le
  have hchain : H.T sign (M + 2) ≤
      ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
        (((B.K ^ 2 * Q.A) / ((M + 1) * Real.log (Real.exp 1 * (M + 1)))) *
          H.T sign M) := by
    calc
      H.T sign (M + 2) ≤
          ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
            H.T sign (M + 1) := by
        convert h2 using 1
        ring_nf
      _ ≤ ((B.K ^ 2 * Q.A) / ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) *
          (((B.K ^ 2 * Q.A) / ((M + 1) * Real.log (Real.exp 1 * (M + 1)))) *
            H.T sign M) := by
        apply mul_le_mul_of_nonneg_left _ hc2
        simpa only [add_sub_cancel_right] using h1
  calc
    H.T sign (M + 2) ≤ _ := hchain
    _ = (B.K ^ 2 * Q.A) ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) * H.T sign M := by
      field_simp [ne_of_gt hd1, ne_of_gt hd2]
private noncomputable def compactRatio
    (H : Section13HatLayers) (sign : ErrorSign) (M : ℝ) : ℝ :=
  weightedHat H sign (M + 2) *
      (M * Real.log (Real.exp 1 * M)) ^ 2 / weightedHat H sign M
private lemma compactRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (compactRatio H sign) (Icc 3 S) := by
  have hT : ContinuousOn (H.T sign) (Ioi 0) := hH.continuous sign
  intro x hx
  have hx0 : 0 < x := by linarith [hx.1]
  have hx20 : 0 < x + 2 := by linarith [hx.1]
  have hTx : ContinuousAt (H.T sign) x :=
    hT.continuousAt (Ioi_mem_nhds hx0)
  have hTx2 : ContinuousAt (H.T sign) (x + 2) :=
    hT.continuousAt (Ioi_mem_nhds hx20)
  have hshift : ContinuousAt (fun y : ℝ => H.T sign (y + 2)) x :=
    hTx2.comp_of_eq (continuousAt_id.add continuousAt_const) rfl
  have harg : ContinuousAt (fun y : ℝ => Real.exp 1 * y) x :=
    continuousAt_const.mul continuousAt_id
  have hlog : ContinuousAt (fun y : ℝ => Real.log (Real.exp 1 * y)) x :=
    harg.log (mul_ne_zero (Real.exp_ne_zero 1) (ne_of_gt hx0))
  have hw0 : ContinuousAt (weightedHat H sign) x := by
    change ContinuousAt (fun y : ℝ => y ^ 2 * H.T sign y) x
    exact (continuousAt_id.pow 2).mul hTx
  have hw2 : ContinuousAt (fun y : ℝ => weightedHat H sign (y + 2)) x := by
    change ContinuousAt (fun y : ℝ => (y + 2) ^ 2 * H.T sign (y + 2)) x
    exact ((continuousAt_id.add continuousAt_const).pow 2).mul hshift
  have hden : weightedHat H sign x ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hx0))
      (ne_of_gt (hH.positive sign x hx0))
  exact ((hw2.mul ((continuousAt_id.mul hlog).pow 2)).div hw0 hden).continuousWithinAt
private theorem compactRatio_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ M, M ∈ Icc (3 : ℝ) S → compactRatio H sign M ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (compactRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  refine ⟨B, ?_⟩
  intro M hM
  exact hB _ ⟨M, hM, rfl⟩
theorem section13HatAsymptoticContract_of_atThree_cutoff
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (bridge : ∀ sign, Section13HatSection10BridgeAtThree H sign)
    (majorant : ∀ sign, CutoffMajorant (bridge sign).Qhat) :
    Section13HatAsymptoticContract H := by
  let bp := bridge ErrorSign.plus
  let bm := bridge ErrorSign.minus
  let qp := majorant ErrorSign.plus
  let qm := majorant ErrorSign.minus
  let S : ℝ := max qp.cutoff qm.cutoff
  have hS4 : 4 ≤ S := qp.four_le_cutoff.trans (le_max_left _ _)
  obtain ⟨Bp, hBp⟩ := compactRatio_bound hH ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := compactRatio_bound hH ErrorSign.minus S
  let Ap : ℝ := bp.K ^ 2 * qp.A
  let Am : ℝ := bm.K ^ 2 * qm.A
  let A : ℝ := max Ap Am
  let Ctail : ℝ := 3 * A ^ 2
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hAp1 : 1 ≤ Ap := by dsimp [Ap]; nlinarith [bp.one_le_K, qp.one_le_A]
  have hA1 : 1 ≤ A := hAp1.trans (le_max_left _ _)
  have hCtail0 : 0 < Ctail := by dsimp [Ctail]; positivity
  have hCpos : 0 < C := hCtail0.trans_le (le_max_left _ _)
  refine ⟨C, hCpos.le, ?_⟩
  intro sign M hM
  have hM0 : 0 < M := by linarith
  have hL : 0 < Real.log (Real.exp 1 * M) := h2Sieve_log_e_mul_pos (by linarith)
  have hd0 : 0 < M * Real.log (Real.exp 1 * M) := mul_pos hM0 hL
  have hTM0 : 0 < H.T sign M := hH.positive sign M hM0
  have hW0 : 0 < weightedHat H sign M :=
    mul_pos (sq_pos_of_pos hM0) hTM0
  by_cases htail : S ≤ M + 1
  · let B := bridge sign
    let Q := majorant sign
    let E : ℝ := B.K ^ 2 * Q.A
    have hQS : Q.cutoff ≤ S := by
      cases sign with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hcut1 : Q.cutoff ≤ M + 1 := hQS.trans htail
    have hEA : E ≤ A := by
      cases sign with
      | plus => exact le_max_left _ _
      | minus => exact le_max_right _ _
    have hE0 : 0 ≤ E := mul_nonneg (sq_nonneg _) (zero_le_one.trans Q.one_le_A)
    have htwo := section13Hat_twoStep_after_cutoff sign B Q hcut1
    have hlog1 : Real.log (Real.exp 1 * M) ≤ Real.log (Real.exp 1 * (M + 1)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hlog2 : Real.log (Real.exp 1 * M) ≤ Real.log (Real.exp 1 * (M + 2)) :=
      Real.log_le_log (by positivity) (by gcongr; linarith)
    have hd1 : M * Real.log (Real.exp 1 * M) ≤
        (M + 1) * Real.log (Real.exp 1 * (M + 1)) :=
      mul_le_mul (by linarith) hlog1 hL.le (by linarith)
    have hd2 : M * Real.log (Real.exp 1 * M) ≤
        (M + 2) * Real.log (Real.exp 1 * (M + 2)) :=
      mul_le_mul (by linarith) hlog2 hL.le (by linarith)
    have hden : (M * Real.log (Real.exp 1 * M)) ^ 2 ≤
        ((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2))) := by
      simpa only [pow_two] using
        mul_le_mul hd1 hd2 hd0.le (hd0.le.trans hd1)
    have hsq : E ^ 2 ≤ A ^ 2 := by
      simpa only [pow_two] using mul_le_mul hEA hEA hE0 (hE0.trans hEA)
    have hcoeff : E ^ 2 /
        (((M + 1) * Real.log (Real.exp 1 * (M + 1))) *
          ((M + 2) * Real.log (Real.exp 1 * (M + 2)))) ≤
        (A / (M * Real.log (Real.exp 1 * M))) ^ 2 := by
      calc
        _ ≤ E ^ 2 / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg E) (sq_pos_of_pos hd0) hden
        _ ≤ A ^ 2 / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
          div_le_div_of_nonneg_right hsq (sq_nonneg _)
        _ = _ := (div_pow _ _ 2).symm
    have hchain : H.T sign (M + 2) ≤
        (A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M :=
      htwo.trans (mul_le_mul_of_nonneg_right hcoeff hTM0.le)
    have hratio : (M + 2) ^ 2 ≤ 3 * M ^ 2 := by nlinarith
    have hweighted := mul_le_mul_of_nonneg_left hchain (sq_nonneg (M + 2))
    have htailfinal : weightedHat H sign (M + 2) ≤
        (Ctail / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by
      calc
        weightedHat H sign (M + 2) ≤ (M + 2) ^ 2 *
            ((A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M) := by
          simpa only [weightedHat] using hweighted
        _ ≤ (3 * M ^ 2) * ((A / (M * Real.log (Real.exp 1 * M))) ^ 2 * H.T sign M) :=
          mul_le_mul_of_nonneg_right hratio (mul_nonneg (sq_nonneg _) hTM0.le)
        _ = (Ctail / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by
          dsimp [Ctail, weightedHat]
          field_simp [ne_of_gt hM0, ne_of_gt hL]
    exact htailfinal.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) hW0.le)
  · have hMS : M ≤ S := by linarith
    have hlocal : compactRatio H sign M ≤ Ccompact := by
      cases sign with
      | plus => exact (hBp M ⟨by linarith, hMS⟩).trans ((le_max_left Bp Bm).trans (le_max_right 1 _))
      | minus => exact (hBm M ⟨by linarith, hMS⟩).trans ((le_max_right Bp Bm).trans (le_max_right 1 _))
    have hlocalC : compactRatio H sign M ≤ C := hlocal.trans (le_max_right _ _)
    change weightedHat H sign (M + 2) ≤
      (C / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M
    dsimp [compactRatio] at hlocalC
    have hmul : weightedHat H sign (M + 2) *
        (M * Real.log (Real.exp 1 * M)) ^ 2 ≤ C * weightedHat H sign M :=
      (div_le_iff₀ hW0).1 hlocalC
    calc
      weightedHat H sign (M + 2) =
          (weightedHat H sign (M + 2) * (M * Real.log (Real.exp 1 * M)) ^ 2) /
            (M * Real.log (Real.exp 1 * M)) ^ 2 := by
              apply (eq_div_iff (ne_of_gt (sq_pos_of_pos hd0))).2
              ring
      _ ≤ (C * weightedHat H sign M) / (M * Real.log (Real.exp 1 * M)) ^ 2 :=
        (div_le_div_iff_of_pos_right (sq_pos_of_pos hd0)).2 hmul
      _ = (C / (M * Real.log (Real.exp 1 * M)) ^ 2) * weightedHat H sign M := by ring
end CutoffCorrectedRatio
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma qD_eq_dde_main
    {H : Section13HatLayers} {D d Δ t : ℝ} (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t) :
    qD H sign.opposite D d Δ t =
      (perturbation D d 0 t * (t * H.T sign.opposite (t - 1)) /
          (1 + t ^ d / Real.log D)) *
        ((t - 1) / t) ^ (1 - Δ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have htm0 : 0 < t - 1 := sub_pos.mpr ht
  have hbase : 0 < 1 + t ^ d / Real.log D := by
    have : 0 ≤ t ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
    linarith
  simp only [qD, Section13HatLayers.kappaHat, perturbation]
  norm_num [Real.rpow_one]
  rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div],
      Real.inv_rpow (div_pos htm0 ht0).le, ← Real.rpow_neg (div_pos htm0 ht0).le]
  rw [Real.rpow_sub_one hbase.ne']
  rw [show 1 - Δ = 1 + (-Δ) by ring,
      Real.rpow_add (div_pos htm0 ht0), Real.rpow_one]
  field_simp [hbase.ne', ne_of_gt ht0, ne_of_gt htm0]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
lemma moving_perturbationSlope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 0 t ≤
      (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
  let z : ℝ := t ^ d / Real.log D
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
  have hb : 0 < 1 + z := by linarith
  have hzlog : z / (1 + z) ≤ Real.log (1 + z) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hi
    have heq : z / (1 + z) = 1 - (1 + z)⁻¹ := by
      field_simp [hb.ne']
      ring
    rw [heq]
    linarith
  have htpow : t * t ^ (d - 1) = t ^ d := by
    calc
      t * t ^ (d - 1) = t ^ (1 : ℝ) * t ^ (d - 1) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + (d - 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ d := by ring_nf
  have hterm : t * (d * t ^ (d - 1) / Real.log D) /
        (1 + t ^ d / Real.log D) = d * (z / (1 + z)) := by
    dsimp [z]
    rw [show t * (d * t ^ (d - 1) / Real.log D) =
      d * (t * t ^ (d - 1)) / Real.log D by ring, htpow]
    ring
  rw [perturbationSlope]
  simp only [add_zero]
  rw [hterm]
  calc
    Real.log (1 + z) + d * (z / (1 + z)) ≤
        Real.log (1 + z) + d * Real.log (1 + z) := by gcongr
    _ = (d + 1) * Real.log (1 + z) := by ring
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace SourceClaim146AssemblyNext
open BridgeAssembly
def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)
def Proposition131MovingDelayedCurrentRatioOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t ≤ t * H.T sign.opposite (t - 1)
end SourceClaim146AssemblyNext
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.SourceClaim146AssemblyNext
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
def MovingDDEAsymptoticCertificateOnSource
    (H : Section13HatLayers) (sign : ErrorSign) (d M : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧
    (∀ t, M ≤ t → t ≤ (Real.log D) ^ (1 / d) →
      t ≤ sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D))) ∧
    (∀ t, (Real.log D) ^ (1 / d) < t → t ≤ sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)))
private lemma slope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 0 t ≤
      (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
  exact moving_perturbationSlope_le_log hlog hd ht
theorem movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {d M : ℝ}
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M) :
    MovingDDEAsymptoticCertificateOnSource H sign d M := by
  rcases hratio with ⟨hd, hM, D₀, hD₀, hratio⟩
  let Dm : ℝ := Real.exp (M ^ d)
  have hDm : 1 < Dm := by
    dsimp [Dm]
    exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos (by linarith) _)
  let D₁ : ℝ := max D₀ Dm
  refine ⟨D₁, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Dm).trans hD
  have hDmD : Dm ≤ D := (le_max_right D₀ Dm).trans hD
  have hD1 : 1 < D := hD₀.trans_le hD₀D
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hMdlog : M ^ d ≤ Real.log D := by
    have hm := Real.strictMonoOn_log.monotoneOn (Real.exp_pos (M ^ d))
      (zero_lt_one.trans hD1) hDmD
    simpa [Dm] using hm
  have hMcut : M ≤ (Real.log D) ^ (1 / d) := by
    have hp := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith : 0 ≤ M) d)
      hMdlog (by positivity : 0 ≤ 1 / d)
    have hc : (M ^ d) ^ (1 / d) = M := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ M)]
      have : d * (1 / d) = 1 := by field_simp
      rw [this, Real.rpow_one]
    rwa [hc] at hp
  rcases hratio D hD₀D with ⟨hMσ, hratioD⟩
  refine ⟨hMσ, ?_, ?_⟩
  · intro t hMt hcut htσ
    have ht : 0 < t := by linarith
    let z : ℝ := t ^ d / Real.log D
    let W : ℝ := weightedHat H sign t
    let A : ℝ := t * H.T sign.opposite (t - 1)
    have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
    have hz1 : z ≤ 1 := h2Sieve_below_cutoff_z_le_one hlog hd ht hcut
    have hb : 0 < 1 + z := by linarith
    have hW0 : 0 ≤ W := by
      dsimp [W, weightedHat]
      exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
    have hratioRaw := hratioD t hMt htσ
    have hratioOne : 2 * ((d + 1) * W) ≤ A := by
      dsimp [z, W, A] at hratioRaw ⊢
      calc
        2 * ((d + 1) * weightedHat H sign t) =
            2 * (d + 1) * 1 * weightedHat H sign t := by ring
        _ ≤ 2 * (d + 1) * max 1
            (Real.log (1 + t ^ d / Real.log D)) * weightedHat H sign t := by
              gcongr
              exact le_max_left _ _
        _ ≤ t * H.T sign.opposite (t - 1) := hratioRaw
    have hden : (d + 1) * W * (1 + z) ≤ A := by
      have hx0 : 0 ≤ (d + 1) * W := mul_nonneg (by linarith) hW0
      nlinarith
    have hs := slope_le_log hlog hd.le ht
    have hlogz : Real.log (1 + z) ≤ z := by
      linarith [Real.log_le_sub_one_of_pos hb]
    have hsW : W * perturbationSlope D d 0 t ≤ (d + 1) * W * z := by
      calc
        W * perturbationSlope D d 0 t ≤
            W * ((d + 1) * Real.log (1 + z)) := by
              apply mul_le_mul_of_nonneg_left _ hW0
              simpa [z] using hs
        _ ≤ W * ((d + 1) * z) := by gcongr
        _ = (d + 1) * W * z := by ring
    calc
      weightedHat H sign t * perturbationSlope D d 0 t ≤
          (d + 1) * weightedHat H sign t * (t ^ d / Real.log D) := hsW
      _ ≤ t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            change (d + 1) * W * z ≤ A * (z / (1 + z))
            rw [show A * (z / (1 + z)) = (A * z) / (1 + z) by ring]
            apply (le_div_iff₀ hb).2
            have hm := mul_le_mul_of_nonneg_right hden hz0
            nlinarith
  · intro t hcut htσ
    have ht : 0 < t := (Real.rpow_pos_of_pos hlog _).trans hcut
    have hMt : M ≤ t := hMcut.trans hcut.le
    let z : ℝ := t ^ d / Real.log D
    let W : ℝ := weightedHat H sign t
    let A : ℝ := t * H.T sign.opposite (t - 1)
    have hz1 : 1 < z := by dsimp [z]; exact h2Sieve_above_cutoff_one_lt_z hlog hd hcut
    have hb : 0 < 1 + z := by linarith
    have hW0 : 0 ≤ W := by
      dsimp [W, weightedHat]
      exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
    have hA0 : 0 ≤ A := by
      dsimp [A]
      exact (mul_pos ht (hH.positive sign.opposite (t - 1) (by linarith))).le
    have hratioRaw := hratioD t hMt htσ
    have hratioLog : 2 * ((d + 1) * Real.log (1 + z) * W) ≤ A := by
      dsimp [z, W, A] at hratioRaw ⊢
      calc
        2 * ((d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t) =
            2 * (d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t := by ring
        _ ≤ 2 * (d + 1) * max 1
            (Real.log (1 + t ^ d / Real.log D)) * weightedHat H sign t := by
              gcongr
              exact le_max_right _ _
        _ ≤ t * H.T sign.opposite (t - 1) := hratioRaw
    have hhalf : (1 / 2 : ℝ) ≤ z / (1 + z) := by
      apply (le_div_iff₀ hb).2
      linarith
    have hs := slope_le_log hlog hd.le ht
    have hsW : W * perturbationSlope D d 0 t ≤
        (d + 1) * Real.log (1 + z) * W := by
      calc
        W * perturbationSlope D d 0 t ≤
            W * ((d + 1) * Real.log (1 + z)) := by
              apply mul_le_mul_of_nonneg_left _ hW0
              simpa [z] using hs
        _ = (d + 1) * Real.log (1 + z) * W := by ring
    dsimp [z, W, A] at hsW hratioLog hhalf ⊢
    calc
      weightedHat H sign t * perturbationSlope D d 0 t ≤
          (d + 1) * Real.log (1 + t ^ d / Real.log D) * weightedHat H sign t := hsW
      _ ≤ (1 / 2) * (t * H.T sign.opposite (t - 1)) := by linarith
      _ ≤ t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            nlinarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem exists_sourceSigma_fixed_lower_threshold
    (d L : ℝ) (hd : 0 ≤ d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D → L ≤ sourceSigma D d := by
  let X : ℝ := max 1 L
  have hX1 : 1 ≤ X := le_max_left _ _
  have hLX : L ≤ X := le_max_right _ _
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  let D₀ : ℝ := Real.exp (Real.exp X)
  have hD₀ : 1 < D₀ := Real.one_lt_exp_iff.mpr (Real.exp_pos X)
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  have hDpos : 0 < D := (Real.exp_pos (Real.exp X)).trans_le hD
  have hlogD : Real.exp X ≤ Real.log D :=
    (Real.le_log_iff_exp_le hDpos).2 hD
  have hlogD1 : 1 ≤ Real.log D :=
    (Real.one_le_exp hXpos.le).trans hlogD
  have hpow1 : 1 ≤ (Real.log D) ^ (1 / d) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hlogD1
        (by positivity : 0 ≤ 1 / d)
  have hlog27D : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
  have hinner : Real.exp X ≤ Real.log (27 * D) := by
    rw [hlog27D]
    have hlog27 : 0 ≤ Real.log (27 : ℝ) := (Real.log_pos (by norm_num)).le
    linarith
  have hll : X ≤ Real.log (Real.log (27 * D)) := by
    rw [← Real.log_exp X]
    exact Real.log_le_log (Real.exp_pos X) hinner
  unfold sourceSigma
  have hll0 : 0 ≤ Real.log (Real.log (27 * D)) := hXpos.le.trans hll
  calc
    L ≤ X := hLX
    _ ≤ Real.log (Real.log (27 * D)) := hll
    _ ≤ (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hpow1 hll0
private lemma one_le_fixed_perturbation
    {cutoff exponent point : ℝ}
    (hlog : 0 ≤ Real.log cutoff) (hpoint : 0 ≤ point) :
    1 ≤ perturbation cutoff exponent 0 point := by
  unfold perturbation
  simp only [add_zero]
  apply Real.one_le_rpow
  · exact le_add_of_nonneg_right
      (div_nonneg (Real.rpow_nonneg hpoint _) hlog)
  · exact hpoint
theorem fixedCompactPerturbationContract
    {d M : ℝ} (_hd : 0 ≤ d) (hM : 4 ≤ M) :
    FixedCompactPerturbationContract d M := by
  have htpos : 0 < M + 2 := by linarith
  have hev : ∀ᶠ D : ℝ in atTop, perturbation D d 0 (M + 2) < 2 :=
    (tendsto_order.1 (tendsto_fixed_perturbation d (M + 2))).2 2 (by norm_num)
  obtain ⟨D₁, hD₁⟩ := (eventually_atTop.1 hev)
  let D₀ : ℝ := max 2 D₁
  refine ⟨D₀, by dsimp [D₀]; linarith [le_max_left (2 : ℝ) D₁], ?_⟩
  intro D hD sign s hs hsM
  have hD₁D : D₁ ≤ D := (le_max_right (2 : ℝ) D₁).trans hD
  have hD1 : 1 < D := by dsimp [D₀] at hD; linarith [le_max_left (2 : ℝ) D₁]
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hPs : 1 ≤ perturbation D d 0 s :=
    one_le_fixed_perturbation hlog.le hspos.le
  calc
    perturbation D d 0 (M + 2) ≤ 2 := (hD₁ D hD₁D).le
    _ ≤ 2 * perturbation D d 0 s := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hPs (by norm_num : (0 : ℝ) ≤ 2)
theorem lemma133WeightedHeadContract_corrected
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d Δ M : ℝ} (hd : 0 ≤ d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hM : 4 ≤ M) :
    Lemma133WeightedHeadContract H d Δ (1 - Δ) M := by
  let gap : ℝ := 1 - Δ
  let θ : ℝ := gap / 2
  let a : ℝ := (1 - 1 / (M + 2)) ^ θ
  let R : ℝ := 1 - gap / (4 * M)
  have hgap0 : 0 < gap := by dsimp [gap]; linarith
  have hgap1 : gap < 1 := by dsimp [gap]; linarith
  have ha0 : 0 < a := by
    dsimp [a, θ]
    apply Real.rpow_pos_of_pos
    have hMp2 : 0 < M + 2 := by linarith
    exact sub_pos.mpr ((div_lt_one hMp2).mpr (by linarith))
  have haR : a < R := by
    simpa [a, θ, R, gap] using h2Sieve_fixed_gap_rpow_margin hgap0 hgap1 hM
  have hR0 : 0 < R := ha0.trans haR
  let q : ℝ := (R + a) / (2 * a)
  let k : ℝ := (R + a) / (2 * R)
  have hq1 : 1 < q := by dsimp [q]; rw [lt_div_iff₀ (mul_pos (by norm_num) ha0)]; nlinarith
  have hk1 : k < 1 := by dsimp [k]; rw [div_lt_one (mul_pos (by norm_num) hR0)]; nlinarith
  have hqa : q * a = (R + a) / 2 := by dsimp [q]; field_simp [ne_of_gt ha0]
  have hkR : k * R = (R + a) / 2 := by dsimp [k]; field_simp [ne_of_gt hR0]
  have hpertEv : ∀ᶠ D : ℝ in atTop, perturbation D d 0 (M + 2) < q :=
    (tendsto_order.1 (tendsto_fixed_perturbation d (M + 2))).2 q hq1
  obtain ⟨Dp, hDpEv⟩ := eventually_atTop.1 hpertEv
  have hweightEv : ∀ᶠ σ : ℝ in atTop, k < (1 - 1 / σ) ^ gap :=
    (tendsto_order.1 (tendsto_source_weight gap)).1 k hk1
  obtain ⟨S, hSEv⟩ := eventually_atTop.1 hweightEv
  obtain ⟨Ds, hDs1, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d S hd
  let D₀ : ℝ := max (max 2 Dp) Ds
  have hD₀1 : 1 < D₀ := by
    dsimp [D₀]
    have htwo : (2 : ℝ) ≤ max 2 Dp := le_max_left _ _
    have hinner : max 2 Dp ≤ max (max 2 Dp) Ds := le_max_left _ _
    linarith
  refine ⟨D₀, hD₀1, ?_⟩
  intro D hD sign s hs hsM
  have hDpD : Dp ≤ D :=
    (le_max_right (2 : ℝ) Dp).trans ((le_max_left (max 2 Dp) Ds).trans hD)
  have hDsD : Ds ≤ D := (le_max_right (max 2 Dp) Ds).trans hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ≤ D := (le_max_left (2 : ℝ) Dp).trans
      ((le_max_left (max 2 Dp) Ds).trans hD)
    linarith
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hσS : S ≤ sourceSigma D d := hsource D hDsD
  have hK : k < (1 - 1 / sourceSigma D d) ^ gap := hSEv _ hσS
  have hP : perturbation D d 0 (M + 2) < q := hDpEv D hDpD
  have hfactor : perturbation D d 0 (M + 2) * a <
      (1 - 1 / sourceSigma D d) ^ gap * R := by
    calc
      perturbation D d 0 (M + 2) * a < q * a :=
        mul_lt_mul_of_pos_right hP ha0
      _ = k * R := hqa.trans hkR.symm
      _ < (1 - 1 / sourceSigma D d) ^ gap * R :=
        mul_lt_mul_of_pos_right hK hR0
  have hspos : 0 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs <;> linarith
  have hPs : 1 ≤ perturbation D d 0 s :=
    one_le_fixed_perturbation hlog.le hspos.le
  have htail := lemma13_3_weightedTail_strict_closedRange hH sign
    (show 0 ≤ θ by dsimp [θ]; positivity) hs (show s ≤ M + 2 by linarith)
  have hqcont := continuousOn_qD_Icc_of_contract (d := d) hH sign.opposite hD1
    hs1 (σ := M + 2) (Δ := Δ)
  have htailcont : ContinuousOn (hatTailIntegrand H sign) (Icc s (M + 2)) := by
    apply continuousOn_id.mul
    exact (hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro t ht
        exact sub_pos.mpr (hs1.trans_le ht.1))
  have hratio : ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc s (M + 2)) :=
    (continuousOn_id.sub continuousOn_const).div continuousOn_id (by
      intro t ht
      exact ne_of_gt (hspos.trans_le ht.1))
  have hwcont : ContinuousOn
      (fun t : ℝ => ((t - 1) / t) ^ θ * hatTailIntegrand H sign t)
      (Icc s (M + 2)) := by
    apply (hratio.rpow continuousOn_const _).mul htailcont
    intro t ht
    left
    exact ne_of_gt (div_pos (sub_pos.mpr (hs1.trans_le ht.1)) (hspos.trans_le ht.1))
  let K : ℝ := (1 - 1 / sourceSigma D d) ^ gap
  let C : ℝ := K * R * perturbation D d 0 s
  have hk0 : 0 < k := by
    dsimp [k]
    positivity
  have hKpos : 0 < K := by simpa [K] using hk0.trans hK
  have hK0 : 0 ≤ K := hKpos.le
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos hKpos hR0)
      (lt_of_lt_of_le zero_lt_one hPs)
  have hpoint : ∀ t ∈ Icc s (M + 2),
      qD H sign.opposite D d Δ t ≤
        C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have htm0 : 0 < t - 1 := sub_pos.mpr ht1
    have htM : t ≤ M + 2 := ht.2
    have htd : t ^ d ≤ (M + 2) ^ d :=
      Real.rpow_le_rpow ht0.le htM hd
    have hbase : 1 + t ^ d / Real.log D ≤ 1 + (M + 2) ^ d / Real.log D := by
      exact add_le_add le_rfl (div_le_div_of_nonneg_right htd hlog.le)
    have hbase0 : 1 ≤ 1 + t ^ d / Real.log D := by
      have : 0 ≤ t ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
      linarith
    have hbaseM0 : 0 ≤ 1 + (M + 2) ^ d / Real.log D := by
      have : 0 ≤ (M + 2) ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ M + 2) _) hlog.le
      linarith
    have houter : (1 + t ^ d / Real.log D) ^ (t - 1) ≤
        perturbation D d 0 (M + 2) := by
      calc
        (1 + t ^ d / Real.log D) ^ (t - 1) ≤
            (1 + (M + 2) ^ d / Real.log D) ^ (t - 1) :=
          Real.rpow_le_rpow (zero_le_one.trans hbase0) hbase (by linarith)
        _ ≤ (1 + (M + 2) ^ d / Real.log D) ^ (M + 2) :=
          Real.rpow_le_rpow_of_exponent_le (hbase0.trans hbase) (by linarith)
        _ = perturbation D d 0 (M + 2) := by simp [perturbation]
    let b : ℝ := (t - 1) / t
    have hb0 : 0 < b := div_pos htm0 ht0
    have hbM : b ≤ 1 - 1 / (M + 2) := by
      dsimp [b]
      calc
        (t - 1) / t = 1 - 1 / t := by field_simp [ne_of_gt ht0]
        _ ≤ 1 - 1 / (M + 2) := by
          gcongr
    have hbpow : b ^ θ ≤ a := by
      dsimp [a]
      exact Real.rpow_le_rpow hb0.le hbM (by dsimp [θ]; positivity)
    have hsmall : (1 + t ^ d / Real.log D) ^ (t - 1) * b ^ θ ≤
        perturbation D d 0 (M + 2) * a :=
      mul_le_mul houter hbpow (Real.rpow_nonneg hb0.le _) (by
        rw [perturbation]
        simpa only [add_zero] using Real.rpow_nonneg hbaseM0 (M + 2))
    have hbudget : perturbation D d 0 (M + 2) * a < C := by
      dsimp [C]
      calc
        perturbation D d 0 (M + 2) * a < K * R := by simpa [K] using hfactor
        _ = K * R * 1 := by ring
        _ ≤ K * R * perturbation D d 0 s :=
          mul_le_mul_of_nonneg_left hPs (mul_nonneg hK0 hR0.le)
    have htail0 : 0 ≤ hatTailIntegrand H sign t :=
      (mul_pos ht0 (hH.positive sign.opposite (t - 1) htm0)).le
    have hfac :
        (1 + t ^ d / Real.log D) ^ (t - 1) * b ^ gap ≤ C * b ^ θ := by
      have hsplit : b ^ gap = b ^ θ * b ^ θ := by
        rw [← Real.rpow_add hb0]
        congr 1
        dsimp [θ]
        ring
      rw [hsplit]
      calc
        (1 + t ^ d / Real.log D) ^ (t - 1) * (b ^ θ * b ^ θ) =
            ((1 + t ^ d / Real.log D) ^ (t - 1) * b ^ θ) * b ^ θ := by ring
        _ ≤ (perturbation D d 0 (M + 2) * a) * b ^ θ :=
          mul_le_mul_of_nonneg_right hsmall (Real.rpow_nonneg hb0.le _)
        _ ≤ C * b ^ θ :=
          mul_le_mul_of_nonneg_right hbudget.le (Real.rpow_nonneg hb0.le _)
    calc
      qD H sign.opposite D d Δ t =
          ((1 + t ^ d / Real.log D) ^ (t - 1) * b ^ gap) *
            hatTailIntegrand H sign t := by
        simp only [qD, Section13HatLayers.kappaHat]
        norm_num [Real.rpow_one]
        dsimp [b, gap, hatTailIntegrand]
        rw [show t / (t - 1) = ((t - 1) / t)⁻¹ by rw [inv_div],
          Real.inv_rpow (div_pos htm0 ht0).le, ← Real.rpow_neg (div_pos htm0 ht0).le]
        rw [show 1 - Δ = 1 + (-Δ) by ring,
          Real.rpow_add (div_pos htm0 ht0), Real.rpow_one]
        field_simp [ne_of_gt ht0, ne_of_gt htm0]
      _ ≤ (C * b ^ θ) * hatTailIntegrand H sign t :=
        mul_le_mul_of_nonneg_right hfac htail0
      _ = C * (b ^ θ * hatTailIntegrand H sign t) := by ring
  have hmono : (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
      ∫ t in s..M + 2, C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) :=
    intervalIntegral.integral_mono_on (by linarith)
      (hqcont.intervalIntegrable_of_Icc (by linarith))
      ((continuousOn_const.mul hwcont).intervalIntegrable_of_Icc (by linarith)) hpoint
  apply le_of_lt
  calc
    (∫ t in s..M + 2, qD H sign.opposite D d Δ t) ≤
        ∫ t in s..M + 2, C * (((t - 1) / t) ^ θ * hatTailIntegrand H sign t) := hmono
    _ = C * (∫ t in s..M + 2,
        ((t - 1) / t) ^ θ * hatTailIntegrand H sign t) :=
      by rw [intervalIntegral.integral_const_mul]
    _ < C * weightedHat H sign s := mul_lt_mul_of_pos_left htail hCpos
    _ = (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
        (1 - (1 - Δ) / (4 * M)) * lambda H sign D d 0 s := by
      rw [lambda_eq_perturb_mul_weightedHat]
      dsimp [C, K, R, gap]
      simp only [perturbation, add_zero]
      ring
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext
def SourceCutoffLogDomination
    (K A d M : ℝ) : Prop :=
  0 < d ∧ 1 < M ∧
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    M ≤ sourceSigma D d ∧ ∀ t : ℝ, M ≤ t → t ≤ sourceSigma D d →
      2 * (d + 1) * K ^ 2 * A *
          max 1 (Real.log (1 + t ^ d / Real.log D)) ≤
        Real.log (Real.exp 1 * t)
private lemma source_bridge_K_opposite_rfl
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) :
    (section13_bridgeAtThree hH sign.opposite).K =
      (section13_bridgeAtThree hH sign).K := rfl
theorem exists_sourceCutoffLogDomination
    {K A d : ℝ} (hd : 0 < d) (hK : 1 ≤ K) (hA : 1 ≤ A) :
    ∃ M : ℝ, SourceCutoffLogDomination K A d M := by
  let C := 2 * (d + 1) * K ^ 2 * A
  have hC : 0 < C := by dsimp [C]; positivity
  let e := min (d / 2) (1 / (4 * C))
  have he : 0 < e := lt_min (by positivity) (by positivity)
  have hed : e < d := (min_le_left _ _).trans_lt (by linarith)
  have heC : C * e ≤ 1 / 4 := by
    calc
      C * e ≤ C * (1 / (4 * C)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
      _ = 1 / 4 := by field_simp
  let q := d - e
  have hq : 0 < q := sub_pos.mpr hed
  let r := 1 / q - 1 / d
  have hr : 0 < r := by
    dsimp [r]
    exact sub_pos.mpr (one_div_lt_one_div_of_lt hq (by dsimp [q]; linarith))
  let X := max 2 (max (Real.log 27) ((4 / r) ^ (1 / (r / 2))))
  let M := Real.exp (4 * C + 1)
  have hM : 1 < M := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨D₁, hD₁, hlower⟩ := exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨M, hd, hM, max D₁ (Real.exp X), hD₁.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  refine ⟨hlower D ((le_max_left _ _).trans hD), ?_⟩
  have hDX : Real.exp X ≤ D := (le_max_right _ _).trans hD
  have hDpos : 0 < D := (Real.exp_pos X).trans_le hDX
  have hX : X ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).mpr hDX
  let x := Real.log D
  have hx2 : 2 ≤ x := (le_max_left _ _).trans hX
  have hx : 0 < x := by linarith
  have hx27 : Real.log 27 ≤ x :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  have hxroot : (4 / r) ^ (1 / (r / 2)) ≤ x :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hxpow : 4 / r ≤ x ^ (r / 2) := by
    apply (Real.rpow_inv_le_iff_of_pos (by positivity) hx.le (by positivity)).mp
    simpa only [one_div] using hxroot
  have hlog : 2 * Real.log x ≤ x ^ r := by
    calc
      2 * Real.log x ≤ 2 * (x ^ (r / 2) / (r / 2)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hx.le (by positivity)) (by norm_num)
      _ = (4 / r) * x ^ (r / 2) := by ring
      _ ≤ x ^ (r / 2) * x ^ (r / 2) :=
        mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hx.le _)
      _ = x ^ r := by rw [← Real.rpow_add hx]; congr 1; ring
  have hinner : Real.log (27 * D) = Real.log 27 + x :=
    Real.log_mul (by norm_num) hDpos.ne'
  have hinnerpos : 0 < Real.log (27 * D) := by
    rw [hinner]
    exact add_pos (Real.log_pos (by norm_num)) hx
  have hll : Real.log (Real.log (27 * D)) ≤ x ^ r := by
    calc
      Real.log (Real.log (27 * D)) ≤ Real.log (2 * x) :=
        Real.log_le_log hinnerpos (by rw [hinner]; linarith)
      _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx.ne'
      _ ≤ 2 * Real.log x := by
        have := Real.log_le_log (by norm_num : (0:ℝ) < 2) hx2
        linarith
      _ ≤ x ^ r := hlog
  have hsigma : sourceSigma D d ≤ x ^ (1 / q) := by
    calc
      sourceSigma D d ≤ x ^ (1 / d) * x ^ r := by
        simpa only [sourceSigma] using
          mul_le_mul_of_nonneg_left hll (Real.rpow_nonneg hx.le _)
      _ = x ^ (1 / q) := by
        rw [← Real.rpow_add hx]
        congr 1
        dsimp [r]
        ring
  intro t ht hts
  have ht1 : 1 < t := hM.trans_le ht
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hlt : 4 * C + 1 ≤ Real.log t := (Real.le_log_iff_exp_le ht0).mpr ht
  have hlogt : 0 ≤ Real.log t := (Real.log_pos ht1).le
  have htpow : t ^ q ≤ x := by
    have := Real.rpow_le_rpow ht0.le (hts.trans hsigma) hq.le
    simpa only [← Real.rpow_mul hx.le, one_div_mul_cancel hq.ne', Real.rpow_one] using this
  have hratio : t ^ d / Real.log D ≤ t ^ e := by
    apply (div_le_iff₀ hx).mpr
    calc
      t ^ d = t ^ e * t ^ q := by
        rw [← Real.rpow_add ht0]
        congr 1
        dsimp [q]
        ring
      _ ≤ t ^ e * x := mul_le_mul_of_nonneg_left htpow (Real.rpow_nonneg ht0.le _)
  have hte : 1 ≤ t ^ e := Real.one_le_rpow ht1.le he.le
  have hlogratio : Real.log (1 + t ^ d / Real.log D) ≤ Real.log 2 + e * Real.log t := by
    calc
      Real.log (1 + t ^ d / Real.log D) ≤ Real.log (2 * t ^ e) :=
        Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + e * Real.log t := by
        rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos ht0 e).ne', Real.log_rpow ht0]
  have hC1 : C ≤ Real.log t := by linarith only [hlt, hC]
  have hClog : C * Real.log (1 + t ^ d / Real.log D) ≤ Real.log t := by
    have hce := mul_le_mul_of_nonneg_right heC hlogt
    have hcb := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)) hC.le
    have hmain := mul_le_mul_of_nonneg_left hlogratio hC.le
    linarith only [hce, hcb, hmain, hlt, hlogt]
  change C * max 1 (Real.log (1 + t ^ d / Real.log D)) ≤ _
  rw [mul_max_of_nonneg _ _ hC.le, mul_one]
  have hmax := max_le hC1 hClog
  rw [Real.log_mul (Real.exp_ne_zero 1) ht0.ne', Real.log_exp]
  exact hmax.trans (le_add_of_nonneg_left zero_le_one)
theorem proposition131MovingDelayedCurrentRatioOnSource_mono
    {H : Section13HatLayers} (sign : ErrorSign) {d M₀ M : ℝ} (hd : 0 < d)
    (hM : M₀ ≤ M)
    (hratio : Proposition131MovingDelayedCurrentRatioOnSource H sign d M₀) :
    Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  rcases hratio with ⟨hd', hM₀1, D₀, hD₀, hratio⟩
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  refine ⟨hd', lt_of_lt_of_le hM₀1 hM, max D₀ Ds, hD₀.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD₀D : D₀ ≤ D := (le_max_left D₀ Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right D₀ Ds).trans hD
  rcases hratio D hD₀D with ⟨hM₀σ, hratioD⟩
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  exact hratioD t (hM.trans hMt) htσ
theorem exists_ratioOnSource_of_cutoffMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (sign : ErrorSign) {d : ℝ} (hd : 0 < d)
    (majorant : CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  let B := section13_bridgeAtThree hH sign
  let Bopp := section13_bridgeAtThree hH sign.opposite
  obtain ⟨Mlog, hlog⟩ :=
    exists_sourceCutoffLogDomination hd B.one_le_K majorant.one_le_A
  rcases hlog with ⟨_, hMlog, Dlog, hDlog, hlogD⟩
  let M : ℝ := max majorant.cutoff Mlog
  obtain ⟨Ds, hDs, hsource⟩ :=
    exists_sourceSigma_fixed_lower_threshold d M hd.le
  let D₀ : ℝ := max Dlog Ds
  have hM1 : 1 < M := lt_of_lt_of_le hMlog (le_max_right _ _)
  refine ⟨M, hd, hM1, D₀, hDlog.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlogD : Dlog ≤ D := (le_max_left Dlog Ds).trans hD
  have hDsD : Ds ≤ D := (le_max_right Dlog Ds).trans hD
  refine ⟨hsource D hDsD, ?_⟩
  intro t hMt htσ
  rcases hlogD D hDlogD with ⟨_, hlogt⟩
  have hcut : majorant.cutoff ≤ t := (le_max_left _ _).trans hMt
  have hMlogt : Mlog ≤ t := (le_max_right _ _).trans hMt
  have ht3 : 3 ≤ t := by
    linarith [majorant.four_le_cutoff, hcut]
  have htm13 : 3 ≤ t - 1 := by
    nlinarith [majorant.four_le_cutoff, hcut]
  have ht0 : 0 < t := by linarith
  have hloget : 0 < Real.log (Real.exp 1 * t) := by
    have ht1 : 1 ≤ t := by linarith
    have htne : t ≠ 0 := ne_of_gt ht0
    rw [Real.log_mul (Real.exp_ne_zero 1) htne, Real.log_exp]
    linarith [Real.log_nonneg ht1]
  have hTopp0 : 0 ≤ H.T sign.opposite (t - 1) := by
    exact (hH.toSection13HatContract.positive sign.opposite (t - 1) (by linarith)).le
  have hratioT :
      H.T sign t ≤
        (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
          H.T sign.opposite (t - 1) := by
    calc
      H.T sign t ≤ B.K * B.Qhat t := B.hat_le t ht3
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) * B.Qhat (t - 1)) := by
              exact mul_le_mul_of_nonneg_left
                (section10_unitShift_after_cutoff B.dde majorant hcut)
                (zero_le_one.trans B.one_le_K)
      _ ≤ B.K *
            (majorant.A / (t * Real.log (Real.exp 1 * t)) *
              (Bopp.K * H.T sign.opposite (t - 1))) := by
              apply mul_le_mul_of_nonneg_left
              exact mul_le_mul_of_nonneg_left
                (Bopp.Q_le (t - 1) htm13)
                (div_nonneg (zero_le_one.trans majorant.one_le_A)
                  (mul_nonneg ht0.le hloget.le))
              exact zero_le_one.trans B.one_le_K
      _ =
          (B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t)) *
            H.T sign.opposite (t - 1) := by
              rw [source_bridge_K_opposite_rfl hH sign]
              ring
  have hWbound :
      weightedHat H sign t ≤
        ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
          (t * H.T sign.opposite (t - 1)) := by
    calc
      weightedHat H sign t =
          t ^ 2 * H.T sign t := by rfl
      _ ≤ t ^ 2 *
            (((B.K ^ 2 * majorant.A) / (t * Real.log (Real.exp 1 * t))) *
              H.T sign.opposite (t - 1)) := by
              exact mul_le_mul_of_nonneg_left hratioT (sq_nonneg t)
      _ =
          ((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
            (t * H.T sign.opposite (t - 1)) := by
              field_simp [ne_of_gt ht0, ne_of_gt hloget]
  have hcoef0 :
      0 ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
    have : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) := by
      linarith [le_max_left (1 : ℝ) (Real.log (1 + t ^ d / Real.log D))]
    nlinarith
  have hlogcoef :
      (2 * (d + 1) * B.K ^ 2 * majorant.A *
          max 1 (Real.log (1 + t ^ d / Real.log D))) /
        Real.log (Real.exp 1 * t) ≤ 1 := by
    apply (div_le_iff₀ hloget).2
    simpa using hlogt t hMlogt htσ
  calc
    2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t
        ≤
          2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
            (((B.K ^ 2 * majorant.A) / Real.log (Real.exp 1 * t)) *
              (t * H.T sign.opposite (t - 1))) := by
                exact mul_le_mul_of_nonneg_left hWbound hcoef0
    _ =
        (((2 * (d + 1) * B.K ^ 2 * majorant.A *
              max 1 (Real.log (1 + t ^ d / Real.log D))) /
            Real.log (Real.exp 1 * t))) *
          (t * H.T sign.opposite (t - 1)) := by ring
    _ ≤ 1 * (t * H.T sign.opposite (t - 1)) := by
      exact mul_le_mul_of_nonneg_right hlogcoef (mul_nonneg ht0.le hTopp0)
    _ = t * H.T sign.opposite (t - 1) := by ring
theorem exists_common_ratioOnSource_of_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (majorant : ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ M : ℝ, 1 < M ∧ ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
  obtain ⟨Mplus, hplus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.plus hd (majorant ErrorSign.plus)
  obtain ⟨Mminus, hminus⟩ :=
    exists_ratioOnSource_of_cutoffMajorant hH ErrorSign.minus hd (majorant ErrorSign.minus)
  let M : ℝ := max Mplus Mminus
  have hM1 : 1 < M := by
    rcases hplus with ⟨_, hplus1, _⟩
    exact lt_of_lt_of_le hplus1 (le_max_left _ _)
  refine ⟨M, hM1, ?_⟩
  intro sign
  cases sign with
  | plus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.plus hd
        (le_max_left _ _) hplus
  | minus =>
      exact proposition131MovingDelayedCurrentRatioOnSource_mono ErrorSign.minus hd
        (le_max_right _ _) hminus
private noncomputable def lambdaNegDerivStrict
    (H : Section13HatLayers) (sign : ErrorSign) (D d t : ℝ) : ℝ :=
  perturbation D d 0 t *
    (t * H.T sign.opposite (t - 1) -
      weightedHat H sign t * perturbationSlope D d 0 t)
private lemma hasDerivAt_lambdaNegStrict
    {H : Section13HatLayers} {β D d t : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht0 : 0 < t)
    (ht : β + sign.epsilon < t) :
    HasDerivAt (-lambda H sign D d 0)
      (lambdaNegDerivStrict H sign D d t) t := by
  have h := (hasDerivAt_lambda_of_contract (d := d) hH sign hlog
    (show 0 < t + 0 by linarith) ht).neg
  have heq : lambdaNegDerivStrict H sign D d t =
      -(perturbation D d 0 t *
        (weightedHat H sign t * perturbationSlope D d 0 t -
          t * H.T sign.opposite (t - 1))) := by
    unfold lambdaNegDerivStrict
    ring
  rw [heq]
  simpa only [Pi.neg_apply, perturbationSlope] using h
private lemma qD_eq_dde_mainStrict
    {H : Section13HatLayers} {D d Δ t : ℝ} (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t) :
    qD H sign.opposite D d Δ t =
      (perturbation D d 0 t * (t * H.T sign.opposite (t - 1)) /
          (1 + t ^ d / Real.log D)) *
        ((t - 1) / t) ^ (1 - Δ) := by
  exact qD_eq_dde_main sign hlog ht
private lemma qD_le_lambdaNegDeriv_mul_weightStrict
    {H : Section13HatLayers} {β D d Δ t : ℝ}
    (_hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ht : 1 < t)
    (hasymp : weightedHat H sign t * perturbationSlope D d 0 t ≤
      t * H.T sign.opposite (t - 1) *
        ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D))) :
    qD H sign.opposite D d Δ t ≤
      lambdaNegDerivStrict H sign D d t * ((t - 1) / t) ^ (1 - Δ) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  let z : ℝ := t ^ d / Real.log D
  have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
  have hb : 0 < 1 + z := by linarith
  have hmain : t * H.T sign.opposite (t - 1) / (1 + z) ≤
      t * H.T sign.opposite (t - 1) -
        weightedHat H sign t * perturbationSlope D d 0 t := by
    dsimp [z] at hasymp ⊢
    calc
      t * H.T sign.opposite (t - 1) / (1 + t ^ d / Real.log D) =
          t * H.T sign.opposite (t - 1) -
            t * H.T sign.opposite (t - 1) *
              ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
            field_simp [hb.ne']
            ring
      _ ≤ t * H.T sign.opposite (t - 1) -
            weightedHat H sign t * perturbationSlope D d 0 t := by
              exact sub_le_sub_left hasymp _
  have hp0 : 0 ≤ perturbation D d 0 t := by
    rw [perturbation]
    simpa [z] using Real.rpow_nonneg hb.le t
  have hw0 : 0 ≤ ((t - 1) / t) ^ (1 - Δ) :=
    Real.rpow_nonneg (div_pos (sub_pos.mpr ht) ht0).le _
  rw [qD_eq_dde_mainStrict sign hlog ht]
  dsimp [lambdaNegDerivStrict]
  apply mul_le_mul_of_nonneg_right _ hw0
  convert mul_le_mul_of_nonneg_left hmain hp0 using 1; ring
private lemma continuousOn_lambdaNegDerivStrict
    {H : Section13HatLayers} {β D d a b : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hlog : 0 < Real.log D) (ha : β + sign.epsilon < a) :
    ContinuousOn (lambdaNegDerivStrict H sign D d) (Icc a b) := by
  have heps : 0 ≤ sign.epsilon := by
    cases sign <;> simp [ErrorSign.epsilon]
  have ha0 : 0 < a := by linarith [hH.beta_gt_one]
  have hp : ContinuousOn (perturbation D d 0) (Icc a b) := by
    intro t ht
    exact (hasDerivAt_perturbation (d := d) hlog
      (by simpa using ha0.trans_le ht.1)).continuousAt.continuousWithinAt
  have hT : ContinuousOn (fun t => t * H.T sign.opposite (t - 1)) (Icc a b) :=
    continuousOn_id.mul ((hH.continuous sign.opposite).comp
      (continuousOn_id.sub continuousOn_const) (by
        intro t ht
        have : 1 < t := by linarith [hH.beta_gt_one, heps, ha, ht.1]
        exact sub_pos.mpr this))
  have hw : ContinuousOn (weightedHat H sign) (Icc a b) :=
    (continuousOn_id.pow 2).mul ((hH.continuous sign).mono (by
      intro t ht
      exact ha0.trans_le ht.1))
  have hs : ContinuousOn (perturbationSlope D d 0) (Icc a b) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have hden : 0 < 1 + (t + 0) ^ d / Real.log D := by
      have : 0 ≤ (t + 0) ^ d / Real.log D :=
        div_nonneg (by simpa [add_zero] using Real.rpow_nonneg (ha0.trans_le ht.1).le d) hlog.le
      linarith
    unfold perturbationSlope
    fun_prop (disch := aesop)
  exact hp.mul (hT.sub (hw.mul hs))
private lemma continuousOn_qD_tailStrict
    {H : Section13HatLayers} {β D d Δ s σ : ℝ}
    (hH : Section13HatContract H β) (sign : ErrorSign)
    (hD : 1 < D) (hs : 1 < s) :
    ContinuousOn (qD H sign D d Δ) (Icc s σ) := by
  exact continuousOn_qD_Icc_of_contract hH sign hD hs
theorem eventually_movingSigma_large_s_differential_tail_onSource_strict
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {d Δ M : ℝ}
    (hM : 4 ≤ M) (hΔ : Δ < 1)
    (hcert : MovingDDEAsymptoticCertificateOnSource H sign d M) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      M ≤ sourceSigma D d ∧
      ∀ s : ℝ, M ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
  rcases hcert with ⟨D₀, hD₀, hcert⟩
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD
  rcases hcert D hD with ⟨hMσ, hlo, hhi⟩
  refine ⟨hMσ, ?_⟩
  intro s hs hssigma
  let σ := sourceSigma D d
  have hD1 : 1 < D := hD₀.trans_le hD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hs2 : 2 < s := by linarith
  have hs0 : 0 < s := by linarith
  have hσ2 : 2 < σ := hs2.trans_le hssigma
  have hσ0 : 0 < σ := by linarith
  let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
  have hc0 : 0 < c := by
    apply Real.rpow_pos_of_pos
    exact sub_pos.mpr ((div_lt_one hσ0).mpr (by linarith : 1 < σ))
  have hp : 0 < 1 - Δ := sub_pos.mpr hΔ
  have hweight : ∀ t ∈ Icc s σ,
      ((t - 1) / t) ^ (1 - Δ) ≤ c := by
    intro t ht
    have ht0 : 0 < t := hs0.trans_le ht.1
    have ht1 : 1 < t := by linarith [hs2, ht.1]
    have hb0 : 0 ≤ (t - 1) / t := (div_pos (sub_pos.mpr ht1) ht0).le
    have hinv : 1 / σ ≤ 1 / t := one_div_le_one_div_of_le ht0 ht.2
    have hbase : (t - 1) / t ≤ 1 - 1 / σ := by
      calc
        (t - 1) / t = 1 - 1 / t := by field_simp [ne_of_gt ht0]
        _ ≤ 1 - 1 / σ := sub_le_sub_left hinv 1
    dsimp [c]
    exact Real.rpow_le_rpow hb0 hbase hp.le
  have hasymp : ∀ t ∈ Icc s σ,
      weightedHat H sign t * perturbationSlope D d 0 t ≤
        t * H.T sign.opposite (t - 1) *
          ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := by
    intro t ht
    by_cases hr : t ≤ (Real.log D) ^ (1 / d)
    · exact hlo t (hs.trans ht.1) hr ht.2
    · exact hhi t (lt_of_not_ge hr) ht.2
  have hpoint : ∀ t ∈ Icc s σ,
      qD H sign.opposite D d Δ t ≤
        c * lambdaNegDerivStrict H sign D d t := by
    intro t ht
    have ht1 : 1 < t := by linarith [hs2, ht.1]
    have hd0 :=
      qD_le_lambdaNegDeriv_mul_weightStrict (Δ := Δ) hH sign hlog ht1 (hasymp t ht)
    have hneg0 : 0 ≤ lambdaNegDerivStrict H sign D d t := by
      have hp0 : 0 ≤ perturbation D d 0 t := by
        rw [perturbation]
        apply Real.rpow_nonneg
        have : 0 ≤ t ^ d / Real.log D :=
          div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
        have : 0 ≤ (t + 0) ^ d / Real.log D := by simpa using this
        linarith
      unfold lambdaNegDerivStrict
      apply mul_nonneg hp0
      have hzfrac : (t ^ d / Real.log D) / (1 + t ^ d / Real.log D) ≤ 1 := by
        apply (div_le_one (by
          have : 0 ≤ t ^ d / Real.log D :=
            div_nonneg (Real.rpow_nonneg (by linarith) _) hlog.le
          linarith)).2
        linarith
      have hmain0 : 0 ≤ t * H.T sign.opposite (t - 1) :=
        (mul_pos (by linarith)
          (hH.positive sign.opposite (t - 1) (by linarith))).le
      rw [sub_nonneg]
      calc
        weightedHat H sign t * perturbationSlope D d 0 t ≤
            t * H.T sign.opposite (t - 1) *
              ((t ^ d / Real.log D) / (1 + t ^ d / Real.log D)) := hasymp t ht
        _ ≤ t * H.T sign.opposite (t - 1) := by
          exact mul_le_of_le_one_right hmain0 hzfrac
    exact hd0.trans (by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_left (hweight t ht) hneg0)
  have hqcont : ContinuousOn (qD H sign.opposite D d Δ) (Icc s σ) :=
    continuousOn_qD_tailStrict hH sign.opposite hD1 (by linarith)
  have hdcont : ContinuousOn (lambdaNegDerivStrict H sign D d) (Icc s σ) :=
    continuousOn_lambdaNegDerivStrict (a := s) (b := σ) hH sign hlog (by
      cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2])
  have hmono : (∫ t in s..σ, qD H sign.opposite D d Δ t) ≤
      ∫ t in s..σ, c * lambdaNegDerivStrict H sign D d t := by
    exact intervalIntegral.integral_mono_on hssigma
      (hqcont.intervalIntegrable_of_Icc hssigma)
      ((continuousOn_const.mul hdcont).intervalIntegrable_of_Icc hssigma) hpoint
  have hFTC : (∫ t in s..σ, lambdaNegDerivStrict H sign D d t) =
      lambda H sign D d 0 s - lambda H sign D d 0 σ := by
    have hderiv : ∀ t ∈ Ioo s σ,
        HasDerivAt (-lambda H sign D d 0)
          (lambdaNegDerivStrict H sign D d t) t := by
      intro t ht
      apply hasDerivAt_lambdaNegStrict hH sign hlog (by linarith [hs0, ht.1])
      cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2, ht.1]
    have hfcont : ContinuousOn (-lambda H sign D d 0) (Icc s σ) := by
      intro t ht
      exact (hasDerivAt_lambdaNegStrict hH sign hlog (by linarith [hs0, ht.1]) (by
        cases sign <;> simp [ErrorSign.epsilon] <;> linarith [hs2, ht.1])).continuousAt.continuousWithinAt
    have hraw := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hssigma
      hfcont hderiv (hdcont.intervalIntegrable_of_Icc hssigma)
    simpa [σ, lambda_eq_perturb_mul_weightedHat, perturbation, sub_eq_add_neg,
      add_comm] using hraw
  have hlamσ : 0 < lambda H sign D d 0 σ := by
    exact lambda_pos H sign hD1 (by norm_num) hσ0 (hH.positive sign σ hσ0)
  calc
    (∫ t in s..σ, qD H sign.opposite D d Δ t) ≤
        ∫ t in s..σ, c * lambdaNegDerivStrict H sign D d t := hmono
    _ = c * (lambda H sign D d 0 s - lambda H sign D d 0 σ) := by
      rw [intervalIntegral.integral_const_mul, hFTC]
    _ < c * lambda H sign D d 0 s := by
      nlinarith [hc0, hlamσ]
    _ = (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          lambda H sign D d 0 s := by
            rfl
private lemma qD_split_at_fixed_source_point
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {D d Δ M s : ℝ} (hD : 1 < D)
    (hs : 2 + sign.epsilon ≤ s) (hsM : s ≤ M)
    (hMσ : M + 2 ≤ sourceSigma D d) :
    (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) =
      (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
      (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) := by
  have hs1 : 1 < s := by
    cases sign <;> simp [ErrorSign.epsilon] at hs ⊢ <;> linarith
  have hcont : ContinuousOn (qD H sign.opposite D d Δ)
      (Icc s (sourceSigma D d)) :=
    continuousOn_qD_Icc_of_contract hH sign.opposite hD hs1
  have hintLeft :
      IntervalIntegrable (qD H sign.opposite D d Δ) volume s (M + 2) :=
    (hcont.mono (Icc_subset_Icc_right hMσ)).intervalIntegrable_of_Icc (by linarith)
  have hintRight :
      IntervalIntegrable (qD H sign.opposite D d Δ) volume (M + 2) (sourceSigma D d) :=
    (hcont.mono (Icc_subset_Icc_left (by linarith : s ≤ M + 2))).intervalIntegrable_of_Icc hMσ
  exact (intervalIntegral.integral_add_adjacent_intervals hintLeft hintRight).symm
private lemma claim146iii_margin_of_le
    {C gap M : ℝ} (hC : 0 ≤ C) (hgap : 0 < gap)
    (hM : claim146iiiFixedM C gap ≤ M) :
    4 ≤ M ∧ 2 * C / M ^ 2 < gap / (4 * M) := by
  have hM4 : 4 ≤ M := (le_max_left 4 (16 * C / gap + 1)).trans hM
  have hMpos : 0 < M := by linarith
  have hMlower : 16 * C / gap + 1 ≤ M := (le_max_right 4 (16 * C / gap + 1)).trans hM
  have hcross : 16 * C < gap * M := by
    have hscaled := mul_le_mul_of_nonneg_left hMlower hgap.le
    have hident : gap * (16 * C / gap + 1) = 16 * C + gap := by
      field_simp [ne_of_gt hgap]
    rw [hident] at hscaled
    linarith
  refine ⟨hM4, ?_⟩
  rw [div_lt_div_iff₀ (sq_pos_of_pos hMpos) (mul_pos (by norm_num) hMpos)]
  nlinarith [sq_nonneg M]
theorem moving_claim14_6_iii_of_source_contract_and_cutoffMajorants
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (majorant : ∀ sign,
      CutoffMajorant (section13_bridgeAtThree hH sign).Qhat) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (sign : ErrorSign) (s : ℝ),
        2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
  let hAsymp :=
    CutoffCorrectedRatio.section13HatAsymptoticContract_of_atThree_cutoff
      hH.toSection13HatContract (section13_bridgeAtThree hH) majorant
  let h131 :=
    section13HatAsymptoticContract_implies_proposition131TailDecay
      hH.toSection13HatContract hAsymp
  obtain ⟨C, hC, h131C⟩ := h131
  let gap : ℝ := 1 - Δ
  have hgap : 0 < gap := sub_pos.mpr hΔ1
  obtain ⟨Mratio, hMratio1, hratioBase⟩ :=
    exists_common_ratioOnSource_of_cutoffMajorants hH hd majorant
  let Mcore : ℝ := claim146iiiFixedM C gap
  let M : ℝ := max Mcore Mratio
  have hMMcore : Mcore ≤ M := le_max_left _ _
  have hMMratio : Mratio ≤ M := le_max_right _ _
  have hM4 : 4 ≤ M := (claim146iii_margin_of_le hC hgap hMMcore).1
  have hcoef : 2 * C / M ^ 2 < gap / (4 * M) :=
    (claim146iii_margin_of_le hC hgap hMMcore).2
  have hratio : ∀ sign, Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
    intro sign
    exact proposition131MovingDelayedCurrentRatioOnSource_mono sign hd hMMratio
      (hratioBase sign)
  obtain ⟨Dp, hDp, hpert⟩ :=
    fixedCompactPerturbationContract (d := d) (M := M) hd.le hM4
  obtain ⟨Dh, hDh, hhead⟩ :=
    lemma133WeightedHeadContract_corrected hH.toSection13HatContract
      (d := d) (Δ := Δ) (M := M) hd.le hΔ0 hΔ1 hM4
  obtain ⟨DtPlus, hDtPlus, htailPlus⟩ :=
    eventually_movingSigma_large_s_differential_tail_onSource_strict
      hH.toSection13HatContract ErrorSign.plus hM4 hΔ1
      (movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
        hH.toSection13HatContract ErrorSign.plus (hratio ErrorSign.plus))
  obtain ⟨DtMinus, hDtMinus, htailMinus⟩ :=
    eventually_movingSigma_large_s_differential_tail_onSource_strict
      hH.toSection13HatContract ErrorSign.minus hM4 hΔ1
      (movingDDEAsymptoticCertificateOnSource_of_proposition131_ratioOnSource
        hH.toSection13HatContract ErrorSign.minus (hratio ErrorSign.minus))
  obtain ⟨Dσ, hDσ, hsourceσ⟩ :=
    exists_sourceSigma_fixed_lower_threshold d (M + 2) hd.le
  let D₀ : ℝ := max Dp (max Dh (max DtPlus (max DtMinus Dσ)))
  refine ⟨D₀, hDp.trans_le (le_max_left _ _), ?_⟩
  intro D hD sign s hs hsσ
  have hDpD : Dp ≤ D := (le_max_left Dp _).trans hD
  have hDhD : Dh ≤ D :=
    (le_max_left Dh _).trans ((le_max_right Dp _).trans hD)
  have hDtPlusD : DtPlus ≤ D :=
    (le_max_left DtPlus _).trans ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD))
  have hDtMinusD : DtMinus ≤ D := by
    exact (le_max_left DtMinus Dσ).trans
      ((le_max_right DtPlus (max DtMinus Dσ)).trans
        ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD)))
  have hDσD : Dσ ≤ D := by
    exact (le_max_right DtMinus Dσ).trans
      ((le_max_right DtPlus (max DtMinus Dσ)).trans
        ((le_max_right Dh _).trans ((le_max_right Dp _).trans hD)))
  have hD1 : 1 < D := hDp.trans_le hDpD
  have hM2σ : M + 2 ≤ sourceSigma D d := hsourceσ D hDσD
  have hlarge :
      ∀ sign : ErrorSign, ∀ s : ℝ, M ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s := by
    intro sign s hsM hsσ'
    cases sign with
    | plus =>
        exact htailPlus D hDtPlusD |>.2 s hsM hsσ'
    | minus =>
        exact htailMinus D hDtMinusD |>.2 s hsM hsσ'
  by_cases hMs : M ≤ s
  · exact hlarge sign s hMs hsσ
  · have hsM : s ≤ M := (lt_of_not_ge hMs).le
    have hheadD := hhead D hDhD sign s hs hsM
    have hpertD := hpert D hDpD sign s hs hsM
    have hlambdaDecay :
        lambda H sign D d 0 (M + 2) ≤
          (2 * C / M ^ 2) * lambda H sign D d 0 s :=
      lambda_fixed_endpoint_decay sign hM4 hD1 hs
        (h131C sign M s hM4 hs hsM) hpertD hH.toSection13HatContract.positive
    have htailD := hlarge sign (M + 2) (by linarith) hM2σ
    have hsplitD :
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) =
          (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
          (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) :=
      qD_split_at_fixed_source_point (Δ := Δ) hH.toSection13HatContract
        sign hD1 hs hsM hM2σ
    let K : ℝ := (1 - 1 / sourceSigma D d) ^ (1 - Δ)
    let L : ℝ := lambda H sign D d 0 s
    have hKpos : 0 < K := by
      dsimp [K]
      apply Real.rpow_pos_of_pos
      have hσ1 : 1 < sourceSigma D d := by linarith [hM4, hM2σ]
      have hσ0 : 0 < sourceSigma D d := zero_lt_one.trans hσ1
      exact sub_pos.mpr ((div_lt_one hσ0).mpr hσ1)
    have hL : 0 < L := by
      dsimp [L]
      exact lambda_pos_of_source_range hH.toSection13HatContract sign hD1 hs
    have htailBound :
        (∫ t in M + 2..sourceSigma D d,
            qD H sign.opposite D d Δ t) <
          K * ((2 * C / M ^ 2) * L) := by
      exact htailD.trans_le (mul_le_mul_of_nonneg_left hlambdaDecay hKpos.le)
    rw [hsplitD]
    have hsum :
        K * (1 - gap / (4 * M)) * L +
            K * ((2 * C / M ^ 2) * L) < K * L := by
      have hcoefsum : 1 - gap / (4 * M) + 2 * C / M ^ 2 < 1 := by
        linarith
      calc
        K * (1 - gap / (4 * M)) * L + K * ((2 * C / M ^ 2) * L) =
            (K * L) * (1 - gap / (4 * M) + 2 * C / M ^ 2) := by ring
        _ < (K * L) * 1 := by
          exact mul_lt_mul_of_pos_left hcoefsum (mul_pos hKpos hL)
        _ = K * L := by ring
    change (∫ t in s..M + 2, qD H sign.opposite D d Δ t) +
        (∫ t in M + 2..sourceSigma D d, qD H sign.opposite D d Δ t) < K * L
    exact (add_lt_add_of_le_of_lt (by simpa [K, L, gap, mul_assoc] using hheadD)
      htailBound).trans hsum
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi
namespace Section13QhatMajorantClosure
noncomputable def section13QhatFirstCrossingData
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    FirstCrossingDDEApparatus (section13Qhat H) 3 where
  adjoint := section13AdjointPlus
  beta_ge_one := by norm_num
  continuous := (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
    intro s hs
    norm_num at hs ⊢
    linarith)
  positive := by
    intro s hs
    exact section13Qhat_pos hH.toSection13HatContract (by linarith)
  original_dde := by
    intro s hs
    exact section13Qhat_dde hH.toSection13HatContract hs
  adjoint_positive := by
    intro s hs
    dsimp [section13AdjointPlus]
    nlinarith [sq_nonneg (s - 1)]
  adjoint_dde := by
    intro s _hs
    exact section13AdjointPlus_dde s
  pairing_zero := by
    intro s hs
    have hz := section13Qhat_pairing_zero hH hs
    have heq := sub_eq_zero.mp hz
    simpa [section10SignedPairing, section13AdjointPlus] using heq
end Section13QhatMajorantClosure
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1053
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
noncomputable def phiMinus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s - c * s
noncomputable def psiMinus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiMinus ξ c s - Real.log (r (s + 1))
noncomputable def envelopeMinus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiMinus ξ c s)
@[simp]
lemma exp_neg_psiMinus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiMinus r ξ c t) =
      r (t + 1) * Real.exp (-phiMinus ξ c t) := by
  rw [psiMinus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl
theorem pairing_zero_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hs : β < s)
    (hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1)) :
    s * h.adjoint s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t) := by
  rw [h.pairing_zero s hs]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  change h.adjoint (t + 1) * R t =
    envelopeMinus R ξ c t * Real.exp (-psiMinus h.adjoint ξ c t)
  rw [exp_neg_psiMinus (hr t ht')]
  dsimp [envelopeMinus]
  have hexp : Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  symm
  calc
    R t * Real.exp (phiMinus ξ c t) *
        (h.adjoint (t + 1) * Real.exp (-phiMinus ξ c t)) =
      h.adjoint (t + 1) * R t *
        (Real.exp (phiMinus ξ c t) * Real.exp (-phiMinus ξ c t)) := by ring
    _ = h.adjoint (t + 1) * R t := by rw [hexp, mul_one]
end Section10Equation1053
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1053NonCircular
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
noncomputable def explicitKappaOneAdjointPlus (s : ℝ) : ℝ :=
  s ^ 2 - 2 * s + 1 / 2
lemma explicitKappaOneAdjointPlus_pos {s : ℝ} (hs : 2 ≤ s) :
    0 < explicitKappaOneAdjointPlus s := by
  dsimp [explicitKappaOneAdjointPlus]
  nlinarith [sq_nonneg (s - 1)]
noncomputable def kappaOneLogSlope (s : ℝ) : ℝ :=
  4 * s / (2 * s ^ 2 - 1)
lemma kappaOneLogSlope_hasDerivAt {s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt kappaOneLogSlope
      (-4 * (2 * s ^ 2 + 1) / (2 * s ^ 2 - 1) ^ 2) s := by
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hnum : HasDerivAt (fun u : ℝ => 4 * u) 4 s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul 4
  have hden' : HasDerivAt (fun u : ℝ => 2 * u ^ 2 - 1) (4 * s) s := by
    exact (((hasDerivAt_pow 2 s).const_mul 2).sub_const 1).congr_deriv (by norm_num; ring)
  have h := hnum.div hden' hden
  change HasDerivAt ((fun u : ℝ => 4 * u) / fun u => 2 * u ^ 2 - 1) _ s
  apply h.congr_deriv
  field_simp [hden]
  ring
lemma explicit_pairing_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hsβ : β < s) (hs2 : 2 ≤ s) :
    s * explicitKappaOneAdjointPlus s * R s =
      ∫ t in s - 1..s,
        envelopeMinus R ξ c t *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t) := by
  have hr : ∀ t ∈ Icc (s - 1) s, 0 < h.adjoint (t + 1) := by
    intro t ht
    rw [hadj]
    exact explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
  have hp := pairing_zero_weighted_identity h (ξ := ξ) (c := c) hsβ hr
  rw [hadj] at hp
  exact hp
end Section10Equation1053NonCircular
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1053MinusFirstCrossing
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
structure MinusFirstCrossing
    (R ξ : ℝ → ℝ) (c β s₀ : ℝ) where
  s : ℝ
  slope : ℝ → ℝ
  beta_lt_s₀ : β < s₀
  s₀_lt_s : s₀ < s
  beta_add_one_le_s : β + 1 ≤ s
  slope_continuousAt : ContinuousAt slope s
  log_continuousOn : ContinuousOn (logEnvelopeMinus R ξ c) (Icc β s)
  hasDeriv : ∀ u ∈ Ioc β s,
    HasDerivAt (logEnvelopeMinus R ξ c) (slope u) u
  initial_neg : ∀ u ∈ Icc β s₀, slope u < 0
  before_crossing_neg : ∀ u, s₀ < u → u < s → slope u < 0
  crossing_nonneg : 0 ≤ slope s
lemma MinusFirstCrossing.slope_neg_before
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀)
    {u : ℝ} (hβu : β ≤ u) (hus : u < w.s) :
    w.slope u < 0 := by
  by_cases hu : u ≤ s₀
  · exact w.initial_neg u ⟨hβu, hu⟩
  · exact w.before_crossing_neg u (lt_of_not_ge hu) hus
lemma MinusFirstCrossing.slope_at_crossing_eq_zero
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    w.slope w.s = 0 := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hlim : Tendsto w.slope (𝓝[<] w.s) (𝓝 (w.slope w.s)) :=
    w.slope_continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hevent : ∀ᶠ u in 𝓝[<] w.s, w.slope u ≤ 0 := by
    filter_upwards [eventually_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hβs)] with u hus hβu
    exact (w.slope_neg_before hβu.le hus).le
  exact le_antisymm (le_of_tendsto hlim hevent) w.crossing_nonneg
lemma MinusFirstCrossing.stationary
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    HasDerivAt (logEnvelopeMinus R ξ c) 0 w.s := by
  have hsI : w.s ∈ Ioc β w.s :=
    ⟨w.beta_lt_s₀.trans w.s₀_lt_s, le_rfl⟩
  simpa [w.slope_at_crossing_eq_zero] using w.hasDeriv w.s hsI
lemma MinusFirstCrossing.normalizedMinusBase_eq
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hξ : Proposition1020Xi ξ)
    (w : MinusFirstCrossing R ξ c β s₀) :
    normalizedMinusBase R ξ w.s = c := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hs0 : 0 < w.s := lt_of_lt_of_le
    (by linarith [h.beta_ge_one]) hβs.le
  have hRs : 0 < R w.s := h.positive w.s (by linarith)
  have hd := lemma1028_logEnvelopeMinus_hasDerivAt hξ (c := c) hs0 hRs
    (h.original_dde w.s hβs)
  have hz := w.stationary
  have heq := hz.unique hd
  dsimp [normalizedMinusBase] at *
  linarith
lemma MinusFirstCrossing.log_antitoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : MinusFirstCrossing R ξ c β s₀) :
    AntitoneOn (logEnvelopeMinus R ξ c) (Icc β w.s) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc β w.s) w.log_continuousOn
  · intro u hu
    have huIoo : u ∈ Ioo β w.s := by
      simpa only [interior_Icc] using hu
    exact (w.hasDeriv u ⟨huIoo.1, huIoo.2.le⟩).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.slope_neg_before hu.1.le hu.2).le
lemma envelopeMinus_eq_exp_logEnvelopeMinus_of_pos
    {R ξ : ℝ → ℝ} {c t : ℝ} (hRt : 0 < R t) :
    envelopeMinus R ξ c t = Real.exp (logEnvelopeMinus R ξ c t) := by
  rw [logEnvelopeMinus, envelopeMinus, phiMinus]
  calc
    R t * Real.exp (xiPhase ξ t - c * t) =
        Real.exp (Real.log (R t)) * Real.exp (xiPhase ξ t - c * t) := by
          rw [Real.exp_log hRt]
    _ = Real.exp (Real.log (R t) + (xiPhase ξ t - c * t)) := by
          rw [Real.exp_add]
    _ = Real.exp (Real.log (R t) + xiPhase ξ t - c * t) := by
          congr 1
          ring
lemma MinusFirstCrossing.envelope_antitoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : MinusFirstCrossing R ξ c β s₀) :
    AntitoneOn (envelopeMinus R ξ c) (Icc β w.s) := by
  intro x hx y hy hxy
  have hRx : 0 < R x := h.positive x (by linarith [hx.1])
  have hRy : 0 < R y := h.positive y (by linarith [hy.1])
  rw [envelopeMinus_eq_exp_logEnvelopeMinus_of_pos hRx,
    envelopeMinus_eq_exp_logEnvelopeMinus_of_pos hRy]
  exact Real.exp_le_exp.mpr (w.log_antitoneOn hx hy hxy)
theorem MinusFirstCrossing.window_order
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : MinusFirstCrossing R ξ c β s₀)
    {t : ℝ} (ht : t ∈ Icc (w.s - 1) w.s) :
    envelopeMinus R ξ c t ≤ envelopeMinus R ξ c (w.s - 1) ∧
      envelopeMinus R ξ c w.s ≤ envelopeMinus R ξ c t := by
  have hleftI : w.s - 1 ∈ Icc β w.s := by
    constructor <;> linarith [w.beta_add_one_le_s]
  have htI : t ∈ Icc β w.s := by
    exact ⟨by linarith [w.beta_add_one_le_s, ht.1], ht.2⟩
  have hsI : w.s ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s], le_rfl⟩
  exact ⟨w.envelope_antitoneOn h hleftI htI ht.1,
    w.envelope_antitoneOn h htI hsI ht.2⟩
theorem pairing_le_leftEndpoint_kernel
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : MinusFirstCrossing R ξ c β s₀)
    (hs2 : 2 ≤ w.s)
    (hprodInt : IntervalIntegrable
      (fun t => envelopeMinus R ξ c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s)
    (hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s) :
    w.s * explicitKappaOneAdjointPlus w.s * R w.s ≤
      envelopeMinus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  rw [explicit_pairing_weighted_identity h hadj hβs hs2 (ξ := ξ) (c := c)]
  calc
    (∫ t in w.s - 1..w.s,
        envelopeMinus R ξ c t *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) ≤
      ∫ t in w.s - 1..w.s,
        envelopeMinus R ξ c (w.s - 1) *
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact hprodInt
            · exact hkernelInt.const_mul _
            · intro t ht
              exact mul_le_mul_of_nonneg_right
                ((w.window_order h ht).1) (Real.exp_pos _).le
    _ = envelopeMinus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) := by
            rw [intervalIntegral.integral_const_mul]
end Section10Equation1053MinusFirstCrossing
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10MinusFirstCrossingProducer
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053MinusFirstCrossing
open Section10CanonicalXi
lemma normalizedMinusBase_continuousAt
    {R : ℝ → ℝ} {β s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hβs : β < s) :
    ContinuousAt (normalizedMinusBase R xi) s := by
  have hsR : β - 1 < s := by linarith
  have hsmR : β - 1 < s - 1 := by linarith
  have hs0 : s ≠ 0 := by linarith [h.beta_ge_one]
  have hRs : 0 < R s := h.positive s hsR
  have hRc : ContinuousAt R s :=
    h.continuous.continuousAt (Ioi_mem_nhds hsR)
  have hRmc : ContinuousAt (fun u : ℝ => R (u - 1)) s :=
    (h.continuous.continuousAt (Ioi_mem_nhds hsmR)).comp_of_eq
      (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hRmc.neg.div (continuousAt_id.mul hRc)
    (mul_ne_zero hs0 (ne_of_gt hRs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0))
theorem minusFirstCrossing_of_reaches
    {R : ℝ → ℝ} {β c S v : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, normalizedMinusBase R xi u < c)
    (hSv : S ≤ v) (hv : c ≤ normalizedMinusBase R xi v) :
    ∃ w : MinusFirstCrossing R xi c β S, S ≤ w.s := by
  let f : ℝ → ℝ := normalizedMinusBase R xi
  let K : Set ℝ := Icc S v ∩ f ⁻¹' Ici c
  have hfcont : ContinuousOn f (Icc S v) := by
    intro u hu
    exact (normalizedMinusBase_continuousAt h (hβS.trans_le hu.1)).continuousWithinAt
  have hKclosed : IsClosed K :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed inter_subset_left
  have hvK : v ∈ K := by
    exact ⟨⟨hSv, le_rfl⟩, hv⟩
  obtain ⟨s, hsK, hsleast⟩ := hKcompact.exists_isLeast ⟨v, hvK⟩
  have hSs : S ≤ s := hsK.1.1
  have hsv : s ≤ v := hsK.1.2
  have hcross : c ≤ f s := hsK.2
  have hSlt : S < s := by
    apply lt_of_le_of_ne hSs
    intro hEq
    have hfs : f S < c := hinitial S ⟨hβS.le, le_rfl⟩
    rw [← hEq] at hcross
    exact (not_le_of_gt hfs) hcross
  let slope : ℝ → ℝ := fun u => f u - c
  have hslope_cont : ContinuousAt slope s := by
    exact (normalizedMinusBase_continuousAt h (hβS.trans hSlt)).sub continuousAt_const
  have hlogCont : ContinuousOn (logEnvelopeMinus R xi c) (Icc β s) := by
    intro u hu
    have huR : β - 1 < u := by linarith [hu.1]
    have hRu : 0 < R u := h.positive u huR
    have hRc : ContinuousAt R u :=
      h.continuous.continuousAt (Ioi_mem_nhds huR)
    exact ((hRc.log (ne_of_gt hRu)).add
      (xiPhase_hasDerivAt canonicalXi_proposition1020 u).continuousAt |>.sub
        ((hasDerivAt_id u).const_mul c).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioc β s,
      HasDerivAt (logEnvelopeMinus R xi c) (slope u) u := by
    intro u hu
    have hβ0 : 0 < β := zero_lt_one.trans_le h.beta_ge_one
    have hu0 : 0 < u := hβ0.trans hu.1
    have hRu : 0 < R u := h.positive u
      ((sub_lt_self β one_pos).trans hu.1)
    have hdde : HasDerivAt R (-(2 * R u + R (u - 1)) / u) u :=
      h.original_dde u hu.1
    have hlog := lemma1028_logEnvelopeMinus_hasDerivAt
      canonicalXi_proposition1020 (c := c) hu0 hRu hdde
    convert hlog using 1
    dsimp [slope, f, normalizedMinusBase]
    ring
  have hinitialSlope : ∀ u ∈ Icc β S, slope u < 0 := by
    intro u hu
    dsimp [slope, f]
    linarith [hinitial u hu]
  have hbefore : ∀ u, S < u → u < s → slope u < 0 := by
    intro u hSu hus
    have huv : u ≤ v := le_trans hus.le hsv
    have hnotK : u ∉ K := by
      intro huK
      exact (not_le_of_gt hus) (hsleast huK)
    have hfc : f u < c := by
      by_contra hn
      have hcf : c ≤ f u := le_of_not_gt hn
      exact hnotK ⟨⟨hSu.le, huv⟩, hcf⟩
    dsimp [slope]
    linarith
  have hcrossSlope : 0 ≤ slope s := by
    dsimp [slope]
    exact sub_nonneg.mpr hcross
  let w : MinusFirstCrossing R xi c β S :=
    { s := s
      slope := slope
      beta_lt_s₀ := hβS
      s₀_lt_s := hSlt
      beta_add_one_le_s := hβoneS.trans hSs
      slope_continuousAt := hslope_cont
      log_continuousOn := hlogCont
      hasDeriv := hderiv
      initial_neg := hinitialSlope
      before_crossing_neg := hbefore
      crossing_nonneg := hcrossSlope }
  exact ⟨w, hSs⟩
end Section10MinusFirstCrossingProducer
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1053KernelExpansion
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
noncomputable def equation1056ScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s - c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiMinus explicitKappaOneAdjointPlus ξ c (s - 1))
def Equation1053EarliestScalarInequality (ξ : ℝ → ℝ) (c s : ℝ) : Prop :=
  equation1056ScalarRatio ξ c s < 1
end Section10Equation1053KernelExpansion
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1056ScalarAbsorption
open Section10Lemma1028
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi
lemma kappaOneLogSlope_antitoneOn :
    AntitoneOn kappaOneLogSlope (Ici 2) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 2)
    (fun x hx => (kappaOneLogSlope_hasDerivAt (by change 2 ≤ x at hx; linarith)).continuousAt.continuousWithinAt)
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    exact (kappaOneLogSlope_hasDerivAt (by linarith [hx])).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    change 2 < x at hx
    have hnum : 0 ≤ 2 * x ^ 2 + 1 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hnum) (sq_nonneg _)
lemma psiMinus_kappaOne_hasDerivAt_local
    {c s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (psiMinus explicitKappaOneAdjointPlus xi c)
      (xi s - c - kappaOneLogSlope s) s := by
  have hpos : 0 < explicitKappaOneAdjointPlus (s + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hadj0 : HasDerivAt explicitKappaOneAdjointPlus (2 * (s + 1) - 2) (s + 1) := by
    have hp :=
      ((hasDerivAt_pow 2 (s + 1)).sub
        ((hasDerivAt_id (s + 1)).const_mul 2) |>.add_const (1 / 2))
    exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) |>.congr_deriv (by norm_num)
  have hadj := hadj0.comp s ((hasDerivAt_id s).add_const 1)
  have hlog := hadj.log (ne_of_gt hpos)
  have hphase := (xiPhase_hasDerivAt canonicalXi_proposition1020 s).sub
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c)
  have hout := hphase.sub hlog
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hadjNe : explicitKappaOneAdjointPlus (s + 1) ≠ 0 := ne_of_gt hpos
  have hslope : (2 * (s + 1) - 2) * 1 /
      (explicitKappaOneAdjointPlus ∘ fun x => id x + 1) s = kappaOneLogSlope s := by
    simp only [Function.comp_apply, id_eq]
    dsimp [explicitKappaOneAdjointPlus, kappaOneLogSlope]
    apply (div_eq_div_iff hadjNe hden).2
    dsimp [explicitKappaOneAdjointPlus]
    ring
  apply (hout.congr_deriv (by rw [hslope])).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)
lemma psiMinus_secant_lower
    {c s t : ℝ} (hs : 3 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    (xi (s - 1) - c - kappaOneLogSlope (s - 1)) * (t - (s - 1)) ≤
      psiMinus explicitKappaOneAdjointPlus xi c t -
        psiMinus explicitKappaOneAdjointPlus xi c (s - 1) := by
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  let g : ℝ → ℝ := fun u => psiMinus explicitKappaOneAdjointPlus xi c u - m * u
  have hgcont : ContinuousOn g (Icc (s - 1) s) := by
    intro u hu
    have hd := psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := u) (by linarith [hu.1])
    exact (hd.sub ((hasDerivAt_id u).const_mul m)).continuousAt.continuousWithinAt
  have hgmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hgcont
    · intro u hu
      have huI : u ∈ Icc (s - 1) s := by
        rw [interior_Icc] at hu
        exact ⟨hu.1.le, hu.2.le⟩
      exact (psiMinus_kappaOne_hasDerivAt_local
        (c := c) (s := u) (by linarith [huI.1])).sub
          ((hasDerivAt_id u).const_mul m) |>.hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hxi : xi (s - 1) ≤ xi u := by
        have hsec := proposition1020_secant_nonneg canonicalXi_proposition1020
          (t := s - 1) (s := u) (by linarith) hu.1.le
        linarith
      have hk : kappaOneLogSlope u ≤ kappaOneLogSlope (s - 1) :=
        kappaOneLogSlope_antitoneOn (by change 2 ≤ s - 1; linarith)
          (by change 2 ≤ u; linarith [hu.1])
          hu.1.le
      dsimp [m]
      linarith
  have hmono := hgmono (by exact ⟨le_rfl, by linarith⟩) ht ht.1
  dsimp [g, m] at hmono ⊢
  linarith
lemma normalized_kernel_le
    {c s : ℝ} (hs : 3 ≤ s)
    (hm : 0 < xi (s - 1) - c - kappaOneLogSlope (s - 1)) :
    (∫ t in s - 1..s,
      Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) /
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c (s - 1)) ≤
      (1 - Real.exp (-(xi (s - 1) - c - kappaOneLogSlope (s - 1)))) /
        (xi (s - 1) - c - kappaOneLogSlope (s - 1)) := by
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  let q := psiMinus explicitKappaOneAdjointPlus xi c (s - 1)
  have hm' : 0 < m := hm
  have hcontL : ContinuousOn
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (s - 1) s) := by
    intro t ht
    exact (Real.continuous_exp.continuousAt.comp_of_eq
      (psiMinus_kappaOne_hasDerivAt_local
        (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg rfl).continuousWithinAt
  have hcontR : ContinuousOn
      (fun t => Real.exp (-q) * Real.exp (-m * (t - (s - 1))))
      (Icc (s - 1) s) := by fun_prop
  have hint :
      (∫ t in s - 1..s,
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) ≤
      ∫ t in s - 1..s,
        Real.exp (-q) * Real.exp (-m * (t - (s - 1))) := by
    apply intervalIntegral.integral_mono_on (by linarith)
    · exact hcontL.intervalIntegrable_of_Icc (by linarith)
    · exact hcontR.intervalIntegrable_of_Icc (by linarith)
    · intro t ht
      have hsec := psiMinus_secant_lower (c := c) hs ht
      dsimp [m, q]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
  have hcalc :
      (∫ t in s - 1..s,
        Real.exp (-q) * Real.exp (-m * (t - (s - 1)))) =
      Real.exp (-q) * ((1 - Real.exp (-m)) / m) := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    have hderiv : ∀ t ∈ uIcc (s - 1) s,
        HasDerivAt (fun u : ℝ => Real.exp (-m * (u - (s - 1))) / (-m))
          (Real.exp (-m * (t - (s - 1)))) t := by
      intro t _
      have h := (((hasDerivAt_id t).sub_const (s - 1)).const_mul (-m)).exp
      have hh := h.div_const (-m)
      have hc : (Real.exp (-m * (t - (s - 1))) * (-m * 1)) / (-m) =
          Real.exp (-m * (t - (s - 1))) := by
        rw [mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.mpr (ne_of_gt hm'))]
      simpa only [id_eq] using hh.congr_deriv hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable _ _)]
    rw [show s - (s - 1) = 1 by ring]
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
    have hm0 : m ≠ 0 := ne_of_gt hm'
    field_simp [hm0]
    ring
  rw [hcalc] at hint
  have hqpos : 0 < Real.exp (-q) := Real.exp_pos _
  have hdiv :
      (∫ t in s - 1..s, Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) /
          Real.exp (-q) ≤ (1 - Real.exp (-m)) / m := by
    apply (div_le_iff₀ hqpos).2
    calc
      (∫ t in s - 1..s, Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t)) ≤
          Real.exp (-q) * ((1 - Real.exp (-m)) / m) := hint
      _ = ((1 - Real.exp (-m)) / m) * Real.exp (-q) := mul_comm _ _
  simpa [q, m] using hdiv
lemma scalar_absorption_of_elementary_bounds
    {c s : ℝ} (hs : 3 ≤ s)
    (hm : 0 < xi (s - 1) - c - kappaOneLogSlope (s - 1))
    (hA : 0 < xi s - c - 2 / s)
    (hgap :
      (xi s - c - 2 / s) -
          (xi (s - 1) - c - kappaOneLogSlope (s - 1)) <
        (xi s - c - 2 / s) *
          Real.exp (-(xi (s - 1) - c - kappaOneLogSlope (s - 1)))) :
    Equation1053EarliestScalarInequality xi c s := by
  let A := xi s - c - 2 / s
  let m := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  have hm' : 0 < m := hm
  have hK := normalized_kernel_le (c := c) hs hm
  have hfactor : A * ((1 - Real.exp (-m)) / m) < 1 := by
    have hh : A * (1 - Real.exp (-m)) / m < 1 := by
      apply (div_lt_iff₀ hm').2
      dsimp [A, m] at hgap ⊢
      nlinarith
    convert hh using 1; ring
  unfold Equation1053EarliestScalarInequality equation1056ScalarRatio
  have hmul := mul_le_mul_of_nonneg_left hK hA.le
  apply lt_of_le_of_lt _ hfactor
  dsimp [A, m] at hmul ⊢
  convert hmul using 1; ring
lemma xi_unit_increment_le
    {s : ℝ} (hs : 4 ≤ s) (hx : 2 ≤ xi (s - 1)) :
    xi s - xi (s - 1) ≤ 2 / (s - 1) := by
  have hlt : s - 1 < s := by linarith
  obtain ⟨u, hu, hdu⟩ := exists_hasDerivAt_eq_slope
    xi (deriv xi) hlt xi_continuous.continuousOn
    (fun v hv => (xi_differentiableAt (by linarith [hv.1, hs])).hasDerivAt)
  have hmono : xi (s - 1) ≤ xi u := by
    have hsec := proposition1020_secant_nonneg canonicalXi_proposition1020
      (t := s - 1) (s := u) (by linarith) hu.1.le
    linarith
  have hxu : 2 ≤ xi u := hx.trans hmono
  have hu0 : 0 < u := by linarith [hu.1, hs]
  have hden : u / 2 ≤ u - (u - 1) / xi u := by
    have hxupos : 0 < xi u := by linarith
    have hq : (u - 1) / xi u ≤ u / 2 := by
      apply (div_le_iff₀ hxupos).2
      nlinarith
    linarith
  have hdenpos : 0 < u - (u - 1) / xi u := by linarith
  have hdle : deriv xi u ≤ 2 / u := by
    rw [(canonicalXi_proposition1020.hasDerivAt (by linarith [hu.1, hs])).deriv]
    apply (div_le_div_iff₀ hdenpos hu0).2
    nlinarith
  have hfrac : 2 / u ≤ 2 / (s - 1) := by
    exact div_le_div_of_nonneg_left (by norm_num)
      (sub_pos.mpr (lt_of_lt_of_le (by norm_num) hs)) hu.1.le
  rw [hdu] at hdle
  have hslope := hdle.trans hfrac
  have hpos : 0 < s - (s - 1) := by linarith
  have hout := (div_le_iff₀ hpos).1 hslope
  have hone : s - (s - 1) = 1 := by ring
  rw [hone, mul_one] at hout
  exact hout
lemma kappaOneLogSlope_nonneg {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ kappaOneLogSlope u := by
  have hden : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  exact div_nonneg (by positivity) hden.le
lemma kappaOneLogSlope_le_three_div {u : ℝ} (hu : 2 ≤ u) :
    kappaOneLogSlope u ≤ 3 / u := by
  have hu0 : 0 < u := by linarith
  have hden : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg u]
  dsimp [kappaOneLogSlope]
  apply (div_le_div_iff₀ hden hu0).2
  nlinarith [sq_nonneg (u - 2)]
end Section10Equation1056ScalarAbsorption
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1056UniformStationary
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053MinusFirstCrossing
open Section10Equation1053KernelExpansion
open Section10Equation1056ScalarAbsorption
open Section10MinusFirstCrossingProducer
open Section10CanonicalXi
structure Lemma1027AdjointRComparison (R : ℝ → ℝ) where
  K : ℝ
  cutoff : ℝ
  K_nonneg : 0 ≤ K
  comparison : ∀ s, cutoff ≤ s →
    (1 - K / s) * (s * R s) ≤ R (s - 1)
structure QhatMinusMajorant (R : ℝ → ℝ) where
  cMinus : ℝ
  cutoff : ℝ
  A : ℝ
  four_le_cutoff : 4 ≤ cutoff
  one_le_A : 1 ≤ A
  majorizes_log : ∀ s, cutoff ≤ s →
    (1 / A) * Real.log (Real.exp 1 * s) ≤ xi s - cMinus - 2 / s
  envelope_slope_nonpos : ∀ s, cutoff ≤ s →
    -(R (s - 1)) + s * (xi s - cMinus - 2 / s) * R s ≤ 0
noncomputable def stationaryCutoff {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) : ℝ :=
  max h27.cutoff (max (2 * h27.K + 2) (Real.exp 2 + 21))
lemma stationaryCutoff_ge_comparison {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    h27.cutoff ≤ stationaryCutoff h27 :=
  le_max_left _ _
lemma stationaryCutoff_ge_K {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    2 * h27.K + 2 ≤ stationaryCutoff h27 :=
  (le_max_left _ _).trans (le_max_right _ _)
lemma stationaryCutoff_ge_numeric {R : ℝ → ℝ}
    (h27 : Lemma1027AdjointRComparison R) :
    Real.exp 2 + 21 ≤ stationaryCutoff h27 :=
  (le_max_right _ _).trans (le_max_right _ _)
lemma equation1046_of_stationary_and_comparison
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    1 - h27.K / s ≤ xi s - c - 2 / s := by
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hdom : β - 1 < s := by
    have hleft : β - 1 ≤ 2 := by linarith
    have hright : 2 < s := by nlinarith [Real.exp_pos 2]
    exact hleft.trans_lt hright
  have hRs : 0 < R s := h.positive s hdom
  have hden : 0 < s * R s := mul_pos hs0 hRs
  have hcmp := h27.comparison s ((stationaryCutoff_ge_comparison h27).trans hs)
  have hratio : 1 - h27.K / s ≤ R (s - 1) / (s * R s) :=
    (le_div_iff₀ hden).2 hcmp
  dsimp [normalizedMinusBase] at hstat
  rw [neg_div] at hstat
  have heq : xi s - c - 2 / s = R (s - 1) / (s * R s) := by
    linarith
  rwa [heq]
lemma stationary_prefactor_ge_half
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    (1 / 2 : ℝ) ≤ xi s - c - 2 / s := by
  have hsK := stationaryCutoff_ge_K h27 |>.trans hs
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hKdiv : h27.K / s ≤ 1 / 2 := by
    apply (div_le_iff₀ hs0).2
    linarith [h27.K_nonneg]
  linarith [equation1046_of_stationary_and_comparison h hβ h27 hs hstat]
theorem scalarRatio_lt_one_of_stationary
    {R : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβ : β ≤ 3)
    (h27 : Lemma1027AdjointRComparison R)
    (hc : 1152 ≤ c)
    (hs : stationaryCutoff h27 ≤ s)
    (hstat : normalizedMinusBase R xi s = c) :
    Equation1053EarliestScalarInequality xi c s := by
  have hsnum := stationaryCutoff_ge_numeric h27 |>.trans hs
  have hs4 : 4 ≤ s := by linarith [Real.exp_pos 2]
  have hs3 : 3 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hsexp : Real.exp 2 ≤ s - 1 := by linarith
  have hx2 : 2 ≤ xi (s - 1) := (two_lt_xi hsexp).le
  let A : ℝ := xi s - c - 2 / s
  let m : ℝ := xi (s - 1) - c - kappaOneLogSlope (s - 1)
  have hAhalf : (1 / 2 : ℝ) ≤ A := by
    exact stationary_prefactor_ge_half h hβ h27 hs hstat
  have hApos : 0 < A := lt_of_lt_of_le (by norm_num) hAhalf
  have hdelta0 := proposition1020_secant_nonneg canonicalXi_proposition1020
    (t := s - 1) (s := s) (by linarith) (by linarith)
  have hdelta := xi_unit_increment_le hs4 hx2
  have hk0 := kappaOneLogSlope_nonneg (u := s - 1) (by linarith)
  have hk := kappaOneLogSlope_le_three_div (u := s - 1) (by linarith)
  have htwo' : 2 / (s - 1) ≤ 4 / s := by
    apply (div_le_div_iff₀ hsm0 hs0).2
    nlinarith
  have hthree : 3 / (s - 1) ≤ 6 / s := by
    apply (div_le_div_iff₀ hsm0 hs0).2
    nlinarith
  have hsmall : 10 / s < 1 / 2 := by
    apply (div_lt_iff₀ hs0).2
    nlinarith [Real.exp_pos 2]
  have hgapUpper : A - m ≤ 10 / s := by
    have hd := hdelta.trans htwo'
    have hkk := hk.trans hthree
    have hsum : (xi s - xi (s - 1)) + kappaOneLogSlope (s - 1) ≤ 10 / s := by
      calc
        _ ≤ 4 / s + 6 / s := add_le_add hd hkk
        _ = 10 / s := by ring
    have htwo0 : 0 ≤ 2 / s := div_nonneg (by norm_num) hs0.le
    have heq : A - m = (xi s - xi (s - 1)) - 2 / s +
        kappaOneLogSlope (s - 1) := by
      dsimp [A, m]
      ring
    rw [heq]
    linarith
  have hmpos : 0 < m := by
    linarith only [hgapUpper, hAhalf, hsmall]
  have hxprev_pos : 0 < xi (s - 1) := by linarith
  have hEqXi := xi_equation (by linarith : 1 < s - 1)
  have hnegxi : Real.exp (-(xi (s - 1))) =
      1 / (1 + (s - 1) * xi (s - 1)) := by
    have he : Real.exp (xi (s - 1)) = 1 + (s - 1) * xi (s - 1) := by
      linarith
    rw [Real.exp_neg, he, one_div]
  have hdenpos : 0 < 1 + (s - 1) * xi (s - 1) := by positivity
  have hdenle : 1 + (s - 1) * xi (s - 1) ≤ s * xi (s - 1) := by
    nlinarith only [hx2]
  have hbase : 1 / (s * xi (s - 1)) ≤ Real.exp (-(xi (s - 1))) := by
    rw [hnegxi]
    exact one_div_le_one_div_of_le hdenpos hdenle
  have htwoS : 2 / s ≤ 1 := by
    apply (div_le_iff₀ hs0).2
    linarith only [hs4]
  have hxprev_le : xi (s - 1) ≤ A + c + 1 := by
    dsimp [A]
    linarith
  have hfactor : xi (s - 1) ≤ (2 * c + 4) * A := by
    have hprod : 0 ≤ (2 * c + 3) * (A - 1 / 2) :=
      mul_nonneg (by linarith only [hc]) (sub_nonneg.mpr hAhalf)
    nlinarith only [hxprev_le, hprod]
  have hcp : 0 < 2 * c + 4 := by linarith
  have hexpc : 10 * (2 * c + 4) < Real.exp c := by
    nlinarith only [exp_parameter_dominates c hc]
  have hratioConst : 10 / s < A * (Real.exp c * (1 / (s * xi (s - 1)))) := by
    apply (div_lt_iff₀ hs0).2
    have hAc : 10 * (2 * c + 4) * A < Real.exp c * A :=
      mul_lt_mul_of_pos_right hexpc hApos
    have hdiv : 10 < Real.exp c * A / xi (s - 1) := by
      apply (lt_div_iff₀ hxprev_pos).2
      calc
        10 * xi (s - 1) ≤ 10 * ((2 * c + 4) * A) :=
          mul_le_mul_of_nonneg_left hfactor (by norm_num)
        _ < Real.exp c * A := by
          simpa [mul_assoc] using hAc
    have hcancel : (1 / (s * xi (s - 1))) * s = 1 / xi (s - 1) := by
      rw [← div_div, div_right_comm, div_mul_cancel₀ _ hs0.ne']
    calc
      10 < Real.exp c * A / xi (s - 1) := hdiv
      _ = (Real.exp c * A) * (1 / xi (s - 1)) := by rw [mul_one_div]
      _ = _ := by rw [← hcancel]; ac_rfl
  have heqc : Real.exp (-m) =
      Real.exp c * Real.exp (kappaOneLogSlope (s - 1)) *
        Real.exp (-(xi (s - 1))) := by
    dsimp [m]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hexpk : 1 ≤ Real.exp (kappaOneLogSlope (s - 1)) :=
    Real.one_le_exp hk0
  have hExpLower : Real.exp c * (1 / (s * xi (s - 1))) ≤ Real.exp (-m) := by
    rw [heqc]
    have h1 := mul_le_mul_of_nonneg_left hbase (Real.exp_pos c).le
    have h2 := mul_le_mul_of_nonneg_right hexpk
      (Real.exp_pos (-(xi (s - 1)))).le
    simp only [one_mul] at h2
    calc
      Real.exp c * (1 / (s * xi (s - 1))) ≤
          Real.exp c * Real.exp (-(xi (s - 1))) := h1
      _ ≤ Real.exp c * (Real.exp (kappaOneLogSlope (s - 1)) *
            Real.exp (-(xi (s - 1)))) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos c).le
      _ = _ := by ring
  have hrhs : 10 / s < A * Real.exp (-m) :=
    hratioConst.trans_le (mul_le_mul_of_nonneg_left hExpLower hApos.le)
  apply scalar_absorption_of_elementary_bounds hs3 (by simpa [m] using hmpos)
    (by simpa [A] using hApos)
  dsimp [A, m] at hgapUpper hrhs ⊢
  exact hgapUpper.trans_lt hrhs
lemma minusFirstCrossing_scalarRatio_ge_one_local
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : MinusFirstCrossing R xi c β s₀) :
    1 ≤ equation1056ScalarRatio xi c w.s := by
  have hs2 : 2 ≤ w.s := by linarith [h.beta_ge_one, w.beta_add_one_le_s]
  have hs0 : 0 < w.s := by linarith
  have hRs : 0 < R w.s := h.positive w.s (by linarith [w.beta_lt_s₀, w.s₀_lt_s])
  have hadjs : 0 < explicitKappaOneAdjointPlus w.s :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hkernelCont : ContinuousOn
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hd := (psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg
    exact (Real.continuous_exp.continuousAt.comp hd).continuousWithinAt
  have hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hkernelCont.intervalIntegrable_of_Icc (by linarith)
  have hprodCont : ContinuousOn
      (fun t => envelopeMinus R xi c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hRc : ContinuousAt R t := h.continuous.continuousAt
      (Ioi_mem_nhds (by linarith [ht.1, w.beta_add_one_le_s]))
    have hphase : ContinuousAt (phiMinus xi c) t :=
      ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).sub
        (by simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul c)).continuousAt
    have hkneg := (psiMinus_kappaOne_hasDerivAt_local
      (c := c) (s := t) (by linarith [ht.1])).continuousAt.neg
    exact ((hRc.mul (Real.continuous_exp.continuousAt.comp hphase)).mul
      (Real.continuous_exp.continuousAt.comp hkneg)).continuousWithinAt
  have hprodInt : IntervalIntegrable
      (fun t => envelopeMinus R xi c t *
        Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hprodCont.intervalIntegrable_of_Icc (by linarith)
  have hpair := Section10Equation1053MinusFirstCrossing.pairing_le_leftEndpoint_kernel
    h hadj w hs2 hprodInt hkernelInt
  have hstat := w.normalizedMinusBase_eq h canonicalXi_proposition1020
  have hAeq : xi w.s - c - 2 / w.s = R (w.s - 1) / (w.s * R w.s) := by
    dsimp [normalizedMinusBase] at hstat
    have hden : w.s * R w.s ≠ 0 := mul_ne_zero (ne_of_gt hs0) (ne_of_gt hRs)
    rw [neg_div] at hstat
    linarith
  have hleftPos : 0 < w.s * explicitKappaOneAdjointPlus w.s * R w.s :=
    mul_pos (mul_pos hs0 hadjs) hRs
  have hratio : equation1056ScalarRatio xi c w.s =
      (envelopeMinus R xi c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) /
        (w.s * explicitKappaOneAdjointPlus w.s * R w.s) := by
    unfold equation1056ScalarRatio
    rw [hAeq]
    have hadjshift : 0 < explicitKappaOneAdjointPlus (w.s - 1 + 1) := by
      convert hadjs using 1; ring
    rw [exp_neg_psiMinus hadjshift]
    dsimp [envelopeMinus]
    field_simp [ne_of_gt hs0, ne_of_gt hRs, ne_of_gt hadjs, Real.exp_ne_zero]
    rw [show w.s - 1 + 1 = w.s by ring]
    have hcancel : Real.exp (-phiMinus xi c (w.s - 1)) *
        Real.exp (phiMinus xi c (w.s - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    calc
      (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s =
        (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s * 1 := by ring
      _ = (R (w.s - 1) * (∫ t in w.s - 1..w.s,
          Real.exp (-psiMinus explicitKappaOneAdjointPlus xi c t))) *
          explicitKappaOneAdjointPlus w.s *
          (Real.exp (-phiMinus xi c (w.s - 1)) *
            Real.exp (phiMinus xi c (w.s - 1))) := by rw [hcancel]
      _ = _ := by ring
  rw [hratio]
  exact (le_div_iff₀ hleftPos).2 (by simpa only [one_mul] using hpair)
theorem no_uniform_minusFirstCrossing
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (h27 : Lemma1027AdjointRComparison R)
    (hβ : β ≤ 3)
    (hc : 1152 ≤ c)
    (w : MinusFirstCrossing R xi c β s₀)
    (hs : stationaryCutoff h27 ≤ w.s) : False := by
  have hstat := w.normalizedMinusBase_eq h canonicalXi_proposition1020
  have hupper := scalarRatio_lt_one_of_stationary h hβ h27 hc hs hstat
  have hlower := minusFirstCrossing_scalarRatio_ge_one_local h hadj w
  exact (not_lt_of_ge hlower) hupper
lemma canonical_eventual_log_lower_local (c : ℝ) :
    ∃ T : ℝ, ∀ s, T ≤ s →
      (1 / 2 : ℝ) * Real.log (Real.exp 1 * s) ≤ xi s - c - 2 / s := by
  let L : ℝ := max 2 (2 * c + 5)
  let T : ℝ := Real.exp L
  refine ⟨T, ?_⟩
  intro s hs
  have hL2 : 2 ≤ L := le_max_left _ _
  have hLc : 2 * c + 5 ≤ L := le_max_right _ _
  have hTpos : 0 < T := Real.exp_pos L
  have hspos : 0 < s := hTpos.trans_le hs
  have hlog : L ≤ Real.log s := by
    rw [← Real.log_exp L]
    exact Real.strictMonoOn_log.monotoneOn hTpos hspos hs
  have hexp1s : Real.exp 1 ≤ s :=
    (Real.exp_le_exp.mpr (by linarith)).trans hs
  have hxi : Real.log s < xi s := log_lt_xi hexp1s
  have hsone : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 1)).le.trans hexp1s
  have htwo : 2 / s ≤ 2 := (div_le_iff₀ hspos).2 (by nlinarith)
  rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  norm_num
  nlinarith
noncomputable def qhatMinusMajorant_of_uniform_stationary
    {R : ℝ → ℝ} {β : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (h27 : Lemma1027AdjointRComparison R)
    (hβ : β ≤ 3)
    (hcompact : ContinuousOn (normalizedMinusBase R xi)
      (Icc β (stationaryCutoff h27))) :
    QhatMinusMajorant R := by
  let S := stationaryCutoff h27
  have hSnum : Real.exp 2 + 21 ≤ S := stationaryCutoff_ge_numeric h27
  have hβS : β < S := by linarith [Real.exp_pos 2]
  have hβoneS : β + 1 ≤ S := by linarith [Real.exp_pos 2]
  have hb := isCompact_Icc.bddAbove_image hcompact
  have hbex : ∃ B : ℝ, ∀ z ∈ normalizedMinusBase R xi '' Icc β S, z ≤ B := by
    rw [bddAbove_def] at hb
    simpa [S] using hb
  let B : ℝ := Classical.choose hbex
  have hB : ∀ z ∈ normalizedMinusBase R xi '' Icc β S, z ≤ B :=
    Classical.choose_spec hbex
  let c : ℝ := max 1152 (B + 1)
  have hc : 1152 ≤ c := le_max_left _ _
  have hinitial : ∀ u ∈ Icc β S, normalizedMinusBase R xi u < c := by
    intro u hu
    have huB : normalizedMinusBase R xi u ≤ B := hB _ ⟨u, hu, rfl⟩
    have hBc : B + 1 ≤ c := le_max_right _ _
    linarith
  have hglobal : ∀ s, 4 ≤ s → normalizedMinusBase R xi s - c ≤ 0 := by
    intro v hv4
    by_cases hvS : v ≤ S
    · have hβv : β ≤ v := hβ.trans (by linarith)
      linarith [hinitial v ⟨hβv, hvS⟩]
    · have hSv : S ≤ v := (lt_of_not_ge hvS).le
      by_contra hn
      have hvreach : c ≤ normalizedMinusBase R xi v := by linarith
      obtain ⟨w, hSw⟩ := minusFirstCrossing_of_reaches h hβS hβoneS
        hinitial hSv hvreach
      exact no_uniform_minusFirstCrossing h hadj h27 hβ hc w hSw
  let hw := canonical_eventual_log_lower_local c
  let T : ℝ := Classical.choose hw
  have hlog := Classical.choose_spec hw
  let U : ℝ := max 4 T
  refine ⟨c, U, 2, le_max_left _ _, by norm_num, ?_, ?_⟩
  · intro s hs
    exact hlog s ((le_max_right 4 T).trans hs)
  · intro s hs
    have hs4 : 4 ≤ s := (le_max_left 4 T).trans hs
    have hs0 : 0 < s := by linarith
    have hRs : 0 < R s := h.positive s (by linarith [hβ])
    have hn := hglobal s hs4
    have hscale : 0 < s * R s := mul_pos hs0 hRs
    have heq :
        -(R (s - 1)) + s * (xi s - c - 2 / s) * R s =
          (s * R s) * (normalizedMinusBase R xi s - c) := by
      dsimp [normalizedMinusBase]
      field_simp [ne_of_gt hs0, ne_of_gt hRs]
      ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos hscale.le hn
end Section10Equation1056UniformStationary
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open Section10Lemma1028FirstCrossing
open Section13QhatMajorantClosure
open Section10Equation1056UniformStationary
noncomputable def explicitLemma1027AdjointPlus (s : ℝ) : ℝ :=
  s ^ 2 - 2 * s + 1 / 2
lemma explicitLemma1027AdjointPlus_pos {s : ℝ} (hs : 2 ≤ s) :
    0 < explicitLemma1027AdjointPlus s := by
  dsimp [explicitLemma1027AdjointPlus]
  nlinarith [sq_nonneg (s - 1)]
noncomputable def lemma1027AdjointRComparison_of_firstCrossingDDEApparatus
    {R : ℝ → ℝ} (h : FirstCrossingDDEApparatus R 3)
    (hadj : h.adjoint = explicitLemma1027AdjointPlus) :
    Lemma1027AdjointRComparison R := by
  refine
    { K := 2
      cutoff := 5
      K_nonneg := by norm_num
      comparison := ?_ }
  intro s hs
  have hs0 : 0 < s := by linarith
  have hsm1 : 3 < s - 1 := by linarith
  have hab : s - 1 ≤ s := by linarith
  have hRanti : AntitoneOn R (Icc (s - 1) s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (s - 1) s)
    · exact h.continuous.mono (by
        intro u hu
        norm_num at hu ⊢
        linarith [hu.1])
    · intro u hu
      rw [interior_Icc] at hu
      exact (h.original_dde u (by linarith [hu.1])).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hRu : 0 < R u := h.positive u (by linarith [hu.1])
      have hRum : 0 < R (u - 1) := h.positive (u - 1) (by linarith [hu.1])
      have hnum : 0 < 2 * R u + R (u - 1) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum.le) hu0.le
  have hqcont : Continuous explicitLemma1027AdjointPlus := by
    unfold explicitLemma1027AdjointPlus
    fun_prop
  have hRcont : ContinuousOn R (Icc (s - 1) s) :=
    h.continuous.mono (by
      intro u hu
      norm_num at hu ⊢
      linarith [hu.1])
  have hint : IntervalIntegrable
      (fun t => explicitLemma1027AdjointPlus (t + 1) * R t)
      volume (s - 1) s := by
    apply ContinuousOn.intervalIntegrable_of_Icc (hab)
    exact (hqcont.comp (continuous_id.add continuous_const)).continuousOn.mul hRcont
  have hconstInt : IntervalIntegrable
      (fun _t : ℝ => explicitLemma1027AdjointPlus (s + 1) * R (s - 1))
      volume (s - 1) s := intervalIntegrable_const
  have hpairBound :
      s * explicitLemma1027AdjointPlus s * R s ≤
        explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
    have hp := h.pairing_zero s (by linarith)
    rw [hadj] at hp
    rw [hp]
    calc
      (∫ t in s - 1..s, explicitLemma1027AdjointPlus (t + 1) * R t) ≤
          ∫ _t in s - 1..s,
            explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
        apply intervalIntegral.integral_mono_on hab hint hconstInt
        intro t ht
        have htI : t ∈ Icc (s - 1) s := ht
        have hRt : R t ≤ R (s - 1) :=
          hRanti ⟨le_rfl, hab⟩ htI htI.1
        have hqt : explicitLemma1027AdjointPlus (t + 1) ≤
            explicitLemma1027AdjointPlus (s + 1) := by
          dsimp [explicitLemma1027AdjointPlus]
          nlinarith [htI.1, htI.2]
        have hqt0 : 0 ≤ explicitLemma1027AdjointPlus (t + 1) :=
          (explicitLemma1027AdjointPlus_pos (by linarith [htI.1])).le
        have hqnext0 : 0 ≤ explicitLemma1027AdjointPlus (s + 1) :=
          (explicitLemma1027AdjointPlus_pos (by linarith)).le
        exact mul_le_mul hqt hRt (h.positive t (by linarith [htI.1])).le hqnext0
      _ = explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := by
        simp
  have hqnext : 0 < explicitLemma1027AdjointPlus (s + 1) :=
    explicitLemma1027AdjointPlus_pos (by linarith)
  have hRs : 0 < R s := h.positive s (by linarith)
  have hfactor :
      (1 - 2 / s) * explicitLemma1027AdjointPlus (s + 1) ≤
        explicitLemma1027AdjointPlus s := by
    dsimp [explicitLemma1027AdjointPlus]
    field_simp [ne_of_gt hs0]
    nlinarith
  apply le_of_mul_le_mul_left ?_ hqnext
  calc
    explicitLemma1027AdjointPlus (s + 1) * ((1 - 2 / s) * (s * R s)) =
        ((1 - 2 / s) * explicitLemma1027AdjointPlus (s + 1)) * (s * R s) := by ring
    _ ≤ explicitLemma1027AdjointPlus s * (s * R s) :=
      mul_le_mul_of_nonneg_right hfactor (mul_nonneg hs0.le hRs.le)
    _ = s * explicitLemma1027AdjointPlus s * R s := by ring
    _ ≤ explicitLemma1027AdjointPlus (s + 1) * R (s - 1) := hpairBound
noncomputable def section13Qhat_lemma1027AdjointRComparison
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Lemma1027AdjointRComparison (section13Qhat H) := by
  apply lemma1027AdjointRComparison_of_firstCrossingDDEApparatus
    (section13QhatFirstCrossingData hH)
  rfl
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio
namespace Section13MajorantsFinal
def MovingClaim146iiiConclusion
    (H : Section13HatLayers) (d Δ : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    ∀ (sign : ErrorSign) (s : ℝ),
      2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
      (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
        (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
          lambda H sign D d 0 s
noncomputable def duplicateQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (Q : CutoffMajorant (section13Qhat H)) :
    ∀ sign, CutoffMajorant (section13_bridgeAtThree hH sign).Qhat :=
  fun _ => Q
theorem moving_claim14_6_iii_of_singleQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (Q : CutoffMajorant (section13Qhat H)) :
    MovingClaim146iiiConclusion H d Δ := by
  exact moving_claim14_6_iii_of_source_contract_and_cutoffMajorants
    hH hd hΔ0 hΔ1 (duplicateQhatMajorant hH Q)
end Section13MajorantsFinal
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi
open Section10Equation1056UniformStationary
open Section13QhatMajorantClosure
open Section13MajorantsFinal
lemma section13Qhat_normalizedMinusBase_continuousOn_compact
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) (S : ℝ) :
    ContinuousOn (normalizedMinusBase (section13Qhat H) xi) (Icc 3 S) := by
  intro s hs
  have hspos : 0 < s := lt_of_lt_of_le (by norm_num) hs.1
  have hs0 : s ≠ 0 := ne_of_gt hspos
  have hsm0 : 0 < s - 1 := by linarith [hs.1]
  have hQs : 0 < section13Qhat H s :=
    section13Qhat_pos hH.toSection13HatContract hspos
  have hQc : ContinuousAt (section13Qhat H) s :=
    (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
      (Ioi_mem_nhds hspos)
  have hQmc : ContinuousAt (fun u : ℝ => section13Qhat H (u - 1)) s :=
    ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
      (Ioi_mem_nhds hsm0)).comp_of_eq
        (continuousAt_id.sub continuousAt_const) (by simp)
  exact (((hQmc.neg.div (continuousAt_id.mul hQc)
    (mul_ne_zero hs0 (ne_of_gt hQs))).add xi_continuous.continuousAt).sub
      (continuousAt_const.div continuousAt_id hs0)).continuousWithinAt
noncomputable def section13Qhat_minusMajorant_internal
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    QhatMinusMajorant (section13Qhat H) := by
  let h := section13QhatFirstCrossingData hH
  let h27 := section13Qhat_lemma1027AdjointRComparison hH
  exact qhatMinusMajorant_of_uniform_stationary h rfl h27 (by norm_num)
    (section13Qhat_normalizedMinusBase_continuousOn_compact hH (stationaryCutoff h27))
noncomputable def section13Qhat_cutoffMajorant_internal
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    CutoffMajorant (section13Qhat H) := by
  let Q := section13Qhat_minusMajorant_internal hH
  exact
    { xi := xi
      cMinus := Q.cMinus
      cutoff := Q.cutoff
      A := Q.A
      four_le_cutoff := Q.four_le_cutoff
      one_le_A := Q.one_le_A
      majorizes_log := Q.majorizes_log
      envelope_slope_nonpos := Q.envelope_slope_nonpos }
theorem moving_claim14_6_iii_of_section13HatSourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d Δ : ℝ} (hd : 0 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    Section13MajorantsFinal.MovingClaim146iiiConclusion H d Δ := by
  exact moving_claim14_6_iii_of_singleQhatMajorant hH hd hΔ0 hΔ1
    (section13Qhat_cutoffMajorant_internal hH)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio SourceClaim146AssemblyNext
private lemma shifted_slope_le_log
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 ≤ d) (ht : 0 < t) :
    perturbationSlope D d 1 t ≤
      (d + 1) * Real.log (1 + (t + 1) ^ d / Real.log D) := by
  let u : ℝ := (t + 1) ^ d / Real.log D
  have htp : 0 < t + 1 := by linarith
  have hu0 : 0 ≤ u :=
    div_nonneg (Real.rpow_nonneg htp.le _) hlog.le
  have hb : 0 < 1 + u := by linarith
  have hulog : u / (1 + u) ≤ Real.log (1 + u) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
    rw [Real.log_inv] at hi
    have heq : u / (1 + u) = 1 - (1 + u)⁻¹ := by
      field_simp [hb.ne']
      ring
    rw [heq]
    linarith
  have hpow : (t + 1) * (t + 1) ^ (d - 1) = (t + 1) ^ d := by
    calc
      (t + 1) * (t + 1) ^ (d - 1) =
          (t + 1) ^ (1 : ℝ) * (t + 1) ^ (d - 1) := by rw [Real.rpow_one]
      _ = (t + 1) ^ ((1 : ℝ) + (d - 1)) :=
        (Real.rpow_add htp _ _).symm
      _ = (t + 1) ^ d := by ring_nf
  have hnum :
      t * (d * (t + 1) ^ (d - 1) / Real.log D) ≤ d * u := by
    have hfac : 0 ≤ d * (t + 1) ^ (d - 1) / Real.log D :=
      div_nonneg (mul_nonneg hd (Real.rpow_nonneg htp.le _)) hlog.le
    calc
      t * (d * (t + 1) ^ (d - 1) / Real.log D) ≤
          (t + 1) * (d * (t + 1) ^ (d - 1) / Real.log D) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hfac
      _ = d * u := by
        dsimp [u]
        rw [show (t + 1) * (d * (t + 1) ^ (d - 1) / Real.log D) =
          d * ((t + 1) * (t + 1) ^ (d - 1)) / Real.log D by ring, hpow]
        ring
  have hterm :
      t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤
        d * (u / (1 + u)) := by
    rw [show d * (u / (1 + u)) = (d * u) / (1 + u) by ring]
    exact (div_le_div_iff_of_pos_right hb).2 hnum
  rw [perturbationSlope]
  change Real.log (1 + u) +
      t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤ _
  calc
    Real.log (1 + u) +
        t * (d * (t + 1) ^ (d - 1) / Real.log D) / (1 + u) ≤
      Real.log (1 + u) + d * (u / (1 + u)) := add_le_add_right hterm _
    _ ≤ Real.log (1 + u) + d * Real.log (1 + u) := by gcongr
    _ = (d + 1) * Real.log (1 + u) := by ring
private lemma both_slopes_le_ratio_coefficient
    {D d t : ℝ} (hlog : 0 < Real.log D) (hd : 0 < d)
    (ht : 0 < t) (hdt : d ≤ t) {ε : ℝ} (hε : ε = 0 ∨ ε = 1) :
    perturbationSlope D d ε t ≤
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
  rcases hε with rfl | rfl
  · have hs : perturbationSlope D d 0 t ≤
        (d + 1) * Real.log (1 + t ^ d / Real.log D) := by
      let z : ℝ := t ^ d / Real.log D
      have hz0 : 0 ≤ z := div_nonneg (Real.rpow_nonneg ht.le _) hlog.le
      have hb : 0 < 1 + z := by linarith
      have hzlog : z / (1 + z) ≤ Real.log (1 + z) := by
        have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hb)
        rw [Real.log_inv] at hi
        have heq : z / (1 + z) = 1 - (1 + z)⁻¹ := by
          field_simp [hb.ne']
          ring
        rw [heq]
        linarith
      have htpow : t * t ^ (d - 1) = t ^ d := by
        calc
          t * t ^ (d - 1) = t ^ (1 : ℝ) * t ^ (d - 1) := by rw [Real.rpow_one]
          _ = t ^ ((1 : ℝ) + (d - 1)) := (Real.rpow_add ht _ _).symm
          _ = t ^ d := by ring_nf
      have hterm : t * (d * t ^ (d - 1) / Real.log D) /
          (1 + t ^ d / Real.log D) = d * (z / (1 + z)) := by
        dsimp [z]
        rw [show t * (d * t ^ (d - 1) / Real.log D) =
          d * (t * t ^ (d - 1)) / Real.log D by ring, htpow]
        ring
      rw [perturbationSlope]
      simp only [add_zero]
      rw [hterm]
      calc
        Real.log (1 + z) + d * (z / (1 + z)) ≤
            Real.log (1 + z) + d * Real.log (1 + z) := by gcongr
        _ = (d + 1) * Real.log (1 + z) := by ring
    have hlogmax : Real.log (1 + t ^ d / Real.log D) ≤
        max 1 (Real.log (1 + t ^ d / Real.log D)) := le_max_right _ _
    have hd1 : 0 ≤ d + 1 := by linarith
    calc
      perturbationSlope D d 0 t ≤
          (d + 1) * Real.log (1 + t ^ d / Real.log D) := hs
      _ ≤ (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) :=
        mul_le_mul_of_nonneg_left hlogmax hd1
      _ ≤ 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by
        have hm0 : 0 ≤ max 1 (Real.log (1 + t ^ d / Real.log D)) :=
          zero_le_one.trans (le_max_left _ _)
        nlinarith
  · have hs := shifted_slope_le_log hlog hd.le ht
    have hshift := h2Sieve_shifted_log_le_two_max hlog hd ht hdt
    have hd1 : 0 ≤ d + 1 := by linarith
    calc
      perturbationSlope D d 1 t ≤
          (d + 1) * Real.log (1 + (t + 1) ^ d / Real.log D) := hs
      _ ≤ (d + 1) *
          (2 * max 1 (Real.log (1 + t ^ d / Real.log D))) :=
        mul_le_mul_of_nonneg_left hshift hd1
      _ = 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) := by ring
theorem moving_derivativeDDE_largeRange_of_section13HatSourceContract
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (Q : CutoffMajorant (section13Qhat H)) :
    ∃ M D₀ : ℝ, 1 < M ∧ 4 ≤ M ∧ 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      M ≤ sourceSigma D d ∧
      ∀ (sign : ErrorSign) (ε t : ℝ), (ε = 0 ∨ ε = 1) →
        M ≤ t → t ≤ sourceSigma D d →
        weightedHat H sign t * perturbationSlope D d ε t ≤
          t * H.T sign.opposite (t - 1) := by
  obtain ⟨M₀, hM₀, hratio₀⟩ :=
    exists_common_ratioOnSource_of_cutoffMajorants hH hd (fun _ => Q)
  let M : ℝ := max M₀ (max 4 d)
  have hM₀M : M₀ ≤ M := le_max_left _ _
  have hM1 : 1 < M := hM₀.trans_le hM₀M
  have hdM : d ≤ M := (le_max_right (4 : ℝ) d).trans (le_max_right M₀ _)
  have hratio : ∀ sign,
      Proposition131MovingDelayedCurrentRatioOnSource H sign d M := by
    intro sign
    exact proposition131MovingDelayedCurrentRatioOnSource_mono sign hd hM₀M
      (hratio₀ sign)
  obtain ⟨_, _, Dp, hDp, hratioD⟩ := hratio ErrorSign.plus
  obtain ⟨_, _, Dm, hDm, hratioDm⟩ := hratio ErrorSign.minus
  let D₀ : ℝ := max Dp Dm
  refine ⟨M, D₀, hM1, (le_max_left 4 d).trans (le_max_right M₀ _),
    hDp.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDpD : Dp ≤ D := (le_max_left Dp Dm).trans hD
  have hDmD : Dm ≤ D := (le_max_right Dp Dm).trans hD
  rcases hratioD D hDpD with ⟨hMσp, hp⟩
  rcases hratioDm D hDmD with ⟨hMσm, hm⟩
  refine ⟨hMσp, ?_⟩
  intro sign ε t hε hMt htσ
  have hD1 : 1 < D := hDp.trans_le hDpD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have ht : 0 < t := (zero_lt_one.trans hM1).trans_le hMt
  have hdt : d ≤ t := hdM.trans hMt
  have hW0 : 0 ≤ weightedHat H sign t := by
    exact mul_nonneg (sq_nonneg t) (hH.toSection13HatContract.positive sign t ht).le
  have hslope := both_slopes_le_ratio_coefficient hlog hd ht hdt hε
  have hmul : weightedHat H sign t * perturbationSlope D d ε t ≤
      2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
        weightedHat H sign t := by
    calc
      weightedHat H sign t * perturbationSlope D d ε t ≤
          weightedHat H sign t *
            (2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D))) :=
        mul_le_mul_of_nonneg_left hslope hW0
      _ = 2 * (d + 1) * max 1 (Real.log (1 + t ^ d / Real.log D)) *
          weightedHat H sign t := by ring
  by_cases hcut : t ≤ (Real.log D) ^ (1 / d)
  ·
    cases sign with
    | plus => exact hmul.trans (hp t hMt htσ)
    | minus => exact hmul.trans (hm t hMt htσ)
  ·
    have _habove : (Real.log D) ^ (1 / d) < t := lt_of_not_ge hcut
    cases sign with
    | plus => exact hmul.trans (hp t hMt htσ)
    | minus => exact hmul.trans (hm t hMt htσ)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology
open scoped Classical
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def compactDerivativeRatio
    (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
  (t * H.T sign.opposite (t - 1)) / weightedHat H sign t
lemma compactDerivativeRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (M : ℝ) :
    ContinuousOn (compactDerivativeRatio H sign) (Icc 2 M) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have htm0 : 0 < t - 1 := by linarith [ht.1]
  have hTt : ContinuousAt (H.T sign) t :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds ht0)
  have hTop : ContinuousAt (H.T sign.opposite) (t - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds htm0)
  have hshift : ContinuousAt (fun x : ℝ => H.T sign.opposite (x - 1)) t :=
    hTop.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hnum : ContinuousAt (fun x : ℝ => x * H.T sign.opposite (x - 1)) t :=
    continuousAt_id.mul hshift
  have hden : ContinuousAt (weightedHat H sign) t := by
    change ContinuousAt (fun x : ℝ => x ^ 2 * H.T sign x) t
    exact (continuousAt_id.pow 2).mul hTt
  have hden_ne : weightedHat H sign t ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt ht0))
      (ne_of_gt (hH.positive sign t ht0))
  exact (hnum.div hden hden_ne).continuousWithinAt
lemma compactDerivativeRatio_pos
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) {t : ℝ} (ht : 2 ≤ t) :
    0 < compactDerivativeRatio H sign t := by
  have ht0 : 0 < t := by linarith
  have htm0 : 0 < t - 1 := by linarith
  apply div_pos
  · exact mul_pos ht0 (hH.positive sign.opposite (t - 1) htm0)
  · dsimp [weightedHat]
    exact mul_pos (sq_pos_of_pos ht0) (hH.positive sign t ht0)
theorem exists_compactDerivativeRatio_bounds
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {M : ℝ} (hM : 3 ≤ M) :
    ∃ m B : ℝ, 0 < m ∧
      ∀ (sign : ErrorSign) (t : ℝ), t ∈ Icc 2 M →
        m ≤ compactDerivativeRatio H sign t ∧
          compactDerivativeRatio H sign t ≤ B := by
  have hne : (Icc (2 : ℝ) M).Nonempty := nonempty_Icc.mpr (by linarith)
  obtain ⟨tp, htp, hpmin⟩ := isCompact_Icc.exists_isMinOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.plus M)
  obtain ⟨tm, htm, hmmin⟩ := isCompact_Icc.exists_isMinOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.minus M)
  obtain ⟨up, hup, hpmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.plus M)
  obtain ⟨um, hum, hmmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (compactDerivativeRatio_continuousOn hH ErrorSign.minus M)
  let m := min (compactDerivativeRatio H ErrorSign.plus tp)
    (compactDerivativeRatio H ErrorSign.minus tm)
  let B := max (compactDerivativeRatio H ErrorSign.plus up)
    (compactDerivativeRatio H ErrorSign.minus um)
  have hmpos : 0 < m := lt_min
    (compactDerivativeRatio_pos hH ErrorSign.plus htp.1)
    (compactDerivativeRatio_pos hH ErrorSign.minus htm.1)
  refine ⟨m, B, hmpos, ?_⟩
  intro sign t ht
  cases sign with
  | plus =>
      exact ⟨(min_le_left _ _).trans (hpmin ht),
        (hpmax ht).trans (le_max_left _ _)⟩
  | minus =>
      exact ⟨(min_le_right _ _).trans (hmmin ht),
        (hmmax ht).trans (le_max_right _ _)⟩
theorem eventually_derivativeDDE_domination_on_compactRange
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d M : ℝ} (hd : 0 ≤ d) (hM : 3 ≤ M) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      ∀ (sign : ErrorSign) (ε t : ℝ),
        (ε = 0 ∨ ε = 1) → 2 + sign.epsilon < t → t ≤ M →
        weightedHat H sign t * perturbationSlope D d ε t ≤
          t * H.T sign.opposite (t - 1) := by
  obtain ⟨m, B, hm, hrange⟩ := exists_compactDerivativeRatio_bounds hH hM
  let C : ℝ := (1 + M * d) * (M + 1) ^ d
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  let X : ℝ := max 1 (C / m)
  let D₀ : ℝ := Real.exp X
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hD₀ : 1 < D₀ := by
    dsimp [D₀]
    exact Real.one_lt_exp_iff.mpr hX
  refine ⟨D₀, hD₀, ?_⟩
  intro D hD sign ε t hε ht hMt
  have hD1 : 1 < D := hD₀.trans_le hD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  have hXD : X ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hD1)).2
    simpa [D₀] using hD
  have hCm : C / m ≤ Real.log D := (le_max_right _ _).trans hXD
  have hCle : C ≤ m * Real.log D := by
    simpa [mul_comm] using (div_le_iff₀ hm).mp hCm
  have hslope : perturbationSlope D d ε t ≤ m := by
    have hε0 : 0 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
    have hε1 : ε ≤ 1 := by rcases hε with rfl | rfl <;> norm_num
    have ht1 : 1 ≤ t := by
      cases sign <;> simp [ErrorSign.epsilon] at ht <;> linarith
    have hs := perturbationSlope_le hlog hd ht1 hMt hε0 hε1
    have hfrac : C / Real.log D ≤ m := (div_le_iff₀ hlog).2 (by
      simpa [mul_comm] using hCle)
    exact hs.trans (by simpa [C] using hfrac)
  have ht2 : 2 ≤ t := by
    cases sign <;> simp [ErrorSign.epsilon] at ht <;> linarith
  have hratio := (hrange sign t ⟨ht2, hMt⟩).1
  have hsratio : perturbationSlope D d ε t ≤
      compactDerivativeRatio H sign t := hslope.trans hratio
  have ht0 : 0 < t := by linarith
  have hWpos : 0 < weightedHat H sign t := by
    dsimp [weightedHat]
    exact mul_pos (sq_pos_of_pos ht0) (hH.positive sign t ht0)
  calc
    weightedHat H sign t * perturbationSlope D d ε t ≤
        weightedHat H sign t * compactDerivativeRatio H sign t :=
      mul_le_mul_of_nonneg_left hsratio hWpos.le
    _ = t * H.T sign.opposite (t - 1) := by
      dsimp [compactDerivativeRatio]
      field_simp [ne_of_gt hWpos]
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim14_6_i_of_explicit_derivative_domination
    {H : Section13HatLayers} {β D d σ : ℝ}
    (hH : Section13HatContract H β)
    (hlog : 0 < Real.log D)
    (hdom : ∀ (sign : ErrorSign) (ε t : ℝ),
      (ε = 0 ∨ ε = 1) → β + sign.epsilon < t → t < σ →
      weightedHat H sign t * perturbationSlope D d ε t ≤
        t * H.T sign.opposite (t - 1)) :
    Claim14_6_MonotoneLambdaPremise H D d σ := by
  unfold Claim14_6_MonotoneLambdaPremise
  rw [hH.betaHat_eq]
  intro sign ε hε
  have hε0 : 0 ≤ ε := by rcases hε with rfl | rfl <;> norm_num
  have hleft : 1 < β + sign.epsilon := by
    have he : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
    linarith [hH.beta_gt_one]
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · have hp : ContinuousOn (perturbation D d ε)
        (Icc (β + sign.epsilon) σ) := by
      intro t ht
      have ht0 : 0 < t := (zero_lt_one.trans hleft).trans_le ht.1
      exact (hasDerivAt_perturbation (d := d) hlog
        (add_pos_of_pos_of_nonneg ht0 hε0)).continuousAt.continuousWithinAt
    have hw : ContinuousOn (weightedHat H sign)
        (Icc (β + sign.epsilon) σ) :=
      (continuousOn_id.pow 2).mul ((hH.continuous sign).mono (by
        intro t ht
        exact (zero_lt_one.trans hleft).trans_le ht.1))
    have hfun : lambda H sign D d ε =
        fun x => perturbation D d ε x * weightedHat H sign x := by
      funext x
      exact lambda_eq_perturb_mul_weightedHat H sign D d ε x
    rw [hfun]
    exact hp.mul hw
  · intro t ht
    have htI : t ∈ Icc (β + sign.epsilon) σ := interior_subset ht
    have htstrict : β + sign.epsilon < t := by
      rw [interior_Icc] at ht
      exact ht.1
    have ht0 : 0 < t := (zero_lt_one.trans hleft).trans htstrict
    exact (hasDerivAt_lambda_of_contract hH sign hlog
      (add_pos_of_pos_of_nonneg ht0 hε0) htstrict).differentiableAt.differentiableWithinAt
  · intro t ht
    have htstrict : β + sign.epsilon < t := by
      rw [interior_Icc] at ht
      exact ht.1
    have htupper : t < σ := by
      rw [interior_Icc] at ht
      exact ht.2
    have ht0 : 0 < t := (zero_lt_one.trans hleft).trans htstrict
    have hte : 0 < t + ε := add_pos_of_pos_of_nonneg ht0 hε0
    have hp0 : 0 ≤ perturbation D d ε t := by
      apply Real.rpow_nonneg
      have hu : 0 ≤ (t + ε) ^ d / Real.log D :=
        div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
      linarith
    rw [(hasDerivAt_lambda_of_contract hH sign hlog hte htstrict).deriv]
    change perturbation D d ε t *
      (weightedHat H sign t * perturbationSlope D d ε t -
        t * H.T sign.opposite (t - 1)) ≤ 0
    exact mul_nonpos_of_nonneg_of_nonpos hp0 (sub_nonpos.mpr
      (hdom sign ε t hε htstrict htupper))
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly CutoffCorrectedRatio
def MovingDerivativeDDECertificateOnSource
    (H : Section13HatLayers) (d : ℝ) : Prop :=
  ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
    4 ≤ sourceSigma D d ∧
    ∀ (sign : ErrorSign) (ε t : ℝ),
      (ε = 0 ∨ ε = 1) → 2 + sign.epsilon < t →
      t < sourceSigma D d →
      weightedHat H sign t * perturbationSlope D d ε t ≤
        t * H.T sign.opposite (t - 1)
private lemma corrected_lambda_nonneg
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {D d : ℝ} (hD : 1 < D) (sign : ErrorSign) {t : ℝ} (ht : 0 < t) :
    0 ≤ lambda H sign D d 1 t := by
  rw [lambda_eq_perturb_mul_weightedHat]
  apply mul_nonneg
  · apply Real.rpow_nonneg
    have hu : 0 ≤ (t + 1) ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_pos hD).le
    linarith
  · exact mul_nonneg (sq_nonneg t) (hH.positive sign t ht).le
theorem eventually_claim14_6_i_ii_at_sourceSigma_of_derivativeDDE
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {d Δ : ℝ} (hd1 : 1 < d) (hΔ : -1 < Δ)
    (hcert : MovingDerivativeDDECertificateOnSource H d) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) := by
  rcases hcert with ⟨Da, hDa, hcert⟩
  let ρ : ℝ := (1 + Δ) / 12
  let C : ℝ := (1 + 4 * d) * 5 ^ d
  have hρ : 0 < ρ := by
    dsimp [ρ]
    have : 0 < 1 + Δ := by linarith
    exact div_pos this (by norm_num)
  have hC : 0 ≤ C := by
    dsimp [C]
    have hfactor : 0 ≤ 1 + 4 * d := by linarith
    exact mul_nonneg hfactor (Real.rpow_nonneg (by norm_num) _)
  let X : ℝ := max 1 (C / ρ)
  let Db : ℝ := Real.exp X
  have hX : 0 < X := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hDb : 1 < Db := by
    dsimp [Db]
    exact Real.one_lt_exp_iff.mpr hX
  let D₀ : ℝ := max Da Db
  refine ⟨D₀, hDa.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDaD : Da ≤ D := (le_max_left Da Db).trans hD
  have hDbD : Db ≤ D := (le_max_right Da Db).trans hD
  have hD1 : 1 < D := hDa.trans_le hDaD
  have hlog : 0 < Real.log D := Real.log_pos hD1
  rcases hcert D hDaD with ⟨hσ4, hdom⟩
  have hXD : X ≤ Real.log D := by
    apply (Real.le_log_iff_exp_le (zero_lt_one.trans hD1)).2
    simpa [Db] using hDbD
  have hClog : C ≤ ρ * Real.log D := by
    have hCrho : C / ρ ≤ X := le_max_right _ _
    have := hCrho.trans hXD
    simpa [mul_comm] using (div_le_iff₀ hρ).mp this
  have hi : Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) :=
    claim14_6_i_of_explicit_derivative_domination hH hlog hdom
  have hi' := hi
  unfold Claim14_6_MonotoneLambdaPremise at hi'
  rw [hH.betaHat_eq] at hi'
  refine ⟨hi, ?_⟩
  unfold Claim14_6_MonotoneQPremise
  rw [hH.betaHat_eq]
  intro sign
  cases sign with
  | plus =>
      have hshift : AntitoneOn
          (fun t => lambda H ErrorSign.minus D d 1 (t - 1))
          (Ioc (2 + 1) (sourceSigma D d)) := by
        intro x hx y hy hxy
        apply hi' ErrorSign.minus 1 (Or.inr rfl)
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hx.1]
          · linarith [hx.2]
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hy.1]
          · linarith [hy.2]
        · linarith
      apply qD_mul_antitoneOn_of_shifted_lambda H ErrorSign.plus D d Δ hΔ.le
        (S := Ioc (2 + 1) (sourceSigma D d))
      · intro t ht
        change 1 < t
        have ht3 : 3 < t := by norm_num at ht ⊢; exact ht.1
        linarith
      · exact hshift
      · intro t ht
        exact corrected_lambda_nonneg hH hD1 ErrorSign.minus (by linarith [ht.1])
  | minus =>
      have hlargeFixed : (1 + 4 * d) * (4 + 1) ^ d ≤ ρ * Real.log D := by
        norm_num [C] at hClog ⊢
        exact hClog
      have hshortFixed : ρ * (4 * (4 - 1)) ≤ 1 + Δ := by
        dsimp [ρ]
        ring_nf
        exact le_rfl
      have hlow : AntitoneOn
          (fun t => qD H ErrorSign.plus D d Δ t * t) (Ioc 2 4) := by
        exact qD_mul_antitoneOn_short_minus
          (H := H) (β := 2) (D := D) (d := d) (Δ := Δ)
          (τ := 4) (σ := 4) (ρ := ρ) hH (by linarith) hΔ.le hρ hlog
          hlargeFixed (by norm_num) (by norm_num) le_rfl hshortFixed
      have hshift : AntitoneOn
          (fun t => lambda H ErrorSign.plus D d 1 (t - 1))
          (Icc 4 (sourceSigma D d)) := by
        intro x hx y hy hxy
        apply hi' ErrorSign.plus 1 (Or.inr rfl)
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hx.1]
          · linarith [hx.2]
        · constructor
          · simp [ErrorSign.epsilon]; linarith [hy.1]
          · linarith [hy.2]
        · linarith
      have hhigh : AntitoneOn
          (fun t => qD H ErrorSign.plus D d Δ t * t)
          (Icc 4 (sourceSigma D d)) := by
        apply qD_mul_antitoneOn_of_shifted_lambda H ErrorSign.minus D d Δ hΔ.le
        · intro t ht
          change 1 < t
          have ht4 : 4 ≤ t := ht.1
          linarith
        · exact hshift
        · intro t ht
          exact corrected_lambda_nonneg hH hD1 ErrorSign.plus (by linarith [ht.1])
      intro x hx y hy hxy
      simp [ErrorSign.epsilon] at hx hy
      by_cases hy4 : y ≤ 4
      · exact hlow ⟨hx.1, hxy.trans hy4⟩ ⟨hy.1, hy4⟩ hxy
      · have h4y : 4 ≤ y := (lt_of_not_ge hy4).le
        by_cases hx4 : x ≤ 4
        · exact (hhigh ⟨le_rfl, hσ4⟩ ⟨h4y, hy.2⟩ h4y).trans
            (hlow ⟨hx.1, hx4⟩ ⟨by norm_num, le_rfl⟩ hx4)
        · exact hhigh ⟨(lt_of_not_ge hx4).le, hx.2⟩ ⟨h4y, hy.2⟩ hxy
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
open SwitchingPrinciple.SuzukiLemma144KappaOne.BridgeAssembly
open SwitchingPrinciple.SuzukiLemma144KappaOne.CutoffCorrectedRatio
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
theorem derivativeDDECertificateOnSource_of_singleQhatMajorant
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    {d : ℝ} (hd : 0 < d)
    (Q : CutoffMajorant (section13Qhat H)) :
    MovingDerivativeDDECertificateOnSource H d := by
  obtain ⟨M, Dl, hM1, hM4, hDl, hlarge⟩ :=
    moving_derivativeDDE_largeRange_of_section13HatSourceContract hH hd Q
  obtain ⟨Dc, hDc, hcompact⟩ :=
    eventually_derivativeDDE_domination_on_compactRange
      (M := M) hH.toSection13HatContract hd.le (by linarith [hM4])
  let D₀ : ℝ := max Dl Dc
  refine ⟨D₀, hDl.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hDlD : Dl ≤ D := (le_max_left Dl Dc).trans hD
  have hDcD : Dc ≤ D := (le_max_right Dl Dc).trans hD
  rcases hlarge D hDlD with ⟨hMσ, hlargeD⟩
  refine ⟨hM4.trans hMσ, ?_⟩
  intro sign ε t hε ht htσ
  by_cases htM : t ≤ M
  · exact hcompact D hDcD sign ε t hε ht htM
  · exact hlargeD sign ε t hε (le_of_not_ge htM) htσ.le
theorem eventually_claim14_6_full_internal_at_sourceSigma
    {H : Section13HatLayers} {d Δ : ℝ}
    (hH : Section13HatSourceContract H) (hd1 : 1 < d)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
    ∃ D₀ : ℝ, 1 < D₀ ∧ ∀ D : ℝ, D₀ ≤ D →
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) ∧
      (∀ (sign : ErrorSign) (s : ℝ),
        2 + sign.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d, qD H sign.opposite D d Δ t) <
          (1 - 1 / sourceSigma D d) ^ (1 - Δ) *
            lambda H sign D d 0 s) := by
  let Q : CutoffMajorant (section13Qhat H) :=
    section13Qhat_cutoffMajorant_internal hH
  have hcert : MovingDerivativeDDECertificateOnSource H d :=
    derivativeDDECertificateOnSource_of_singleQhatMajorant hH (by linarith) Q
  obtain ⟨D12, hD12, h12⟩ :=
    eventually_claim14_6_i_ii_at_sourceSigma_of_derivativeDDE
      hH.toSection13HatContract hd1 (by linarith) hcert
  obtain ⟨D3, hD3, h3⟩ :=
    moving_claim14_6_iii_of_section13HatSourceContract
      (d := d) (Δ := Δ) hH (by linarith) hΔ0 hΔ1
  let D₀ : ℝ := max D12 D3
  refine ⟨D₀, hD12.trans_le (le_max_left _ _), ?_⟩
  intro D hD
  have hD12D : D12 ≤ D := (le_max_left D12 D3).trans hD
  have hD3D : D3 ≤ D := (le_max_right D12 D3).trans hD
  exact ⟨(h12 D hD12D).1, (h12 D hD12D).2, h3 D hD3D⟩
end SwitchingPrinciple.SuzukiLemma144KappaOne
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
open Asymptotics
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Claim145SmallDCaseAScalarComparison
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C145 K C1 ΘK : ℝ) : Prop :=
  ∀ (n q p : ℕ) (x : ℝ), 2 ≤ q →
    p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
    Real.log (q : ℝ) ≤ C1 * K ^ ΘK →
    suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
          ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
        Real.exp (suzukiSourceL (p : ℝ) K) ≤
      C145 * claim14_5Scale S H n (q : ℝ) d Δ
        (sourceSigma (q : ℝ) d) K x
theorem sourceSigma_pos_of_nat_two_le
    {q : ℕ} {d : ℝ} (hq : 2 ≤ q) :
    0 < sourceSigma (q : ℝ) d := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have harg : 0 < 27 * (q : ℝ) := by positivity
  have hexp : Real.exp 1 < 27 * (q : ℝ) := by
    refine Real.exp_one_lt_d9.trans ?_
    have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  have honeLog : 1 < Real.log (27 * (q : ℝ)) :=
    (Real.lt_log_iff_exp_lt harg).2 hexp
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos hlogq _) (Real.log_pos honeLog)
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def ActualClaim145BoundAt
    (S : BoundingSieve) (H : Section13HatLayers)
    (N D : ℕ) (d Δ K s C145 : ℝ) : Prop :=
  suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    C145 * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s
theorem claim14_5Scale_nonneg_on_source_domain
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s : ℝ}
    (hH : Section13HatSourceContract H) (hD : 2 ≤ D) (hs : 2 ≤ s) :
    0 ≤ claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s := by
  have hD1 : (1 : ℝ) < (D : ℝ) := by
    exact_mod_cast (show 1 < D by omega)
  have hlogD : 0 < Real.log (D : ℝ) := Real.log_pos hD1
  have hσ : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hs0 : 0 < s := by linarith
  have hV : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    simpa only [claim14_5VProduct, suzukiVProduct] using
      (suzukiVProduct_pos S (D : ℝ)).le
  have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
    errorEnvelope_nonneg H N hD1 hs0.le
      (hH.toSection13HatContract.positive _ s hs0).le
  unfold claim14_5Scale
  positivity
theorem ActualClaim145BoundAt.mono_constant
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s C C' : ℝ}
    (hH : Section13HatSourceContract H) (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hCC' : C ≤ C')
    (h : ActualClaim145BoundAt S H N D d Δ K s C) :
    ActualClaim145BoundAt S H N D d Δ K s C' := by
  exact h.trans (mul_le_mul_of_nonneg_right hCC'
    (claim14_5Scale_nonneg_on_source_domain S H hH hD hs))
def Claim145CaseABoundedKClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    2 ≤ K → K ≤ K0 → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA
def Claim145CaseALargeKLowSClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    K0 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → s ≤ Real.sqrt K / Real.log K →
    Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA
def Claim145CaseALargeKHighSClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ C1 Θ K0 CA : ℝ) : Prop :=
  ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
    K0 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
    Real.log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s CA
theorem claim145_caseA_closed_of_boundedK_lowS_highS
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ K0 CA : ℝ}
    (hbounded : Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA)
    (hlow : Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA)
    (hhigh : Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA) :
    ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      ActualClaim145BoundAt S H N D d Δ K s CA := by
  intro K N D s hK hlocal hD hs hsmall
  by_cases hKK0 : K ≤ K0
  · exact hbounded K N D s hK hKK0 hlocal hD hs hsmall
  · have hK0K : K0 ≤ K := (lt_of_not_ge hKK0).le
    rcases le_total s (Real.sqrt K / Real.log K) with hlowS | hhighS
    · exact hlow K N D s hK0K hlocal hD hs hlowS hsmall
    · exact hhigh K N D s hK0K hlocal hD hs hhighS hsmall
def Claim145CaseBClosed
    (S : BoundingSieve) (H : Section13HatLayers)
    (d Δ Θ C1min CB : ℝ) : Prop :=
  ∀ (C1 K : ℝ) (N D : ℕ) (s : ℝ),
    C1min ≤ C1 → 2 ≤ K → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 2 ≤ s → C1 * K ^ Θ < Real.log (D : ℝ) →
    sourceSigma (D : ℝ) d ≤ s →
    ActualClaim145BoundAt S H N D d Δ K s CB
theorem claim145_actual_of_source_disjunction
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ C1min CA CB K s : ℝ} {N D : ℕ}
    (hH : Section13HatSourceContract H)
    (hC1 : C1min ≤ C1) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hA : ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      2 ≤ D → 2 ≤ s → Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      ActualClaim145BoundAt S H N D d Δ K s CA)
    (hB : Claim145CaseBClosed S H d Δ Θ C1min CB)
    (hregime : Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) :
    ActualClaim145BoundAt S H N D d Δ K s (max CA CB) := by
  rcases hregime with hsmall | hlargeS
  · exact (hA K N D s hK hlocal hD hs hsmall).mono_constant
      S H hH hD hs (le_max_left _ _)
  · by_cases hsmall : Real.log (D : ℝ) ≤ C1 * K ^ Θ
    · exact (hA K N D s hK hlocal hD hs hsmall).mono_constant
        S H hH hD hs (le_max_left _ _)
    · have hlargeD : C1 * K ^ Θ < Real.log (D : ℝ) := lt_of_not_ge hsmall
      exact (hB C1 K N D s hC1 hK hlocal hD hs hlargeD hlargeS).mono_constant
        S H hH hD hs (le_max_right _ _)
theorem claim145_actual_of_closed_source_branches
    (S : BoundingSieve) (H : Section13HatLayers)
    {d Δ C1 Θ K0 C1min CA CB K s : ℝ} {N D : ℕ}
    (hH : Section13HatSourceContract H)
    (hC1 : C1min ≤ C1) (hK : 2 ≤ K)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hbounded : Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA)
    (hlow : Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA)
    (hhigh : Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA)
    (hB : Claim145CaseBClosed S H d Δ Θ C1min CB)
    (hregime : Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) :
    ActualClaim145BoundAt S H N D d Δ K s (max CA CB) := by
  apply claim145_actual_of_source_disjunction S H hH hC1 hK hlocal hD hs
    (claim145_caseA_closed_of_boundedK_lowS_highS S H hbounded hlow hhigh)
    hB hregime
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Finset Topology
open Asymptotics Real
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_caseB_uniform_in_S
    (H : Section13HatLayers)
    {d Δ Θ : ℝ}
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ S : BoundingSieve,
        Claim145CaseBClosed S H d Δ Θ C1min CB := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C, M, _hC, hM3, hprop⟩
  have hβ : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have hd7 : 7 < d := by
    have hfrac : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hβ]
      nlinarith
    exact hfrac.trans_lt hd
  have hd0 : 0 < d := by linarith
  let a : ℝ := 1 / d
  have ha : 0 < a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ d by linarith)
    simpa using h
  have hdom : ∀ᶠ x : ℝ in atTop, 2 * (Real.log x) ^ 2 ≤ x ^ a := by
    simpa only [Real.rpow_two] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow 2 2 ha
  obtain ⟨X, hX⟩ := eventually_atTop.1 hdom
  let r0 : ℝ := (C + 2 + Real.log 2) / (d - 4)
  let C_bound := |Real.log (1 + 1 / Real.log 2)| + 2 * |Real.log (Real.log 2)|
  let C_q0 := max 6 (max (C_bound + 2) (max (C_bound + 9) (Real.exp 1 + 2)))
  let C1min := max (Real.exp (max M (max (Real.exp r0) C_q0))) (max X (max 2 (Real.log 27)))
  have hC1min_pos : 0 < C1min := by
    dsimp [C1min]
    have : 0 < Real.exp (max M (max (Real.exp r0) C_q0)) := Real.exp_pos _
    exact this.trans_le (le_max_left _ _)
  refine ⟨C1min, 1, hC1min_pos, zero_lt_one, ?_⟩
  intro S C1 K N D s hC1min_C1 hK hlocal hD hs hC1_K_Theta hsigma
  have hDreal : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hD1 : 1 < D := by omega
  have hKpos : 0 < K := by linarith
  have hC145 : 0 ≤ (1 : ℝ) := zero_le_one
  have hDpos : 0 < (D : ℝ) := by linarith
  let D_real : ℝ := D
  let C145 : ℝ := 1
  let x : ℝ := Real.log D_real
  let q : ℝ := Real.log x
  let ell : ℝ := Real.log (Real.log (27 * D_real))
  let σ : ℝ := sourceSigma D_real d
  let L : ℝ := suzukiSourceL D_real K
  let u : ℝ := s / σ
  let b : ℝ := 1 + s ^ d / x
  have h_x_lower : C1min ≤ x := by
    have h_K_pow : 1 ≤ K ^ Θ := by
      have : (1:ℝ) ≤ K := by linarith
      exact Real.one_le_rpow this (by linarith)
    calc C1min ≤ C1min * 1 := by rw [mul_one]
      _ ≤ C1 * 1 := mul_le_mul_of_nonneg_right hC1min_C1 zero_le_one
      _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left h_K_pow (hC1min_pos.le.trans hC1min_C1)
      _ ≤ x := hC1_K_Theta.le
  have hxX : X ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans h_x_lower)
  have hxrest : max 2 (Real.log 27) ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans h_x_lower)
  have hx2 : 2 ≤ x := (le_max_left 2 _).trans hxrest
  have hx27 : Real.log 27 ≤ x := (le_max_right 2 _).trans hxrest
  have hx : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hq_lower : max M (max (Real.exp r0) C_q0) ≤ q := by
    have h_exp : Real.exp (max M (max (Real.exp r0) C_q0)) ≤ x := (le_max_left _ _).trans h_x_lower
    exact (Real.le_log_iff_exp_le hx).mpr h_exp
  have hMq : M ≤ q := (le_max_left _ _).trans hq_lower
  have hqM : max M 0 ≤ q := max_le hMq (by linarith [hM3])
  have hlog27D : Real.log (27 * D_real) = Real.log 27 + x := by
    dsimp [x, D_real]
    have : (27:ℝ) ≠ 0 := by norm_num
    have : (D_real:ℝ) ≠ 0 := by positivity
    rw [Real.log_mul (by norm_num) (by positivity)]
  have hinnerLower : x ≤ Real.log (27 * D_real) := by
    rw [hlog27D]
    exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
  have hq_ell : q ≤ ell := by
    dsimp [q, ell]
    exact Real.log_le_log hx hinnerLower
  have hq : 0 < q := by
    exact (Real.exp_pos r0).trans_le
      ((le_max_left (Real.exp r0) C_q0).trans
        ((le_max_right M (max (Real.exp r0) C_q0)).trans hq_lower))
  have hr0_q : Real.exp r0 ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq_lower)
  have hr : r0 ≤ Real.log q := (Real.le_log_iff_exp_le hq).mpr hr0_q
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := -Real.log (Real.log 2) + Real.log (1 + K / Real.log 2)
  let A : ℝ := (1 / Real.log 2) * (1 + K / Real.log 2)
  let Q : ℝ := 1 / A
  have hQ_pos : 0 < Q := by positivity
  have hApos : 0 < A := by
    dsimp [A]
    positivity
  let q0 : ℝ := max 6 (max (|B| + 2) (max (9 + |Real.log Q|) (Real.exp 1 + 2)))
  have hB_bound : |B| ≤ Real.log K +
      (|Real.log (1 + 1 / Real.log 2)| + 2 * |Real.log (Real.log 2)|) := by
    simpa [B, add_assoc] using abs_B_bound K hK
  have hlogQ_bound : |Real.log Q| ≤ Real.log K +
      (|Real.log (1 + 1 / Real.log 2)| + 2 * |Real.log (Real.log 2)|) := by
    have hdenpos : 0 < 1 + K / Real.log 2 := by positivity
    change |Real.log (1 / ((1 / Real.log 2) *
      (1 + K / Real.log 2)))| ≤ _
    rw [show (1 / ((1 / Real.log 2) * (1 + K / Real.log 2)) : ℝ) =
      Real.log 2 / (1 + K / Real.log 2) by
        field_simp [ne_of_gt hlog2, ne_of_gt hdenpos]]
    simpa [add_assoc] using abs_logQ_bound K hK
  have h_q0_bound : q0 ≤ Θ * Real.log K + C_q0 :=
    q0_bound K hK Θ hTheta hB_bound hlogQ_bound
  have h_Cq0_q : C_q0 ≤ q := (le_max_right (Real.exp r0) C_q0).trans ((le_max_right M (max (Real.exp r0) C_q0)).trans hq_lower)
  have hq_q0 : q0 ≤ q := by
    calc q0 ≤ Θ * Real.log K + C_q0 := h_q0_bound
      _ = Real.log (K ^ Θ) + C_q0 := by rw [Real.log_rpow (by linarith) Θ]
      _ ≤ Real.log (K ^ Θ) + Real.log C1 := by
        have : C_q0 ≤ Real.log C1min := by
          have h_exp : Real.exp C_q0 ≤ C1min := by
            calc Real.exp C_q0 ≤ Real.exp (max M (max (Real.exp r0) C_q0)) := Real.exp_le_exp.mpr ((le_max_right _ _).trans (le_max_right _ _))
              _ ≤ C1min := le_max_left _ _
          exact (Real.le_log_iff_exp_le hC1min_pos).mpr h_exp
        have : C_q0 ≤ Real.log C1 := this.trans (Real.log_le_log hC1min_pos hC1min_C1)
        linarith
      _ = Real.log (C1 * K ^ Θ) := by
        have hC1pos : 0 < C1 := hC1min_pos.trans_le hC1min_C1
        have hKpowpos : 0 < K ^ Θ := Real.rpow_pos_of_pos hKpos Θ
        rw [Real.log_mul (ne_of_gt hC1pos) (ne_of_gt hKpowpos)]
        ring
      _ ≤ Real.log x := by
        have hC1pos : 0 < C1 := hC1min_pos.trans_le hC1min_C1
        have hKpowpos : 0 < K ^ Θ := Real.rpow_pos_of_pos hKpos Θ
        exact Real.log_le_log (mul_pos hC1pos hKpowpos) hC1_K_Theta.le
      _ = q := rfl
  have hq4 : 4 ≤ q := by
    dsimp [q0] at hq_q0
    exact (show (4:ℝ) ≤ 6 by norm_num).trans ((le_max_left 6 _).trans hq_q0)
  have hqB : |B| + 2 ≤ q := (le_max_left _ _).trans ((le_max_right 6 _).trans hq_q0)
  have hqQ : 9 + |Real.log Q| ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 6 _).trans hq_q0))
  have hqe : Real.exp 1 + 2 ≤ q := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right 6 _).trans hq_q0))
  have hinnerUpper : Real.log (27 * D_real) ≤ 2 * x := by
    rw [hlog27D]
    linarith
  have hinnerPos : 0 < Real.log (27 * D_real) := hx.trans_le hinnerLower
  have hellLower : q ≤ ell := hq_ell
  have hellUpper : ell ≤ 2 * q := by
    have h := Real.log_le_log hinnerPos hinnerUpper
    have hlog2leq : Real.log 2 ≤ q := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    dsimp [q] at hlog2leq
    dsimp [ell, q]
    linarith
  have hell : 0 < ell := hq.trans_le hellLower
  have hxa1 : 1 ≤ x ^ a := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      hx1 ha.le
  have hxale : x ^ a ≤ x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1 ha1
  have hσdef : σ = x ^ a * ell := by rfl
  have hσLower : x ^ a * q ≤ σ := by
    rw [hσdef]
    exact mul_le_mul_of_nonneg_left hellLower (Real.rpow_nonneg hx.le _)
  have hσUpper : σ ≤ 2 * x * q := by
    rw [hσdef]
    calc
      x ^ a * ell ≤ x * (2 * q) := mul_le_mul hxale hellUpper hell.le hx.le
      _ = 2 * x * q := by ring
  have hσ4 : 4 ≤ σ := by
    calc 4 ≤ q := hq4
      _ ≤ x ^ a * q := le_mul_of_one_le_left hq.le hxa1
      _ ≤ σ := hσLower
  have hσpos : 0 < σ := by linarith
  have hsigma : σ ≤ s := by simpa [σ] using hsigma
  have hs4 : 4 ≤ s := hσ4.trans hsigma
  have hspos : 0 < s := by linarith
  have hu1 : 1 ≤ u := by
    dsimp [u]
    exact (le_div_iff₀ hσpos).2 (by simpa using hsigma)
  have hupos : 0 < u := zero_lt_one.trans_le hu1
  have hsu : s = σ * u := by
    dsimp [u]
    field_simp [ne_of_gt hσpos]
  have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlogu_le : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hupos
  have hlogsSplit : Real.log s = Real.log σ + Real.log u := by
    rw [hsu, Real.log_mul (ne_of_gt hσpos) (ne_of_gt hupos)]
  have hLdef : L = q + B := by
    dsimp [L, q, x, B, suzukiSourceL]
    rw [Real.log_div (ne_of_gt hx) (ne_of_gt hlog2)]
    ring
  have hL : 1 ≤ L := by
    rw [hLdef]
    have hnegB : -|B| ≤ B := neg_abs_le B
    linarith
  have hLsq : L ≤ q ^ 2 := by
    rw [hLdef]
    have hBabs : B ≤ |B| := le_abs_self B
    nlinarith only [hqB, hBabs, sq_nonneg (q - 1)]
  have hdomx : 2 * q ^ 2 ≤ x ^ a := by
    simpa [q] using hX x hxX
  have habsorbσ : q ^ 2 + 9 * q + |Real.log Q| ≤ σ := by
    have htail : 9 * q + |Real.log Q| ≤ q ^ 2 := by
      have habs : 0 ≤ |Real.log Q| := abs_nonneg _
      nlinarith only [hqQ, hq4, habs]
    have hxa_le_σ : x ^ a ≤ σ := by
      calc
        x ^ a ≤ x ^ a * q :=
          le_mul_of_one_le_right (Real.rpow_nonneg hx.le a) (by linarith only [hq4])
        _ ≤ σ := hσLower
    calc
      q ^ 2 + 9 * q + |Real.log Q| ≤ 2 * q ^ 2 := by linarith only [htail]
      _ ≤ x ^ a := hdomx
      _ ≤ σ := hxa_le_σ
  have hsourceσ : Real.exp 1 * L ≤ σ - 2 := by
    have hsigStrong : Real.exp 1 * q ^ 2 + 2 ≤ 2 * q ^ 3 := by
      have hepos := Real.exp_pos 1
      nlinarith only [hq4, hepos, sq_nonneg q,
        mul_nonneg (sq_nonneg q) (sub_nonneg.mpr hqe)]
    have htwoq3 : 2 * q ^ 3 ≤ σ := by
      have hmul := mul_le_mul_of_nonneg_right hdomx hq.le
      calc
        2 * q ^ 3 = (2 * q ^ 2) * q := by ring
        _ ≤ x ^ a * q := hmul
        _ ≤ σ := hσLower
    linarith only [hsigStrong, htwoq3,
      mul_le_mul_of_nonneg_left hLsq (Real.exp_pos 1).le]
  have hsource : Real.exp 1 * L ≤ s - 2 := by linarith only [hsourceσ, hsigma]
  have hlogsσ : Real.log σ ≤ 3 * q := by
    have hboundpos : 0 < 2 * x * q := by positivity
    have h := Real.log_le_log hσpos hσUpper
    rw [Real.log_mul (by positivity : (2 * x : ℝ) ≠ 0) (ne_of_gt hq),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
    have hlog2le : Real.log 2 ≤ q := by
      exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
    have hlogqle : Real.log q ≤ q := (Real.log_le_sub_one_of_pos hq).trans (by linarith)
    change Real.log σ ≤ Real.log 2 + q + Real.log q at h
    linarith only [h, hlog2le, hlogqle]
  have hloglog3σ : Real.log (Real.log (3 * σ)) ≤ 2 * Real.log q := by
    have hinner : Real.log (3 * σ) ≤ q ^ 2 := by
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hσpos.ne']
      have hlog3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      nlinarith only [hlogsσ, hlog3, hq4, sq_nonneg (q - 2)]
    have hinnerpos : 0 < Real.log (3 * σ) := Real.log_pos (by linarith only [hσ4])
    have hh := Real.log_le_log hinnerpos hinner
    simpa only [Real.log_pow, Nat.cast_ofNat] using hh
  have hlogL : Real.log L ≤ 2 * Real.log q := by
    have hq2pos : 0 < q ^ 2 := sq_pos_of_pos hq
    have h := Real.log_le_log (by linarith : 0 < L) hLsq
    rw [Real.log_pow] at h
    simpa using h
  have hconst : C + 2 + Real.log 2 ≤ (d - 4) * Real.log q := by
    have hd4 : 0 < d - 4 := by linarith
    dsimp only [r0] at hr
    simpa only [mul_comm] using (div_le_iff₀ hd4).mp hr
  have habsorb : L + 2 * Real.log s + 3 * q + |Real.log Q| ≤ s := by
    have hbase : L + 2 * Real.log σ + 3 * q + |Real.log Q| ≤ σ := by
      linarith only [hLsq, hlogsσ, habsorbσ]
    rw [hlogsSplit]
    have hlogtransport : 2 * Real.log u ≤ 2 * (u - 1) :=
      mul_le_mul_of_nonneg_left hlogu_le (by norm_num)
    have hscale : 2 * (u - 1) ≤ σ * (u - 1) :=
      mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ σ)
        (sub_nonneg.mpr hu1)
    have htransport : 2 * Real.log u ≤ s - σ := by
      calc
        2 * Real.log u ≤ 2 * (u - 1) := hlogtransport
        _ ≤ σ * (u - 1) := hscale
        _ = s - σ := by rw [hsu]; ring
    linarith only [hbase, htransport]
  have hqσ : q ≤ σ := by
    have hm := mul_le_mul_of_nonneg_right hxa1 hq.le
    have hm' : q ≤ x ^ a * q := by simpa [mul_comm] using hm
    exact hm'.trans hσLower
  have hAlog : 1 ≤ Real.log (3 * σ) := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 3 * σ)).2
    calc
      Real.exp 1 ≤ q := by linarith [hqe]
      _ ≤ σ := hqσ
      _ ≤ 3 * σ := by linarith [hσpos]
  have hlog3s_mul : Real.log (3 * s) =
      Real.log (3 * σ) + Real.log u := by
    rw [hsu]
    rw [show 3 * (σ * u) = (3 * σ) * u by ring,
      Real.log_mul (by positivity : (3 * σ : ℝ) ≠ 0) (ne_of_gt hupos)]
  have hlog3s_le : Real.log (3 * s) ≤ u * Real.log (3 * σ) := by
    rw [hlog3s_mul]
    calc
      Real.log (3 * σ) + Real.log u ≤ Real.log (3 * σ) + (u - 1) :=
        by simpa [add_comm] using add_le_add_left hlogu_le (Real.log (3 * σ))
      _ ≤ Real.log (3 * σ) + (u - 1) * Real.log (3 * σ) := by
        have hm := mul_le_mul_of_nonneg_left hAlog (sub_nonneg.mpr hu1)
        simpa using hm
      _ = u * Real.log (3 * σ) := by ring
  have hloglog3s :
      Real.log (Real.log (3 * s)) ≤ 2 * Real.log q + Real.log u := by
    have hleftpos : 0 < Real.log (3 * s) := Real.log_pos (by linarith only [hs4])
    have hrightpos : 0 < u * Real.log (3 * σ) := mul_pos hupos (lt_of_lt_of_le zero_lt_one hAlog)
    have hh := Real.log_le_log hleftpos hlog3s_le
    rw [Real.log_mul (ne_of_gt hupos)
      (ne_of_gt (lt_of_lt_of_le zero_lt_one hAlog))] at hh
    linarith
  have hσPow : σ ^ d = x * ell ^ d := by
    rw [hσdef, Real.mul_rpow (Real.rpow_nonneg hx.le _) hell.le]
    have hxad : (x ^ a) ^ d = x := by
      rw [← Real.rpow_mul hx.le]
      have : a * d = 1 := by dsimp [a]; field_simp
      rw [this, Real.rpow_one]
    rw [hxad]
  have hsPow : s ^ d = u ^ d * (x * ell ^ d) := by
    rw [hsu, Real.mul_rpow hσpos.le hupos.le, hσPow]
    ring
  have hquot : s ^ d / x = u ^ d * ell ^ d := by
    rw [hsPow]
    field_simp [ne_of_gt hx]
  have hbpos : 0 < b := by
    dsimp [b]
    have : 0 ≤ s ^ d / x := div_nonneg (Real.rpow_nonneg hspos.le _) hx.le
    linarith
  have hblog : d * Real.log q + d * Real.log u ≤ Real.log b := by
    have hqpow : q ^ d ≤ ell ^ d := Real.rpow_le_rpow hq.le hellLower hd0.le
    have hupow : 0 ≤ u ^ d := Real.rpow_nonneg hupos.le _
    have hy_le : u ^ d * q ^ d ≤ b := by
      dsimp [b]
      rw [hquot]
      calc
        u ^ d * q ^ d ≤ u ^ d * ell ^ d :=
          mul_le_mul_of_nonneg_left hqpow hupow
        _ ≤ 1 + u ^ d * ell ^ d := le_add_of_nonneg_left zero_le_one
    have hypos : 0 < u ^ d * q ^ d := mul_pos (Real.rpow_pos_of_pos hupos _)
      (Real.rpow_pos_of_pos hq _)
    have hh := Real.log_le_log hypos hy_le
    rw [Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hupos _))
      (ne_of_gt (Real.rpow_pos_of_pos hq _)),
      Real.log_rpow hupos d, Real.log_rpow hq d] at hh
    linarith
  have hgap : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
      Real.log b := by
    have hmid : Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 ≤
        d * Real.log q + d * Real.log u := by
      have hlogu_d : Real.log u ≤ d * Real.log u := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ d) hlogu0
      calc
        Real.log L + Real.log (Real.log (3 * s)) + C + 2 + Real.log 2 =
            (Real.log L + Real.log (Real.log (3 * s))) +
              (C + 2 + Real.log 2) := by ring
        _ ≤ (2 * Real.log q + (2 * Real.log q + Real.log u)) +
              ((d - 4) * Real.log q) :=
          add_le_add (add_le_add hlogL hloglog3s) hconst
        _ = d * Real.log q + Real.log u := by ring
        _ ≤ d * Real.log q + d * Real.log u :=
          add_le_add (le_refl (d * Real.log q)) hlogu_d
    exact hmid.trans hblog
  have hcore := claim145_caseB_scalar_exponent_comparison hx hq hL hs4 hQ_pos rfl
    habsorb hgap
  have hVedge := claim14_5VProduct_lower_of_localProduct
    (S := S) (D := D_real) (K := K) hDreal hlocal
  have hAform : (Real.log D_real / Real.log 2) * (1 + K / Real.log 2) = A * x := by
    dsimp [A, x]
    ring
  rw [hAform] at hVedge
  have hpowDelta : x ^ (-1 : ℝ) ≤ x ^ (-Δ) := by
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hpref : Q / x ^ 3 ≤
      C145 * (claim14_5VProduct S D_real *
        (Real.exp (Real.sqrt K) / x)) * x ^ (-Δ) := by
    have hnonneg : 0 ≤ Q / x ^ 3 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hVedge hnonneg
    have hVpos : 0 < claim14_5VProduct S D_real := by
      simpa [claim14_5VProduct, suzukiVProduct] using suzukiVProduct_pos S D_real
    calc
      Q / x ^ 3 ≤ (claim14_5VProduct S D_real * (A * x)) * (Q / x ^ 3) := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hmul
      _ = C145 * (claim14_5VProduct S D_real * (1 / x)) *
          x ^ (-1 : ℝ) := by
            dsimp [Q, C145]
            rw [Real.rpow_neg_one]
            field_simp [ne_of_gt hx, ne_of_gt hApos]
      _ ≤ C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-1 : ℝ) := by
            have hexpK : 1 ≤ Real.exp (Real.sqrt K) :=
              Real.one_le_exp (Real.sqrt_nonneg K)
            gcongr
      _ ≤ C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-Δ) := by gcongr
  have hscalarCore :
      Real.exp (L + (s - 2) * (1 + Real.log L - Real.log (s - 2))) ≤
        C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-Δ) *
          Real.exp (s * Real.log b - s * Real.log s -
            s * Real.log (Real.log (3 * s)) - C * s) := by
    exact hcore.trans (mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le)
  have hprofile :
      b ^ s * proposition131iiLowerProfile C s =
        Real.exp (s * Real.log b - s * Real.log s -
          s * Real.log (Real.log (3 * s)) - C * s) := by
    unfold proposition131iiLowerProfile
    rw [Real.rpow_def_of_pos hbpos, ← Real.exp_add]
    congr 1
    ring
  have h_cond1 : 0 < σ := hσpos
  have h_cond2 : M ≤ s := hMq.trans (hqσ.trans hsigma)
  have h_cond3 : Real.exp 1 * suzukiSourceL D_real K ≤ s - 2 := hsource
  have h_cond4 : Real.exp (suzukiSourceL D_real K + (s - 2) * (1 + Real.log (suzukiSourceL D_real K) - Real.log (s - 2))) ≤ 1 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / (Real.log D_real * σ)) * ((1 + s ^ d / Real.log D_real) ^ s * s * proposition131iiLowerProfile C s) * (Real.log D_real) ^ (-Δ)) := by
    rw [← hprofile] at hscalarCore
    have hVnonneg : 0 ≤ claim14_5VProduct S D_real := by
      simpa [claim14_5VProduct, suzukiVProduct] using (suzukiVProduct_pos S D_real).le
    have hprofnonneg : 0 ≤ proposition131iiLowerProfile C s := by
      unfold proposition131iiLowerProfile
      exact (Real.exp_pos _).le
    have hbpow : 0 ≤ b ^ s := Real.rpow_nonneg hbpos.le _
    have holdnonneg : 0 ≤
        C145 * (claim14_5VProduct S D_real * (Real.exp (Real.sqrt K) / x)) *
          x ^ (-Δ) * (b ^ s * proposition131iiLowerProfile C s) := by
      positivity
    let V := claim14_5VProduct S D_real
    let E := Real.exp (Real.sqrt K)
    let P := proposition131iiLowerProfile C s
    have hcoef : E / x * u = E / (x * σ) * s := by
      change E / x * (s / σ) = _
      rw [div_mul_div_comm, div_mul_eq_mul_div]
    calc
      _ ≤ (V * (E / x)) * x ^ (-Δ) * (b ^ s * P) * u := by
        simpa only [C145, one_mul] using
          hscalarCore.trans (le_mul_of_one_le_right holdnonneg hu1)
      _ = V * (E / x * u) * (b ^ s * P) * x ^ (-Δ) := by ac_rfl
      _ = V * (E / (x * σ) * s) * (b ^ s * P) * x ^ (-Δ) := by rw [hcoef]
      _ = 1 * (V * (E / (x * σ)) * (b ^ s * s * P) * x ^ (-Δ)) := by
        simp only [one_mul]
        ac_rfl
  exact suzukiLemma14_3_le_claim145Scale_of_scalar_at S H hlocal hD h_cond1 hs h_cond2 hKpos hC145 hprop h_cond3 h_cond4
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set Filter Topology
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
lemma caseA_lowerProfile_eventually_one
    {q : ℕ} {d C : ℝ} (hq : 2 ≤ q) (hd : 2 < d) :
    ∀ᶠ x : ℝ in atTop,
      1 ≤ (1 + x ^ d / Real.log (q : ℝ)) ^ x * x *
        proposition131iiLowerProfile C x := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hd2 : 0 < d - 2 := by linarith
  let A : ℝ := (C + Real.log (Real.log (q : ℝ))) / (d - 2)
  filter_upwards [eventually_ge_atTop (12 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop A] with x hx hlogA
  have hx0 : 0 < x := by linarith
  have hxhalf : 0 < x / 2 := by positivity
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h ⊢
    exact h
  have hlogxhalf := Real.log_le_sub_one_of_pos hxhalf
  have hlogx : Real.log x ≤ x / 2 := by
    rw [show x = (x / 2) * 2 by ring, Real.log_mul (ne_of_gt hxhalf) (by norm_num : (2 : ℝ) ≠ 0)]
    linarith
  have hlog3x : Real.log (3 * x) ≤ x := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hx0)]
    linarith
  have hlogxpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog3xpos : 0 < Real.log (3 * x) := Real.log_pos (by nlinarith)
  have hloglog : Real.log (Real.log (3 * x)) ≤ Real.log x :=
    Real.log_le_log hlog3xpos hlog3x
  have hconst : C + Real.log (Real.log (q : ℝ)) ≤
      (d - 2) * Real.log x := by
    have hm := mul_le_mul_of_nonneg_left hlogA hd2.le
    dsimp [A] at hm
    field_simp [ne_of_gt hd2] at hm
    linarith
  have hexponent : 0 ≤
      x * (d * Real.log x - Real.log (Real.log (q : ℝ))) + Real.log x +
        (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) := by
    have hx1 : 1 ≤ x := by linarith
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hloglog hconst) hx0.le]
  have hbase : x ^ d / Real.log (q : ℝ) ≤
      1 + x ^ d / Real.log (q : ℝ) := by linarith
  have hquotpos : 0 < x ^ d / Real.log (q : ℝ) := by positivity
  have hbasepos : 0 < 1 + x ^ d / Real.log (q : ℝ) := by linarith
  have hpow : (x ^ d / Real.log (q : ℝ)) ^ x ≤
      (1 + x ^ d / Real.log (q : ℝ)) ^ x :=
    Real.rpow_le_rpow hquotpos.le hbase hx0.le
  have hform :
      (x ^ d / Real.log (q : ℝ)) ^ x * x *
          proposition131iiLowerProfile C x =
        Real.exp
          (x * (d * Real.log x - Real.log (Real.log (q : ℝ))) + Real.log x +
            (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x)) := by
    unfold proposition131iiLowerProfile
    rw [Real.rpow_def_of_pos hquotpos, Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hx0 d))
      (ne_of_gt hlogq), Real.log_rpow hx0 d]
    calc
      Real.exp ((d * Real.log x - Real.log (Real.log (q : ℝ))) * x) * x *
          Real.exp (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) =
        Real.exp ((d * Real.log x - Real.log (Real.log (q : ℝ))) * x) *
          Real.exp (Real.log x) *
            Real.exp (-x * Real.log x - x * Real.log (Real.log (3 * x)) - C * x) := by
              rw [Real.exp_log hx0]
      _ = _ := by
        repeat' rw [← Real.exp_add]
        congr 1; ring
  calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp _ := Real.exp_le_exp.mpr hexponent
    _ = (x ^ d / Real.log (q : ℝ)) ^ x * x *
        proposition131iiLowerProfile C x := hform.symm
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow hx0.le)
        (Real.exp_pos _).le
lemma section13Hat_uniform_pos_on_compact
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    {M : ℝ} (hM : 2 ≤ M) :
    ∃ e : ℝ, 0 < e ∧ ∀ sign x, x ∈ Set.Icc (2 : ℝ) M → e ≤ H.T sign x := by
  have hcont (sign : ErrorSign) :
      ContinuousOn (H.T sign) (Set.Icc (2 : ℝ) M) :=
    (hH.continuous sign).mono (by intro x hx; exact hx.1.trans_lt' (by norm_num))
  have hne : (Set.Icc (2 : ℝ) M).Nonempty := Set.nonempty_Icc.mpr hM
  obtain ⟨xp, hxp, hp⟩ := isCompact_Icc.exists_isMinOn hne (hcont .plus)
  obtain ⟨xm, hxm, hm⟩ := isCompact_Icc.exists_isMinOn hne (hcont .minus)
  let e := min (H.T .plus xp) (H.T .minus xm)
  have hep : 0 < H.T .plus xp := hH.positive .plus xp (by linarith [hxp.1])
  have hem : 0 < H.T .minus xm := hH.positive .minus xm (by linarith [hxm.1])
  refine ⟨e, lt_min hep hem, ?_⟩
  intro sign x hx
  cases sign with
  | plus => exact (min_le_left _ _).trans (hp hx)
  | minus => exact (min_le_right _ _).trans (hm hx)
private lemma exists_caseA_errorEnvelope_lower_for_fixed_q
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    {q : ℕ} (hq : 2 ≤ q) {d : ℝ} (hd : 2 < d) :
    ∃ e0 : ℝ, 0 < e0 ∧ ∀ (depth : ℕ) (coord : ℝ),
      2 ≤ coord → e0 ≤ errorEnvelope H depth (q : ℝ) d coord := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C, M0, hC, hM0, hprop⟩
  have hgrowth := caseA_lowerProfile_eventually_one (q := q) (C := C) hq hd
  rcases eventually_atTop.1 hgrowth with ⟨R, hR⟩
  let M : ℝ := max M0 (max R 2)
  have hM2 : 2 ≤ M := (le_max_right R 2).trans (le_max_right M0 (max R 2))
  obtain ⟨e, he, heLower⟩ := section13Hat_uniform_pos_on_compact hH.toSection13HatContract hM2
  let e0 : ℝ := min 1 (2 * e)
  have he0 : 0 < e0 := lt_min (by norm_num) (by positivity)
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  refine ⟨e0, he0, ?_⟩
  intro depth coord hcoord
  have hcoord0 : 0 < coord := by linarith
  have hbase : 1 ≤ 1 + coord ^ d / Real.log (q : ℝ) := by
    have : 0 ≤ coord ^ d / Real.log (q : ℝ) := by positivity
    linarith
  have hbasepow : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord :=
    Real.one_le_rpow hbase hcoord0.le
  by_cases hcoordM : M ≤ coord
  · have hprof : proposition131iiLowerProfile C coord ≤ H.T (ErrorSign.ofDepth depth) coord :=
      hprop _ _ ((le_max_left M0 (max R 2)).trans hcoordM)
    have hone : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        proposition131iiLowerProfile C coord :=
      hR coord ((le_max_left R 2).trans ((le_max_right M0 (max R 2)).trans hcoordM))
    have hEnvelope : 1 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        H.T (ErrorSign.ofDepth depth) coord :=
      hone.trans (mul_le_mul_of_nonneg_left hprof
        (mul_nonneg (zero_le_one.trans hbasepow) hcoord0.le))
    unfold errorEnvelope Section13HatLayers.kappaHat
    norm_num [Real.rpow_one]
    exact (min_le_left _ _).trans hEnvelope
  · have hcompact : coord ∈ Set.Icc (2 : ℝ) M := ⟨hcoord, le_of_not_ge hcoordM⟩
    have hT := heLower (ErrorSign.ofDepth depth) coord hcompact
    have hTx : 2 * e ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord * coord *
        H.T (ErrorSign.ofDepth depth) coord := by
      have hpow0 : 0 ≤ (1 + coord ^ d / Real.log (q : ℝ)) ^ coord :=
        zero_le_one.trans hbasepow
      have hmul := mul_le_mul hbasepow hT he.le hpow0
      calc
        2 * e ≤ coord * e := mul_le_mul_of_nonneg_right hcoord he.le
        _ ≤ coord * ((1 + coord ^ d / Real.log (q : ℝ)) ^ coord *
            H.T (ErrorSign.ofDepth depth) coord) :=
          mul_le_mul_of_nonneg_left (by simpa using hmul) hcoord0.le
        _ = _ := by ring
    unfold errorEnvelope Section13HatLayers.kappaHat
    norm_num [Real.rpow_one]
    exact (min_le_right _ _).trans hTx
lemma exists_caseA_scalar_constant_for_fixed_q_uniform_in_S
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    {q : ℕ} (hq : 2 ≤ q) {d Δ K : ℝ} (hd : 2 < d) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : BoundingSieve),
      HasDimensionOneLocalProductBound S K →
      ∀ (n p : ℕ) (x : ℝ),
      p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
      suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
            ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (p : ℝ) K) ≤
        A * claim14_5Scale S H n (q : ℝ) d Δ
          (sourceSigma (q : ℝ) d) K x := by
  obtain ⟨e0, he0, hEnvelopeLower⟩ :=
    exists_caseA_errorEnvelope_lower_for_fixed_q H hH hq hd
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hsigma : 0 < sourceSigma (q : ℝ) d := sourceSigma_pos_of_nat_two_le hq
  let Rq : ℝ := (Real.log (q : ℝ) / Real.log 2) * (1 + K / Real.log 2)
  have hRq : 0 < Rq := by dsimp [Rq]; positivity
  let B0 : ℝ := (1 / Rq) *
      (Real.exp (Real.sqrt K) / (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) *
      e0 * (Real.log (q : ℝ)) ^ (-Δ)
  have hB0 : 0 < B0 := by dsimp [B0]; positivity
  let Lq : ℝ := suzukiSourceL (q : ℝ) K
  let A : ℝ := Real.exp (2 * Lq) / B0
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A, hA, ?_⟩
  intro S hlocal n p x hp hx
  have hx0 : 0 < x := by linarith
  have hpq : p ≤ q := by rw [hp]; exact claim145_natCeil_rpow_le hq hx
  have hp2 : 2 ≤ p := by
    rw [hp]
    have hpow : (1 : ℝ) < (q : ℝ) ^ (1 / x) :=
      Real.one_lt_rpow hq1 (one_div_pos.mpr hx0)
    have : 1 < ⌈(q : ℝ) ^ (1 / x)⌉₊ := (Nat.lt_ceil).mpr (by simpa using hpow)
    omega
  let Lp : ℝ := suzukiSourceL (p : ℝ) K
  have hLp : 0 < Lp := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) :=
      Real.strictMonoOn_log.monotoneOn (by norm_num)
        (show (0 : ℝ) < (p : ℝ) by exact_mod_cast (show 0 < p by omega))
        (by exact_mod_cast hp2)
    have hfirst : 0 ≤ Real.log (Real.log (p : ℝ) / Real.log 2) :=
      Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogp))
    have hsecond : 0 < Real.log (1 + K / Real.log 2) := by
      apply Real.log_pos
      have : 0 < K / Real.log 2 := div_pos hK hlog2
      linarith
    dsimp [Lp, suzukiSourceL]
    linarith
  have hLpq : Lp ≤ Lq := by
    dsimp [Lp, Lq]
    exact suzukiSourceL_mono (by exact_mod_cast (show 1 < p by omega))
      (by exact_mod_cast hpq)
  have hleft :
      Lp ^ (⌊x - 2⌋₊ + 1) / (((⌊x - 2⌋₊ + 1).factorial : ℕ) : ℝ) *
          Real.exp Lp ≤ Real.exp (2 * Lq) := by
    have hterm := Real.pow_div_factorial_le_exp Lp hLp.le (⌊x - 2⌋₊ + 1)
    calc
      _ ≤ Real.exp Lp * Real.exp Lp :=
        mul_le_mul_of_nonneg_right hterm (Real.exp_pos Lp).le
      _ = Real.exp (2 * Lp) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (2 * Lq) := Real.exp_le_exp.mpr (by linarith)
  have hEnvelope : e0 ≤ errorEnvelope H n (q : ℝ) d x :=
    hEnvelopeLower n x hx
  have hVlower : 1 / Rq ≤ claim14_5VProduct S (q : ℝ) := by
    apply (div_le_iff₀ hRq).2
    simpa [Rq, mul_comm, mul_left_comm, mul_assoc] using
      (claim14_5VProduct_lower_of_localProduct
        (S := S) (D := (q : ℝ)) (K := K) (by exact_mod_cast hq) hlocal)
  have hscale : B0 ≤ claim14_5Scale S H n (q : ℝ) d Δ
      (sourceSigma (q : ℝ) d) K x := by
    unfold claim14_5Scale
    dsimp [B0]
    have hrest : 0 ≤ Real.exp (Real.sqrt K) /
        (Real.log (q : ℝ) * sourceSigma (q : ℝ) d) := by positivity
    have htail : 0 ≤ (Real.log (q : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlogq.le _
    have hV0 : 0 ≤ claim14_5VProduct S (q : ℝ) :=
      (show 0 ≤ 1 / Rq by positivity).trans hVlower
    calc
      (1 / Rq) * (Real.exp (Real.sqrt K) /
          (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) * e0 *
          (Real.log (q : ℝ)) ^ (-Δ) ≤
        claim14_5VProduct S (q : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) * e0 *
          (Real.log (q : ℝ)) ^ (-Δ) := by gcongr
      _ ≤ claim14_5VProduct S (q : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (q : ℝ) * sourceSigma (q : ℝ) d)) *
          errorEnvelope H n (q : ℝ) d x *
          (Real.log (q : ℝ)) ^ (-Δ) := by gcongr
  calc
    _ ≤ Real.exp (2 * Lq) := by simpa [Lp] using hleft
    _ = A * B0 := by dsimp [A]; field_simp [ne_of_gt hB0]
    _ ≤ A * claim14_5Scale S H n (q : ℝ) d Δ
        (sourceSigma (q : ℝ) d) K x := mul_le_mul_of_nonneg_left hscale hA.le
theorem exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S
    (H : Section13HatLayers) (hH : Section13HatSourceContract H)
    (Dmin : ℕ) {d Δ K C1 ΘK : ℝ} (hd : 2 < d) (hK : 0 < K)
    (hCaseA_lt : ∀ q : ℕ, 2 ≤ q →
      Real.log (q : ℝ) ≤ C1 * K ^ ΘK → q < Dmin) :
    ∃ C145 : ℝ, 0 < C145 ∧ ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K →
      Claim145SmallDCaseAScalarComparison S H d Δ C145 K C1 ΘK := by
  classical
  let Aq : ℕ → ℝ := fun q => if hq : 2 ≤ q then
    Classical.choose
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq (Δ := Δ) hd hK)
    else 0
  have hAq_pos : ∀ q : ℕ, 2 ≤ q → 0 < Aq q := by
    intro q hq
    dsimp only [Aq]
    rw [dif_pos hq]
    exact (Classical.choose_spec
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq
        (Δ := Δ) hd hK)).1
  have hAq_bound : ∀ q : ℕ, 2 ≤ q → ∀ S : BoundingSieve,
      HasDimensionOneLocalProductBound S K → ∀ (n p : ℕ) (x : ℝ),
      p = ⌈(q : ℝ) ^ (1 / x)⌉₊ → 2 ≤ x →
      suzukiSourceL (p : ℝ) K ^ (⌊x - 2⌋₊ + 1) /
            ((⌊x - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (p : ℝ) K) ≤
        Aq q * claim14_5Scale S H n (q : ℝ) d Δ
          (sourceSigma (q : ℝ) d) K x := by
    intro q hq
    dsimp only [Aq]
    rw [dif_pos hq]
    exact (Classical.choose_spec
      (exists_caseA_scalar_constant_for_fixed_q_uniform_in_S H hH hq
        (Δ := Δ) hd hK)).2
  let C145 : ℝ := 1 + ∑ q ∈ Finset.Ico 2 Dmin, Aq q
  have hsum0 : 0 ≤ ∑ q ∈ Finset.Ico 2 Dmin, Aq q := by
    apply Finset.sum_nonneg
    intro q hq
    exact (hAq_pos q (Finset.mem_Ico.mp hq).1).le
  have hC145 : 0 < C145 := by dsimp [C145]; linarith
  refine ⟨C145, hC145, ?_⟩
  intro S hlocal n q p x hq hp hx hsmall
  have hqD : q < Dmin := hCaseA_lt q hq hsmall
  have hterm : Aq q ≤ ∑ a ∈ Finset.Ico 2 Dmin, Aq a := by
    apply Finset.single_le_sum
    · intro a ha
      exact (hAq_pos a (Finset.mem_Ico.mp ha).1).le
    · simp [hq, hqD]
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hscale0 : 0 ≤ claim14_5Scale S H n (q : ℝ) d Δ
      (sourceSigma (q : ℝ) d) K x := by
    have hx0 : 0 < x := by linarith
    have hsigma : 0 < sourceSigma (q : ℝ) d := sourceSigma_pos_of_nat_two_le hq
    have hE : 0 ≤ errorEnvelope H n (q : ℝ) d x :=
      errorEnvelope_nonneg H n hq1 hx0.le
        (hH.toSection13HatContract.positive _ x hx0).le
    unfold claim14_5Scale
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg (suzukiVProduct_pos S (q : ℝ)).le
          (div_nonneg (Real.exp_pos _).le (mul_pos hlogq hsigma).le)) hE)
      (Real.rpow_nonneg hlogq.le _)
  exact (hAq_bound q hq S hlocal n p x hp hx).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C145]; linarith) hscale0)
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
lemma hasDimensionOneLocalProductBound_mono_K
    {S : BoundingSieve} {K K' : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hKK' : K ≤ K') :
    HasDimensionOneLocalProductBound S K' := by
  intro w z hw hwz
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogz : 0 ≤ Real.log z := Real.log_nonneg (by linarith)
  have hratio : 0 ≤ Real.log z / Real.log w := div_nonneg hlogz hlogw.le
  have hinside : 1 + K / Real.log w ≤ 1 + K' / Real.log w :=
    add_le_add_right (div_le_div_of_nonneg_right hKK' hlogw.le) 1
  exact (hlocal w z hw hwz).trans
    (mul_le_mul_of_nonneg_left hinside hratio)
lemma claim14_5Scale_upperK_le
    (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
    {D d Δ σ K Kmax s : ℝ}
    (hD : 1 < D) (hσ : 0 < σ) (hs : 0 < s)
    (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
    claim14_5Scale S H N D d Δ σ Kmax s ≤
      Real.exp (Real.sqrt Kmax) * claim14_5Scale S H N D d Δ σ K s := by
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hV : 0 ≤ claim14_5VProduct S D := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hpS) (Nat.mem_primeFactors.mp hpS).2.1).le
  have hE : 0 ≤ errorEnvelope H N D d s :=
    errorEnvelope_nonneg H N hD hs.le hT
  have hpow : 0 ≤ (Real.log D) ^ (-Δ) := Real.rpow_nonneg hlogD.le _
  have hexpK : 1 ≤ Real.exp (Real.sqrt K) := by
    simp
  unfold claim14_5Scale
  have hcommon : 0 ≤ claim14_5VProduct S D /
      (Real.log D * σ) * errorEnvelope H N D d s *
        (Real.log D) ^ (-Δ) := by positivity
  have he : Real.exp (Real.sqrt Kmax) ≤
      Real.exp (Real.sqrt Kmax) * Real.exp (Real.sqrt K) := by
    nlinarith [Real.exp_pos (Real.sqrt Kmax)]
  calc
    claim14_5VProduct S D *
          (Real.exp (Real.sqrt Kmax) / (Real.log D * σ)) *
          errorEnvelope H N D d s * (Real.log D) ^ (-Δ) =
        Real.exp (Real.sqrt Kmax) *
          (claim14_5VProduct S D / (Real.log D * σ) *
            errorEnvelope H N D d s * (Real.log D) ^ (-Δ)) := by ring
    _ ≤ (Real.exp (Real.sqrt Kmax) * Real.exp (Real.sqrt K)) *
          (claim14_5VProduct S D / (Real.log D * σ) *
            errorEnvelope H N D d s * (Real.log D) ^ (-Δ)) :=
      mul_le_mul_of_nonneg_right he hcommon
    _ = Real.exp (Real.sqrt Kmax) *
        (claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * σ)) *
          errorEnvelope H N D d s * (Real.log D) ^ (-Δ)) := by ring
theorem exists_claim14_5Bound_caseA_boundedK_uniform_in_S
    (H : Section13HatLayers)
    (hH : Section13HatSourceContract H)
    {d Δ C1 Θ Kmax : ℝ}
    (hd : 2 < d) (hC1 : 0 ≤ C1) (hΘ : 0 ≤ Θ) (hKmax : 1 ≤ Kmax) :
    ∃ C145 : ℝ, 0 < C145 ∧
      ∀ (S : BoundingSieve) (N D z : ℕ) (K s : ℝ),
        1 ≤ K → K ≤ Kmax → HasDimensionOneLocalProductBound S K →
        2 ≤ D → z = ⌈(D : ℝ) ^ (1 / s)⌉₊ → 2 ≤ s →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        Claim14_5Bound
          (fun m D' z' => suzukiActualT S m ⌈D'⌉₊ ⌈z'⌉₊)
          S H N (D : ℝ) (z : ℝ) d Δ
            (sourceSigma (D : ℝ) d) K s C145 := by
  let A : ℝ := C1 * Kmax ^ Θ
  let Dmin : ℕ := ⌈Real.exp A⌉₊ + 1
  have hKmax0 : 0 < Kmax := lt_of_lt_of_le zero_lt_one hKmax
  have hrange : ∀ q : ℕ, 2 ≤ q →
      Real.log (q : ℝ) ≤ C1 * Kmax ^ Θ → q < Dmin := by
    intro q hq hlog
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    have hqexp : (q : ℝ) ≤ Real.exp A := by
      rw [← Real.exp_log hq0]
      exact Real.exp_le_exp.mpr (by simpa [A] using hlog)
    have hqceil : q ≤ ⌈Real.exp A⌉₊ := by
      exact_mod_cast hqexp.trans (Nat.le_ceil (Real.exp A))
    simpa [Dmin] using Nat.lt_succ_iff.mpr hqceil
  obtain ⟨C0, hC0, hscalar⟩ :=
    exists_claim145SmallDCaseAScalarComparison_of_fixedDmin_uniform_in_S
      H hH Dmin hd hKmax0 hrange
  let C145 : ℝ := C0 * Real.exp (Real.sqrt Kmax)
  have hC145 : 0 < C145 := by dsimp [C145]; positivity
  refine ⟨C145, hC145, ?_⟩
  intro S N D z K s hK hKK hlocal hD hz hs hsmall
  have hlocal' := hasDimensionOneLocalProductBound_mono_K hlocal hKK
  have hpow : K ^ Θ ≤ Kmax ^ Θ :=
    Real.rpow_le_rpow (by linarith) hKK hΘ
  have hsmall' : Real.log (D : ℝ) ≤ C1 * Kmax ^ Θ :=
    hsmall.trans (mul_le_mul_of_nonneg_left hpow hC1)
  have htail := suzukiLemma14_3_natCeil_uniform_explicit
    (S := S) (N := N) (D := D) (z := z) (s := s) (K := Kmax)
    hlocal' (by omega) hs hz
  have hscalar' := hscalar S hlocal' N D z s hD hz hs hsmall'
  have hupper : suzukiActualT S N D z ≤
      C0 * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) Kmax s := htail.trans hscalar'
  have hscale := claim14_5Scale_upperK_le S H N
    (D := (D : ℝ)) (d := d) (Δ := Δ)
    (σ := sourceSigma (D : ℝ) d) (K := K) (Kmax := Kmax) (s := s)
    (by exact_mod_cast (show 1 < D by omega))
    (sourceSigma_pos_of_nat_two_le hD) (by linarith)
    (hH.toSection13HatContract.positive _ s (by linarith)).le
  have hfinal : suzukiActualT S N D z ≤
      C145 * claim14_5Scale S H N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K s := hupper.trans (by
    dsimp [C145]
    nlinarith [mul_le_mul_of_nonneg_left hscale hC0.le])
  simpa [Claim14_5Bound] using hfinal
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Claim145CaseALowSBigOScalarTarget (C1 ΘK : ℝ) : Prop :=
  ∃ A K₀ : ℝ, 0 ≤ A ∧ 2 ≤ K₀ ∧
    ∀ (D z : ℕ) (K s : ℝ),
      K₀ ≤ K → 2 ≤ D →
      z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
      2 ≤ s → s ≤ Real.sqrt K / Real.log K →
      Real.log (D : ℝ) ≤ C1 * K ^ ΘK →
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
            ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (z : ℝ) K) ≤
        Real.exp
          (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
            A * (Real.log K + s))
theorem claim145_caseA_lowS_bigOScalarTarget (C1 ΘK : ℝ) :
    Claim145CaseALowSBigOScalarTarget C1 ΘK := by
  let K₀ : ℝ := Real.exp 2
  refine ⟨?_, K₀, ?_, ?_, ?_⟩
  · let C : ℝ := Real.log C1 - Real.log (Real.log 2) +
        Real.log (1 + 1 / Real.log 2)
    let B : ℝ := |ΘK + 1| + |C| + 1
    exact B + Real.log B + 10
  · dsimp only
    have hB : 1 ≤ |ΘK + 1| +
        |Real.log C1 - Real.log (Real.log 2) + Real.log (1 + 1 / Real.log 2)| + 1 := by
      nlinarith [abs_nonneg (ΘK + 1),
        abs_nonneg (Real.log C1 - Real.log (Real.log 2) + Real.log (1 + 1 / Real.log 2))]
    have hlogB := Real.log_nonneg hB
    linarith
  · dsimp [K₀]
    have : (2 : ℝ) ≤ Real.exp 2 := by
      calc
        (2 : ℝ) ≤ 1 + 2 := by norm_num
        _ ≤ Real.exp 2 := by simpa [add_comm] using Real.add_one_le_exp 2
    exact this
  · intro D z K s hK hD hz hs hsLow hsmall
    let C : ℝ := Real.log C1 - Real.log (Real.log 2) +
      Real.log (1 + 1 / Real.log 2)
    let B : ℝ := |ΘK + 1| + |C| + 1
    let L : ℝ := suzukiSourceL (z : ℝ) K
    let m : ℕ := ⌊s - 2⌋₊ + 1
    let q : ℝ := Real.log (3 * K)
    let r : ℝ := Real.log K
    have hKpos : 0 < K := (Real.exp_pos 2).trans_le hK
    have hKone : 1 ≤ K := by
      have : (1 : ℝ) ≤ Real.exp 2 := by
        calc
          (1 : ℝ) ≤ 2 + 1 := by norm_num
          _ ≤ Real.exp 2 := Real.add_one_le_exp 2
      exact this.trans hK
    have hr : 0 ≤ r := by exact Real.log_nonneg hKone
    have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
    have hlogD : 0 < Real.log (D : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hC1 : 0 < C1 := by
      have hpowpos : 0 < K ^ ΘK := Real.rpow_pos_of_pos hKpos ΘK
      by_contra hn
      have : C1 ≤ 0 := le_of_not_gt hn
      have : C1 * K ^ ΘK ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hpowpos.le
      linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLleD : L ≤ suzukiSourceL (D : ℝ) K := by
      dsimp only [L]
      subst z
      exact suzukiSourceL_natCeil_rpow_le hD hs
    have hfirst : Real.log (Real.log (D : ℝ) / Real.log 2) ≤
        Real.log C1 + ΘK * Real.log K - Real.log (Real.log 2) := by
      have hquotpos : 0 < Real.log (D : ℝ) / Real.log 2 := div_pos hlogD hlog2
      have hboundpos : 0 < C1 * K ^ ΘK := mul_pos hC1 (Real.rpow_pos_of_pos hKpos ΘK)
      calc
        Real.log (Real.log (D : ℝ) / Real.log 2) =
            Real.log (Real.log (D : ℝ)) - Real.log (Real.log 2) := by
          rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
        _ ≤ Real.log (C1 * K ^ ΘK) - Real.log (Real.log 2) := by
          gcongr
        _ = Real.log C1 + ΘK * Real.log K - Real.log (Real.log 2) := by
          rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt (Real.rpow_pos_of_pos hKpos ΘK)),
            Real.log_rpow hKpos ΘK]
    have hsecondArg : 1 + K / Real.log 2 ≤ K * (1 + 1 / Real.log 2) := by
      rw [mul_add, mul_one, mul_one_div]
      exact add_le_add hKone le_rfl
    have hconstpos : 0 < 1 + 1 / Real.log 2 := by positivity
    have hsecond : Real.log (1 + K / Real.log 2) ≤
        Real.log K + Real.log (1 + 1 / Real.log 2) := by
      calc
        Real.log (1 + K / Real.log 2) ≤ Real.log (K * (1 + 1 / Real.log 2)) :=
          Real.log_le_log (by positivity) hsecondArg
        _ = _ := Real.log_mul (ne_of_gt hKpos) (ne_of_gt hconstpos)
    have hLD : suzukiSourceL (D : ℝ) K ≤ (ΘK + 1) * r + C := by
      dsimp only [suzukiSourceL, r, C]
      linarith
    have hqform : q = Real.log 3 + r := by
      dsimp only [q, r]
      rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt hKpos)]
    have hqgeR : r ≤ q := by
      rw [hqform]
      exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
    have hq2 : 2 ≤ q := by
      have h3K : Real.exp 2 ≤ 3 * K :=
        hK.trans (le_mul_of_one_le_left hKpos.le (by norm_num))
      have := Real.log_le_log (Real.exp_pos 2) h3K
      simpa using this
    have hB : 1 ≤ B := by
      dsimp only [B]
      exact le_add_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hLB : L ≤ B * q := by
      have habsTheta : (ΘK + 1) * r ≤ |ΘK + 1| * q := by
        calc
          (ΘK + 1) * r ≤ |ΘK + 1| * r := by
            gcongr
            exact le_abs_self _
          _ ≤ |ΘK + 1| * q := by gcongr
      have habsC : C ≤ |C| * q := by
        calc
          C ≤ |C| := le_abs_self C
          _ ≤ |C| * q :=
            le_mul_of_one_le_right (abs_nonneg C) (by linarith only [hq2])
      calc
        L ≤ suzukiSourceL (D : ℝ) K := hLleD
        _ ≤ (ΘK + 1) * r + C := hLD
        _ ≤ (|ΘK + 1| + |C|) * q := by
          rw [add_mul]
          linarith
        _ ≤ B * q :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by linarith only [hq2])
    have hz2 : 2 ≤ z := by
      subst z
      have hp : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
        Real.one_lt_rpow (by exact_mod_cast (show 1 < D by omega))
          (one_div_pos.mpr (by linarith))
      have : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := (Nat.lt_ceil).mpr (by simpa using hp)
      omega
    have hLone : 1 ≤ L := by
      have hfirstNonneg : 0 ≤ Real.log (Real.log (z : ℝ) / Real.log 2) := by
        apply Real.log_nonneg
        apply (le_div_iff₀ hlog2).2
        have hz2R : (2 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz2
        simpa only [one_mul] using
          (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hz2R)
      have hExpK : Real.exp 1 < K / Real.log 2 := by
        have he12 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
        have heK : Real.exp 1 < K := he12.trans_le hK
        have hlog2lt1 : Real.log 2 < 1 := by
          have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          norm_num at this ⊢
          exact this
        apply (lt_div_iff₀ hlog2).2
        have he : Real.exp 1 * Real.log 2 < Real.exp 1 := by
          simpa only [mul_one] using mul_lt_mul_of_pos_left hlog2lt1 (Real.exp_pos 1)
        exact he.trans heK
      have hsecondOne : 1 ≤ Real.log (1 + K / Real.log 2) := by
        have harg : Real.exp 1 ≤ 1 + K / Real.log 2 := by linarith
        have := Real.log_le_log (Real.exp_pos 1) harg
        simpa using this
      dsimp only [L, suzukiSourceL]
      linarith
    have hmpos : 0 < m := by dsimp [m]; omega
    have hmle : (m : ℝ) ≤ s := by
      dsimp only [m]
      have hf := Nat.floor_le (show 0 ≤ s - 2 by linarith)
      push_cast
      linarith
    have hsmlt : s - 2 < (m : ℝ) := by
      dsimp only [m]
      have hf := Nat.lt_floor_add_one (s - 2)
      exact_mod_cast hf
    have hqUpper : q ≤ r + 2 := by
      rw [hqform]
      have hlog3 : Real.log 3 ≤ 2 :=
        (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)).trans (by norm_num)
      linarith
    have henv := h2Sieve_pow_div_factorial_exp_le (L := L) (m := m) (by linarith) hmpos
    have hexponent := h2Sieve_lowS_exponent_comparison hLone
      (by exact_mod_cast hmpos) hs hmle hsmlt hB (by linarith [hq2]) hr hLB hqUpper
    have hexp := Real.exp_le_exp.mpr hexponent
    exact henv.trans (by simpa [L, m, q, r, B, C] using hexp)
theorem claim145_caseA_lowS_lemma14_3_upper
    (S : BoundingSieve) {N D z : ℕ} {K s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) (hs : 2 ≤ s) :
    suzukiActualT S N D z ≤
      suzukiSourceL (z : ℝ) K ^ (⌊s - 2⌋₊ + 1) /
            ((⌊s - 2⌋₊ + 1).factorial : ℝ) *
          Real.exp (suzukiSourceL (z : ℝ) K) := by
  exact suzukiLemma14_3_natCeil_uniform_explicit
    S hlocal (by omega) hs hz
set_option maxHeartbeats 1200000 in
theorem claim145_caseA_lowS_146_prefactor_eventually
    {C1 Θ d Δ C : ℝ} (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hC : 0 ≤ C) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
      s ≤ Real.sqrt K / Real.log K →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s) ≤
        Real.exp (Real.sqrt K / 2) := by
  have hΘ0 : 0 ≤ Θ := hΘ.le
  have hΘd : Θ / d < 1 / 2 := by
    have hcross : 2 * Θ < d := by
      have := (div_lt_div_iff₀ hd hΘ).mp hsource
      nlinarith
    exact (div_lt_iff₀ hd).2 (by nlinarith)
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog27 : 0 < Real.log 27 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by dsimp [R]; positivity
  let B : ℝ := 4 * Θ + 3
  let Q : ℝ := (4 + 1 / d) * |Real.log C1| + |Real.log R| +
    |Real.log (Real.log 2)|
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    have : 0 ≤ 4 + 1 / d := by positivity
    positivity
  have hsqrt := (isLittleO_log_rpow_rpow_atTop 1
      (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (show (0 : ℝ) < 1 / (16 * (B + 1)) by positivity)
  filter_upwards [eventually_ge_atTop (max 3 (2 / Real.log 2)),
      Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (16 * C)),
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (16 * Q), hsqrt]
      with K hK hlogKlarge hsqrtQ hsqrtK
  have hK0 : 0 < K := by
    exact lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hK)
  have hK3 : 3 ≤ K := (le_max_left _ _).trans hK
  have hK2 : 2 ≤ K := by linarith
  have hlogK1 : 1 ≤ Real.log K := (le_max_left _ _).trans hlogKlarge
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hBlog : B * Real.log K ≤ Real.sqrt K / 16 := by
    change |Real.log K ^ (1 : ℝ)| ≤
      1 / (16 * (B + 1)) * |K ^ (1 / 2 : ℝ)| at hsqrtK
    rw [Real.rpow_one, abs_of_nonneg hlogK.le,
      abs_of_nonneg (Real.rpow_nonneg hK0.le _), ← Real.sqrt_eq_rpow] at hsqrtK
    have hfrac : B / (B + 1) ≤ 1 :=
      (div_le_one (by linarith : 0 < B + 1)).2 (by linarith)
    calc
      B * Real.log K ≤ B * (1 / (16 * (B + 1)) * Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hsqrtK hB0
      _ = (B / (B + 1)) * (Real.sqrt K / 16) := by field_simp
      _ ≤ 1 * (Real.sqrt K / 16) :=
        mul_le_mul_of_nonneg_right hfrac (by positivity)
      _ = _ := one_mul _
  have hQsqrt : Q ≤ Real.sqrt K / 16 := by linarith only [hsqrtQ]
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith only [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      calc
        K = (2 * K) * (1 / 2 : ℝ) := by ring
        _ ≤ (2 * K) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hlog2half (mul_nonneg (by norm_num) hK0.le)
    nlinarith only [hpart, hK3, sq_nonneg (K - 3)]
  refine ⟨hK2, ?_⟩
  intro D s hD hs hsupper hsmall
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hC1pos : 0 < C1 := by
    by_contra hn
    have : C1 = 0 := le_antisymm (le_of_not_gt hn) hC1
    rw [this, zero_mul] at hsmall
    linarith
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1pos) (ne_of_gt hKpow),
      Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    linarith only [hD, Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hloglog27D : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglog27Dpos : 0 < Real.log (Real.log (27 * D)) :=
    Real.log_pos hlog27D_one
  have htriple : Real.log (Real.log (Real.log (27 * D))) ≤
      Real.log R + Real.log (Real.log D) :=
    (Real.log_le_self hloglog27Dpos.le).trans hloglog27D
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hCs : C * s ≤ Real.sqrt K / 16 := by
    have hCover : C / Real.log K ≤ 1 / 16 := by
      apply (div_le_iff₀ hlogK).2
      have : 16 * C ≤ Real.log K := (le_max_right 1 (16 * C)).trans hlogKlarge
      linarith only [this]
    calc
      C * s ≤ C * (Real.sqrt K / Real.log K) :=
        mul_le_mul_of_nonneg_left hsupper hC
      _ = (C / Real.log K) * Real.sqrt K := by field_simp
      _ ≤ (1 / 16 : ℝ) * Real.sqrt K :=
        mul_le_mul_of_nonneg_right hCover hsqrt0
      _ = Real.sqrt K / 16 := by ring
  have hsigmaPos : 0 < sourceSigma D d := by
    rw [sourceSigma]
    positivity
  have hlogP :
      Real.log ((Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s)) ≤
        Real.sqrt K / 2 := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    rw [Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) * (Real.log D) ^ (1 + Δ) * sourceSigma D d ≠ 0)
        (Real.exp_ne_zero _),
      Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) * (Real.log D) ^ (1 + Δ) ≠ 0)
        (ne_of_gt hsigmaPos),
      Real.log_mul (by positivity : (Real.log D / Real.log 2) *
          (1 + K / Real.log 2) ≠ 0)
        (by positivity : (Real.log D) ^ (1 + Δ) ≠ 0),
      Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
        (ne_of_gt hbpos), Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2),
      Real.log_rpow hlogD (1 + Δ), sourceSigma,
      Real.log_mul (by positivity : (Real.log D) ^ (1 / d) ≠ 0)
        (ne_of_gt hloglog27Dpos), Real.log_rpow hlogD (1 / d), Real.log_exp]
    have hcoef : 0 ≤ 2 + Δ + 1 / d := by positivity
    have hcoefMax : 2 + Δ + 1 / d ≤ 3 + 1 / d := by linarith
    have hmain := mul_le_mul_of_nonneg_left hloglogD hcoef
    have hlogC1 : Real.log C1 ≤ |Real.log C1| := le_abs_self _
    have hlogR : Real.log R ≤ |Real.log R| := le_abs_self _
    have hnegloglog2 : -Real.log (Real.log 2) ≤ |Real.log (Real.log 2)| := neg_le_abs _
    have hC1term : (3 + Δ + 1 / d) * Real.log C1 ≤
        (4 + 1 / d) * |Real.log C1| := by
      have hc0 : 0 ≤ 3 + Δ + 1 / d := by positivity
      have hc4 : 3 + Δ + 1 / d ≤ 4 + 1 / d := by linarith
      calc
        _ ≤ (3 + Δ + 1 / d) * |Real.log C1| :=
          mul_le_mul_of_nonneg_left hlogC1 hc0
        _ ≤ _ := mul_le_mul_of_nonneg_right hc4 (abs_nonneg _)
    have hΘterm : (3 + Δ + 1 / d) * (Θ * Real.log K) ≤
        (4 * Θ + 1 / 2) * Real.log K := by
      have hΔΘ : Δ * Θ ≤ Θ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hΔ1 hΘ0
      calc
        _ = ((3 + Δ) * Θ + Θ / d) * Real.log K := by ring
        _ ≤ (4 * Θ + 1 / 2) * Real.log K :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hΔΘ, hΘd]) hlogK.le
    dsimp [B, Q] at hBlog hQsqrt ⊢
    nlinarith only [hmain, hloglogD, htriple, hlogbase, hC1term, hΘterm,
      hlogR, hnegloglog2, hBlog, hQsqrt, hCs, hlogK.le, hsqrt0]
  have hPpos : 0 < (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s) := by positivity
  calc
    _ = Real.exp (Real.log ((Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (C * s))) :=
      (Real.exp_log hPpos).symm
    _ ≤ Real.exp (Real.sqrt K / 2) := Real.exp_le_exp.mpr hlogP
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Topology Asymptotics Set
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Claim145CaseALowSSourceSigmaPrefactor
    (d Δ C1 Θ C : ℝ) : Prop :=
  ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
    s ≤ Real.sqrt K / Real.log K →
    Real.log D ≤ C1 * K ^ Θ →
    (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
        sourceSigma D d * (Real.log D) ^ (1 + Δ) * Real.exp (C * s) ≤
      Real.exp (Real.sqrt K / 2)
theorem proposition131iiUniformQuantitativeLower_from_two
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (sign : ErrorSign) (s : ℝ), 2 ≤ s →
      proposition131iiLowerProfile C s ≤ H.T sign s := by
  rcases proposition131iiUniformQuantitativeLower_of_source hH with
    ⟨C₀, M, hC₀, hM, htail⟩
  have hcompact : IsCompact (Icc (2 : ℝ) M) := isCompact_Icc
  have hnonempty : (Icc (2 : ℝ) M).Nonempty := ⟨2, le_rfl, by linarith⟩
  have hcont : ∀ sign : ErrorSign, ContinuousOn (H.T sign) (Icc (2 : ℝ) M) := by
    intro sign
    exact (hH.toSection13HatContract.continuous sign).mono (by
      intro s hs
      show 0 < s
      linarith [hs.1])
  choose xmin hxmin hmin using fun sign =>
    hcompact.exists_isMinOn hnonempty (hcont sign)
  let δ : ℝ := min (H.T ErrorSign.plus (xmin ErrorSign.plus))
    (H.T ErrorSign.minus (xmin ErrorSign.minus))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min
      (hH.toSection13HatContract.positive ErrorSign.plus _ (by linarith [(hxmin ErrorSign.plus).1]))
      (hH.toSection13HatContract.positive ErrorSign.minus _ (by linarith [(hxmin ErrorSign.minus).1]))
  have hδle : ∀ sign : ErrorSign, ∀ s ∈ Icc (2 : ℝ) M, δ ≤ H.T sign s := by
    intro sign s hs
    cases sign with
    | plus =>
        exact (min_le_left _ _).trans (hmin ErrorSign.plus hs)
    | minus =>
        exact (min_le_right _ _).trans (hmin ErrorSign.minus hs)
  let C : ℝ := max C₀ (max 0 (-Real.log δ / 2))
  have hC : 0 ≤ C := (le_max_left 0 _).trans (le_max_right C₀ _)
  refine ⟨C, hC, ?_⟩
  intro sign s hs
  by_cases hsM : M ≤ s
  · have hprof := htail sign s hsM
    unfold proposition131iiLowerProfile at hprof ⊢
    apply hprof.trans'
    apply Real.exp_le_exp.mpr
    have hC₀C : C₀ ≤ C := le_max_left _ _
    nlinarith
  · have hsI : s ∈ Icc (2 : ℝ) M := ⟨hs, le_of_not_ge hsM⟩
    unfold proposition131iiLowerProfile
    have hlogs : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    have hloglog : 0 ≤ Real.log (Real.log (3 * s)) := by
      apply Real.log_nonneg
      have hlog6 : 1 ≤ Real.log 6 := by
        exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 6)).2
          (Real.exp_one_lt_d9.trans (by norm_num)) |>.le
      have hm : Real.log 6 ≤ Real.log (3 * s) :=
        Real.strictMonoOn_log.monotoneOn
          (show (0 : ℝ) < 6 by norm_num)
          (show (0 : ℝ) < 3 * s by nlinarith)
          (show (6 : ℝ) ≤ 3 * s by nlinarith)
      exact hlog6.trans hm
    have hClog : -Real.log δ / 2 ≤ C :=
      (le_max_right 0 (-Real.log δ / 2)).trans (le_max_right C₀ _)
    calc
      Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) ≤
          Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by nlinarith)
      _ = δ := Real.exp_log hδ
      _ ≤ H.T sign s := hδle sign s hsI
theorem one_le_claim145_local_factor_mul_vProduct
    (S : BoundingSieve) {D : ℕ} {K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hD : 2 ≤ D) :
    1 ≤ (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2) *
      claim14_5VProduct S (D : ℝ) := by
  simpa only [mul_comm (claim14_5VProduct S (D : ℝ))] using
    (claim14_5VProduct_lower_of_localProduct
      (S := S) (D := (D : ℝ)) (K := K) (by exact_mod_cast hD) hlocal)
theorem claim145_caseA_lowS_target_le_equation14_6_lower
    (S : BoundingSieve) {D : ℕ} {d Δ K s C : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 2 ≤ D) (hs : 2 ≤ s)
    (hpref :
      (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2) *
          sourceSigma (D : ℝ) d * (Real.log (D : ℝ)) ^ (1 + Δ) *
            Real.exp (C * s) ≤ Real.exp (Real.sqrt K / 2)) :
    Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
        Real.sqrt K / 2) ≤
      claim14_5VProduct S (D : ℝ) *
          (Real.exp (Real.sqrt K) /
            (Real.log (D : ℝ) * sourceSigma (D : ℝ) d)) *
          ((1 + s ^ d / Real.log (D : ℝ)) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log (D : ℝ)) ^ (-Δ) := by
  let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
  let σ := sourceSigma (D : ℝ) d
  let L := Real.log (D : ℝ)
  let X := Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
    Real.sqrt K / 2)
  let P := σ * L ^ (1 + Δ) * Real.exp (C * s)
  let V := claim14_5VProduct S (D : ℝ)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos hD1
  have hσ : 0 < σ := by dsimp [σ]; exact sourceSigma_pos_of_nat_two_le hD
  have hP : 0 < P := by dsimp [P]; positivity
  have hX : 0 < X := by dsimp [X]; positivity
  have hRV : 1 ≤ R * V := by
    simpa [R, V, mul_assoc] using one_le_claim145_local_factor_mul_vProduct S hlocal hD
  have hPV : P ≤ V * Real.exp (Real.sqrt K / 2) := by
    have hP_RP : P ≤ (R * V) * P := by nlinarith [mul_le_mul_of_nonneg_right hRV hP.le]
    have hmult := mul_le_mul_of_nonneg_right hpref (show 0 ≤ V by
      dsimp [V, claim14_5VProduct]
      apply Finset.prod_nonneg
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
        (Nat.mem_primeFactors.mp hpS).2.1).le)
    dsimp [R, P] at hP_RP hmult
    dsimp [V]
    nlinarith
  have hquot : X ≤ X * (V * Real.exp (Real.sqrt K / 2)) / P := by
    apply (le_div_iff₀ hP).2
    nlinarith [mul_le_mul_of_nonneg_left hPV hX.le]
  have hbase : 1 ≤ (1 + s ^ d / L) ^ s * s := by
    have hb : 1 ≤ 1 + s ^ d / L := by
      have : 0 ≤ s ^ d / L := div_nonneg (Real.rpow_nonneg (by linarith) _) hL.le
      linarith
    have hp : 1 ≤ (1 + s ^ d / L) ^ s := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (by norm_num) hb (by linarith)
    nlinarith
  calc
    X ≤ X * (V * Real.exp (Real.sqrt K / 2)) / P := hquot
    _ = V * (Real.exp (Real.sqrt K) / (L * σ)) *
          proposition131iiLowerProfile C s * L ^ (-Δ) := by
      rw [div_eq_iff hP.ne']
      have hexpLeft : X * Real.exp (Real.sqrt K / 2) =
          Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K) := by
        dsimp [X]
        rw [← Real.exp_add]
        congr 1
        ring
      have hexpRight : Real.exp (Real.sqrt K) *
            proposition131iiLowerProfile C s * Real.exp (C * s) =
          Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
            Real.sqrt K) := by
        unfold proposition131iiLowerProfile
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      have hpow : L ^ (-Δ) * L ^ (1 + Δ) = L := by
        rw [← Real.rpow_add hL]
        convert Real.rpow_one L using 1; ring
      calc
        X * (V * Real.exp (Real.sqrt K / 2)) =
            V * Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
              Real.sqrt K) := by rw [show X * (V * Real.exp (Real.sqrt K / 2)) =
              V * (X * Real.exp (Real.sqrt K / 2)) by ring, hexpLeft]
        _ = (V * (Real.exp (Real.sqrt K) / (L * σ)) *
              proposition131iiLowerProfile C s * L ^ (-Δ)) * P := by
            dsimp [P]
            rw [show (V * (Real.exp (Real.sqrt K) / (L * σ)) *
                proposition131iiLowerProfile C s * L ^ (-Δ)) *
                (σ * L ^ (1 + Δ) * Real.exp (C * s)) =
              V * (Real.exp (Real.sqrt K) * proposition131iiLowerProfile C s *
                Real.exp (C * s)) * (L ^ (-Δ) * L ^ (1 + Δ)) *
                (σ / (L * σ)) by ring]
            rw [hexpRight, hpow]
            field_simp [hL.ne', hσ.ne']
    _ ≤ V * (Real.exp (Real.sqrt K) / (L * σ)) *
          ((1 + s ^ d / L) ^ s * s * proposition131iiLowerProfile C s) *
          L ^ (-Δ) := by
      have hV : 0 ≤ V := by
        dsimp [V, claim14_5VProduct]
        apply Finset.prod_nonneg
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        exact sub_nonneg.mpr (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
          (Nat.mem_primeFactors.mp hpS).2.1).le
      have hprof : 0 ≤ proposition131iiLowerProfile C s := Real.exp_pos _ |>.le
      have hfront : 0 ≤ V * (Real.exp (Real.sqrt K) / (L * σ)) := by positivity
      have htail : 0 ≤ L ^ (-Δ) := Real.rpow_nonneg hL.le _
      nlinarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hbase hprof) hfront,
        mul_nonneg (mul_nonneg hfront hprof) htail]
    _ = _ := by dsimp [V, L, σ]
theorem claim145_caseA_lowS_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 1 := by
  rcases claim145_caseA_lowS_bigOScalarTarget C1 Θ with ⟨A, KA, hA, hKA, hbigO⟩
  rcases proposition131iiUniformQuantitativeLower_from_two hH with ⟨C, hC, hprop⟩
  have hcmp := claim145_caseA_lowS_exponent_comparison_eventually hA
  have hpre : Claim145CaseALowSSourceSigmaPrefactor d Δ C1 Θ C := by
    simpa only [Claim145CaseALowSSourceSigmaPrefactor, mul_assoc,
      mul_left_comm, mul_comm] using
      (claim145_caseA_lowS_146_prefactor_eventually hC1 hΘ hd hsource hΔ0 hΔ1 hC)
  have hall : ∀ᶠ K : ℝ in atTop,
      KA ≤ K ∧ (2 ≤ K ∧ ∀ s : ℝ, 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K →
        Real.exp (-s * Real.log s + s * Real.log (Real.log (3 * K)) +
          A * (Real.log K + s)) ≤
        Real.exp (-s * Real.log s - s * Real.log (Real.log (3 * s)) +
          Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K → Real.log D ≤ C1 * K ^ Θ →
        (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          sourceSigma D d * (Real.log D) ^ (1 + Δ) * Real.exp (C * s) ≤
          Real.exp (Real.sqrt K / 2)) :=
    (eventually_ge_atTop KA).and (hcmp.and hpre)
  rcases eventually_atTop.1 hall with ⟨K0, hK0⟩
  refine ⟨K0, ?_, ?_⟩
  · exact hKA.trans (hK0 K0 le_rfl).1
  · intro S K N D s hK hlocal hD hs hsupper hsmall
    have hkdata := hK0 K hK
    have htail := claim145_caseA_lowS_lemma14_3_upper (N := N) S hlocal hD rfl hs
    have hfirst := hbigO D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      hkdata.1 hD rfl hs hsupper hsmall
    have hsecond := hkdata.2.1.2 s hs hsupper
    have htarget := claim145_caseA_lowS_target_le_equation14_6_lower
      S hlocal hD hs (hkdata.2.2.2 (D : ℝ) s (by exact_mod_cast hD)
        hs hsupper hsmall)
    have hlower := claim14_5Scale_lower_of_proposition131ii
      S H (N := N) (D := (D : ℝ)) (d := d) (Δ := Δ)
        (σ := sourceSigma (D : ℝ) d) (K := K) (C := C) (M := 2) (s := s)
        (by exact_mod_cast (show 1 < D by omega))
        (sourceSigma_pos_of_nat_two_le hD) (by linarith) hs
        (fun sign t ht => hprop sign t ht)
    unfold ActualClaim145BoundAt
    simpa only [one_mul] using
      htail.trans (hfirst.trans (hsecond.trans (htarget.trans hlower)))
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_caseA_highS_sourceL_le_logK
    {D K C1 Θ : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (_hΘ : 0 ≤ Θ)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    suzukiSourceL D K ≤
      (Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|) * Real.log K := by
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbaseK : 1 + K / Real.log 2 ≤ K ^ 2 := by
    have hlog2half : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hpart : K / Real.log 2 ≤ 2 * K := by
      apply (div_le_iff₀ hlog2).2
      nlinarith
    nlinarith [sq_nonneg (K - 3)]
  have hlogbase : Real.log (1 + K / Real.log 2) ≤ 2 * Real.log K := by
    have hbpos : 0 < 1 + K / Real.log 2 := by positivity
    have hh := Real.log_le_log hbpos hbaseK
    rw [Real.log_pow] at hh
    simpa using hh
  have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K :=
    (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
  have hloglog2 : -Real.log (Real.log 2) ≤
      |Real.log (Real.log 2)| * Real.log K :=
    (neg_le_abs _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
  unfold suzukiSourceL
  rw [Real.log_div (ne_of_gt hlogD) (ne_of_gt hlog2)]
  nlinarith
theorem claim145_caseA_highS_sourceSigma_le_Kbound
    {D K C1 Θ d : ℝ}
    (hD : 2 ≤ D) (hK : 3 ≤ K) (hlogK1 : 1 ≤ Real.log K)
    (hC1 : 0 < C1) (_hΘ : 0 ≤ Θ) (hd : 0 < d)
    (hsmall : Real.log D ≤ C1 * K ^ Θ) :
    sourceSigma D d ≤
      (C1 ^ (1 / d)) *
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log (Real.log 27 / Real.log 2 + 1)|)
        * K ^ (Θ / d) * Real.log K := by
  let R : ℝ := Real.log 27 / Real.log 2 + 1
  have hD1 : 1 < D := by linarith
  have hD0 : 0 < D := by linarith
  have hK0 : 0 < K := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD1
  have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
  have hC1pow : 0 < C1 ^ (1 / d) := Real.rpow_pos_of_pos hC1 _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0 < R := by
    dsimp [R]
    positivity
  have hpow : (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := by
    exact Real.rpow_le_rpow hlogD.le hsmall (by positivity : 0 ≤ 1 / d)
  have hpow' : (Real.log D) ^ (1 / d) ≤ C1 ^ (1 / d) * K ^ (Θ / d) := by
    calc
      (Real.log D) ^ (1 / d) ≤ (C1 * K ^ Θ) ^ (1 / d) := hpow
      _ = C1 ^ (1 / d) * K ^ (Θ / d) := by
        rw [Real.mul_rpow hC1.le (Real.rpow_nonneg hK0.le _),
          ← Real.rpow_mul hK0.le]
        congr 2
        exact mul_one_div Θ d
  have hlog27D_eq : Real.log (27 * D) = Real.log 27 + Real.log D := by
    rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
  have hlogD2 : Real.log 2 ≤ Real.log D :=
    Real.strictMonoOn_log.monotoneOn (by norm_num) hD0 hD
  have hlog27D_bound : Real.log (27 * D) ≤ R * Real.log D := by
    rw [hlog27D_eq]
    have hc : 0 ≤ Real.log 27 / Real.log 2 := by positivity
    have hh := mul_le_mul_of_nonneg_left hlogD2 hc
    dsimp [R]
    calc
      Real.log 27 + Real.log D =
          (Real.log 27 / Real.log 2) * Real.log 2 + Real.log D := by
            field_simp
      _ ≤ (Real.log 27 / Real.log 2) * Real.log D + Real.log D := by
        simpa [add_comm] using add_le_add_right hh (Real.log D)
      _ = (Real.log 27 / Real.log 2 + 1) * Real.log D := by ring
  have hlog27D_one : 1 < Real.log (27 * D) := by
    rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
    nlinarith [Real.exp_one_lt_three]
  have hlog27D : 0 < Real.log (27 * D) := zero_lt_one.trans hlog27D_one
  have hll : Real.log (Real.log (27 * D)) ≤
      Real.log R + Real.log (Real.log D) := by
    have hh := Real.log_le_log hlog27D hlog27D_bound
    rw [Real.log_mul (ne_of_gt hR0) (ne_of_gt hlogD)] at hh
    exact hh
  have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
    have hh := Real.log_le_log hlogD hsmall
    rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
    exact hh
  have hlogterm :
      Real.log (Real.log (27 * D)) ≤
        (Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K := by
    have hlogC1 : Real.log C1 ≤ |Real.log C1| * Real.log K :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
    have hlogR : Real.log R ≤ |Real.log R| * Real.log K :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
    have hbonus : 0 ≤ |Real.log (Real.log 2)| * Real.log K := by positivity
    nlinarith [hll, hloglogD]
  unfold sourceSigma
  calc
    (Real.log D) ^ (1 / d) * Real.log (Real.log (27 * D)) ≤
        (C1 ^ (1 / d) * K ^ (Θ / d)) *
          ((Θ + |Real.log C1| + |Real.log (Real.log 2)| + |Real.log R|) * Real.log K) := by
      exact mul_le_mul hpow' hlogterm (Real.log_pos hlog27D_one).le
        (mul_nonneg hC1pow.le (Real.rpow_nonneg hK0.le _))
    _ = _ := by
      dsimp [R]
      ring
theorem claim145_caseA_highS_exp_le_profile
    {D K s d C : ℝ}
    (hD : 1 < D) (hK : 1 < K) (hs : 4 ≤ s)
    (hL1 : 1 ≤ suzukiSourceL D K)
    (hsourceLarge : Real.exp 1 * suzukiSourceL D K ≤ s - 2)
    (hLprod : suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s))
    (hgain :
      s * (Real.log (Real.log (3 * K)) +
          2 * Real.log (Real.log (3 * s)) + (C + 3 + Real.log 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D)) :
    Real.exp
        (suzukiSourceL D K +
          (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
      (1 + s ^ d / Real.log D) ^ s * proposition131iiLowerProfile C s := by
  have hs0 : 0 < s := by linarith
  have hs2 : 0 < s - 2 := by linarith
  have hLs : suzukiSourceL D K ≤ s := by
    have hE : 1 ≤ Real.exp 1 := (Real.one_le_exp zero_le_one)
    have hL0 : 0 ≤ suzukiSourceL D K := by linarith
    have hmul : suzukiSourceL D K ≤ Real.exp 1 * suzukiSourceL D K := by
      nlinarith [mul_le_mul_of_nonneg_right hE hL0]
    linarith
  have hlogHalf : Real.log s - Real.log 2 ≤ Real.log (s - 2) := by
    have hsHalf : s / 2 ≤ s - 2 := by linarith
    rw [← Real.log_div (ne_of_gt hs0) (by norm_num : (2 : ℝ) ≠ 0)]
    exact Real.log_le_log (by positivity) hsHalf
  have hlogL0 : 0 ≤ Real.log (suzukiSourceL D K) := Real.log_nonneg hL1
  have hlog3K : 0 < Real.log (3 * K) := Real.log_pos (by nlinarith)
  have hlog3s : 0 < Real.log (3 * s) := Real.log_pos (by nlinarith)
  have hlogL :
      Real.log (suzukiSourceL D K) ≤
        Real.log (Real.log (3 * K)) + Real.log (Real.log (3 * s)) := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hL1) hLprod
    rw [Real.log_mul (ne_of_gt hlog3K) (ne_of_gt hlog3s)] at h
    exact h
  have htwoLogs : 2 * Real.log s ≤ s := by
    have hsdiv : 0 < s / 2 := by positivity
    have hlogdiv := Real.log_le_sub_one_of_pos hsdiv
    have hlog2 : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      norm_num at hh ⊢
      exact hh
    have hlogeq : Real.log s = Real.log 2 + Real.log (s / 2) := by
      rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity : s / 2 ≠ 0)]
      congr 1
      ring
    rw [hlogeq]
    nlinarith
  have hExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * (Real.log (Real.log (3 * K)) +
          Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
          s * Real.log s := by
    have hstep :
        suzukiSourceL D K +
            (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
          suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) := by
      have h1 : (s - 2) * Real.log (suzukiSourceL D K) ≤ s * Real.log (suzukiSourceL D K) := by
        exact mul_le_mul_of_nonneg_right (by linarith) hlogL0
      have h2 : -(s - 2) * Real.log (s - 2) ≤ -(s - 2) * (Real.log s - Real.log 2) := by
        nlinarith
      nlinarith
    have hstep' :
        suzukiSourceL D K + s + s * Real.log (suzukiSourceL D K) -
            (s - 2) * (Real.log s - Real.log 2) ≤
          s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s -
            s * Real.log s := by
      have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      nlinarith [hLs, htwoLogs]
    have hstep'' :
        s * Real.log (suzukiSourceL D K) + (3 + Real.log 2) * s - s * Real.log s ≤
          s * (Real.log (Real.log (3 * K)) +
            Real.log (Real.log (3 * s)) + (3 + Real.log 2)) -
            s * Real.log s := by
      have hm := mul_le_mul_of_nonneg_left hlogL hs0.le
      nlinarith
    exact hstep.trans <| hstep'.trans hstep''
  have hfinalExp :
      suzukiSourceL D K +
          (s - 2) * (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2)) ≤
        s * Real.log (1 + s ^ d / Real.log D) -
          s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s := by
    have := hgain
    nlinarith [hExp]
  apply Real.exp_le_exp.mpr at hfinalExp
  unfold proposition131iiLowerProfile
  calc
    _ ≤ Real.exp (s * Real.log (1 + s ^ d / Real.log D) -
        s * Real.log s - s * Real.log (Real.log (3 * s)) - C * s) := hfinalExp
    _ = _ := by
      have hlogD : 0 < Real.log D := Real.log_pos hD
      have hbase : 0 < 1 + s ^ d / Real.log D := by
        have hpow : 0 ≤ s ^ d := Real.rpow_nonneg hs0.le _
        positivity
      rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
      congr 1
      ring
theorem claim145_caseA_highS_front_factor_eventually_uniform_in_S
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ claim14_5VProduct S D *
        (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
        s * (Real.log D) ^ (-Δ) := by
  have hd0 : 0 < d := by linarith
  let Aσ : ℝ :=
    (C1 ^ (1 / d)) *
      (Θ + |Real.log C1| + |Real.log (Real.log 2)| +
        |Real.log (Real.log 27 / Real.log 2 + 1)|)
  have hAσ : 0 ≤ Aσ := by dsimp [Aσ]; positivity
  have hpowGap : 0 < (d - 2 * Θ) / (2 * d) := by positivity
  have hdom : ∀ᶠ K : ℝ in atTop,
      Aσ * (Real.log K) ^ 2 ≤ K ^ ((d - 2 * Θ) / (2 * d)) := by
    simpa only [Real.rpow_two] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow Aσ 2 hpowGap
  let Q : ℝ := 3 * |Real.log C1| + |Real.log (Real.log 2)| + 3 * Θ + 2
  have hQ0 : 0 ≤ Q := by dsimp [Q]; positivity
  have hprefLog0 : ∀ᶠ K : ℝ in atTop, 4 * Q * Real.log K ≤ Real.sqrt K := by
    simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow] using
      MathlibNt.Analysis.eventually_const_mul_log_rpow_le_rpow (4 * Q) 1
        (by norm_num : (0 : ℝ) < 1 / 2)
  have hpref0 : ∀ᶠ K : ℝ in atTop, ∀ D : ℝ, 2 ≤ D →
      Real.log D ≤ C1 * K ^ Θ →
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) := by
    filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1,
      Real.tendsto_sqrt_atTop.eventually_ge_atTop (4 * Q), hprefLog0]
      with K hK3 hlogK1 hsqrtQ hsmallLog
    have hK0 : 0 < K := by linarith
    have hK1 : 1 < K := by linarith
    have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
    have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
    have hQlog : Q * Real.log K ≤ Real.sqrt K / 4 := by linarith
    have hQ : Q ≤ Real.sqrt K / 4 := by nlinarith
    intro D hD hsmall
    have hD1 : 1 < D := by linarith
    have hlogD : 0 < Real.log D := Real.log_pos hD1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hKpow : 0 < K ^ Θ := Real.rpow_pos_of_pos hK0 _
    have hloglogD : Real.log (Real.log D) ≤ Real.log C1 + Θ * Real.log K := by
      have hh := Real.log_le_log hlogD hsmall
      rw [Real.log_mul (ne_of_gt hC1) (ne_of_gt hKpow), Real.log_rpow hK0 Θ] at hh
      exact hh
    have hcap : Real.log (Real.log D) ≤ (|Real.log C1| + Θ) * Real.log K := by
      have hc := (le_abs_self (Real.log C1)).trans
        (le_mul_of_one_le_right (abs_nonneg _) hlogK1)
      nlinarith only [hloglogD, hc]
    have hpaid : (1 + Δ) * Real.log (Real.log D) ≤
        2 * ((|Real.log C1| + Θ) * Real.log K) :=
      (mul_le_mul_of_nonneg_left hcap (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith : 1 + Δ ≤ 2) (by positivity))
    have hL := claim145_caseA_highS_sourceL_le_logK hD hK3 hlogK1 hC1 hΘ hsmall
    let P := (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
      (Real.log D) ^ (1 + Δ)
    have hPpos : 0 < P := by dsimp [P]; positivity
    have hlogP : Real.log P ≤ Q * (Real.log K + 1) := by
      have hid : Real.log P = suzukiSourceL D K +
          (1 + Δ) * Real.log (Real.log D) := by
        dsimp [P, suzukiSourceL]
        rw [Real.log_mul (by positivity : Real.log D / Real.log 2 *
            (1 + K / Real.log 2) ≠ 0) (by positivity : Real.log D ^ (1 + Δ) ≠ 0),
          Real.log_mul (by positivity : Real.log D / Real.log 2 ≠ 0)
            (by positivity : 1 + K / Real.log 2 ≠ 0), Real.log_rpow hlogD]
      rw [hid]
      dsimp [Q] at hQ0 ⊢
      nlinarith only [hL, hpaid, hQ0]
    calc
      P = Real.exp (Real.log P) := (Real.exp_log hPpos).symm
      _ ≤ Real.exp (Real.sqrt K / 2) := by
        apply Real.exp_le_exp.mpr
        refine hlogP.trans ?_
        calc
          Q * (Real.log K + 1) = Q * Real.log K + Q := by rw [mul_add, mul_one]
          _ ≤ Real.sqrt K / 4 + Real.sqrt K / 4 := add_le_add hQlog hQ
          _ = Real.sqrt K / 2 := by ring
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hdom, hpref0]
      with K hK3 hlogK1 hdomK hpref0K
  have hK1 : 1 < K := lt_of_lt_of_le (by norm_num) hK3
  have hlogK : 0 < Real.log K := zero_lt_one.trans_le hlogK1
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall
  have hσbound :=
    claim145_caseA_highS_sourceSigma_le_Kbound (D := D) (K := K) (C1 := C1)
      (Θ := Θ) (d := d) hD hK3 hlogK1 hC1 hΘ hd0 hsmall
  have hsigmaMain : sourceSigma D d ≤ Real.sqrt K / Real.log K := by
    calc
      sourceSigma D d ≤ Aσ * K ^ (Θ / d) * Real.log K := by
        simpa [Aσ] using hσbound
      _ ≤ K ^ ((d - 2 * Θ) / (2 * d)) *
          (K ^ (Θ / d) / Real.log K) := by
        have hscale : 0 ≤ K ^ (Θ / d) / Real.log K := by positivity
        have hh := mul_le_mul_of_nonneg_right hdomK hscale
        rw [show Aσ * K ^ (Θ / d) * Real.log K =
          (Aσ * Real.log K ^ 2) * (K ^ (Θ / d) / Real.log K) by
            field_simp [hlogK.ne']]
        exact hh
      _ = Real.sqrt K / Real.log K := by
        have hsum : (d - 2 * Θ) / (2 * d) + Θ / d = (1 / 2 : ℝ) := by
          field_simp [hd0.ne']
          ring
        rw [show K ^ ((d - 2 * Θ) / (2 * d)) *
            (K ^ (Θ / d) / Real.log K) =
            (K ^ ((d - 2 * Θ) / (2 * d)) * K ^ (Θ / d)) / Real.log K by ring,
          ← Real.rpow_add (by linarith : 0 < K), hsum, Real.sqrt_eq_rpow]
  have hsigmaLe : sourceSigma D d ≤ s := hsigmaMain.trans hsqrt
  have hprefBase :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) ≤ Real.exp (Real.sqrt K / 2) :=
    hpref0K D hD hsmall
  have hlocalFactor :=
    claim14_5VProduct_lower_of_localProduct (S := S) (D := D) (K := K) hD hlocal
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hσpos : 0 < sourceSigma D d := by
    unfold sourceSigma
    have hinner : 1 < Real.log (27 * D) := by
      rw [Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)]
      exact Real.exp_one_lt_three.trans_le (by linarith only [hD])
    exact mul_pos (Real.rpow_pos_of_pos hlogD _) (Real.log_pos hinner)
  have haux :
      (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d ≤
        s * Real.exp (Real.sqrt K) := by
    calc
      _ ≤ Real.exp (Real.sqrt K / 2) * s := by gcongr
      _ ≤ s * Real.exp (Real.sqrt K) := by
        have he : Real.exp (Real.sqrt K / 2) ≤ Real.exp (Real.sqrt K) :=
          Real.exp_le_exp.mpr (by linarith only [Real.sqrt_nonneg K])
        rw [mul_comm s (Real.exp (Real.sqrt K))]
        exact mul_le_mul_of_nonneg_right he (by linarith only [hs])
  let R := (Real.log D / Real.log 2) * (1 + K / Real.log 2)
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hdenpos : 0 < R * (Real.log D) ^ (1 + Δ) * sourceSigma D d := by
    positivity
  have hdiv : 1 ≤ (s * Real.exp (Real.sqrt K)) /
      (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d) :=
    (le_div_iff₀ hdenpos).2 (by simpa [R] using haux)
  have hscaleR : R ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by
    have hh := mul_le_mul_of_nonneg_left hdiv hRpos.le
    calc
      R = R * 1 := (mul_one R).symm
      _ ≤ R * ((s * Real.exp (Real.sqrt K)) /
          (R * (Real.log D) ^ (1 + Δ) * sourceSigma D d)) := hh
      _ = _ := by
        dsimp [R]
        rw [Real.rpow_neg hlogD.le, Real.rpow_add hlogD, Real.rpow_one]
        field_simp [hlogD.ne', hσpos.ne',
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hscale0 : 0 ≤
      (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
        (Real.log D) ^ (-Δ) := by positivity
  have hV : 0 ≤ claim14_5VProduct S D := by
    simpa [claim14_5VProduct, suzukiVProduct] using (suzukiVProduct_pos S D).le
  calc
    1 ≤ claim14_5VProduct S D *
        ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) := hlocalFactor
    _ ≤ claim14_5VProduct S D *
        ((Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) * s *
          (Real.log D) ^ (-Δ)) := by
      dsimp [R] at hscaleR
      exact mul_le_mul_of_nonneg_left hscaleR hV
    _ = _ := by ring
theorem claim145_caseA_highS_habsorb_eventually_uniform_in_S
    {d Δ C1 Θ C : ℝ}
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (S : BoundingSieve) (D s : ℝ),
      HasDimensionOneLocalProductBound S K →
      2 ≤ D → 4 ≤ s →
      Real.sqrt K / Real.log K ≤ s →
      Real.log D ≤ C1 * K ^ Θ →
      1 ≤ suzukiSourceL D K →
      Real.exp 1 * suzukiSourceL D K ≤ s - 2 →
      suzukiSourceL D K ≤ Real.log (3 * K) * Real.log (3 * s) →
      Real.exp
          (suzukiSourceL D K + (s - 2) *
            (1 + Real.log (suzukiSourceL D K) - Real.log (s - 2))) ≤
        claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          ((1 + s ^ d / Real.log D) ^ s * s *
            proposition131iiLowerProfile C s) *
          (Real.log D) ^ (-Δ) := by
  filter_upwards [claim145_caseA_highS_log_gain_with_constant_eventually
      (d := d) (C1 := C1) (Θ := Θ) (A := C + 3 + Real.log 2)
      hC1 hΘ hgap,
    claim145_caseA_highS_front_factor_eventually_uniform_in_S hC1 hΘ hΔ0 hΔ1 hgap,
    claim145_caseA_highS_log_relation_eventually]
      with K hgainK hfrontK hrelK
  refine ⟨hgainK.1, ?_⟩
  intro S D s hlocal hD hs hsqrt hsmall hL1 hsourceLarge hLprod
  have hlogrel : Real.log K ≤ 4 * Real.log s := hrelK.2 s hsqrt
  have hgain' := hgainK.2 D s hD hs hsqrt hlogrel hsmall
  have hexp := claim145_caseA_highS_exp_le_profile
    (D := D) (K := K) (s := s) (d := d) (C := C)
    (by linarith) (by linarith) hs hL1 hsourceLarge hLprod hgain'
  have hfront := hfrontK.2 S D s hlocal hD hs hsqrt hsmall
  have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
  have hbase : 0 < 1 + s ^ d / Real.log D := by positivity
  have htail0 : 0 ≤ (1 + s ^ d / Real.log D) ^ s *
      proposition131iiLowerProfile C s := by
    exact mul_nonneg (Real.rpow_nonneg hbase.le _) (Real.exp_pos _).le
  calc
    _ ≤ (1 + s ^ d / Real.log D) ^ s *
        proposition131iiLowerProfile C s := hexp
    _ ≤ (claim14_5VProduct S D *
          (Real.exp (Real.sqrt K) / (Real.log D * sourceSigma D d)) *
          s * (Real.log D) ^ (-Δ)) *
        ((1 + s ^ d / Real.log D) ^ s *
          proposition131iiLowerProfile C s) := by
      calc
        _ = 1 * ((1 + s ^ d / Real.log D) ^ s *
            proposition131iiLowerProfile C s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfront htail0
    _ = _ := by ring
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_caseA_highS_sourceLarge_eventually
    {C1 Θ : ℝ} (hC1 : 0 < C1) (hΘ : 0 ≤ Θ) :
    ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧ ∀ (D : ℕ) (s : ℝ),
      2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      Real.exp 1 * suzukiSourceL (D : ℝ) K ≤ s - 2 := by
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  let B : ℝ := Real.exp 1 * A + 2
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hB : 0 < B := by dsimp [B]; positivity
  have hlo :=
    (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 / (B + 1) by positivity)
  filter_upwards [eventually_ge_atTop (3 : ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 1, hlo] with K hK3 hlogK1 hloK
  have hK1 : 1 < K := by linarith
  have hK0 : 0 < K := by linarith
  have hlogK : 0 < Real.log K := Real.log_pos hK1
  have hsqrt0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg K
  have hpow0 : 0 ≤ K ^ (1 / 2 : ℝ) := Real.rpow_nonneg hK0.le _
  change |Real.log K ^ (2 : ℝ)| ≤
    1 / (B + 1) * |K ^ (1 / 2 : ℝ)| at hloK
  rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hpow0,
    ← Real.sqrt_eq_rpow] at hloK
  have hscaled := mul_le_mul_of_nonneg_left hloK hB.le
  have hfrac : B * (1 / (B + 1)) ≤ 1 := by
    rw [div_eq_mul_inv, ← mul_assoc]
    exact (div_le_one (by positivity : 0 < B + 1)).2 (by linarith)
  have hroot : B * (Real.log K) ^ 2 ≤ Real.sqrt K := by
    calc
      B * (Real.log K) ^ 2 ≤
          (B * (1 / (B + 1))) * Real.sqrt K := by nlinarith
      _ ≤ 1 * Real.sqrt K := mul_le_mul_of_nonneg_right hfrac hsqrt0
      _ = Real.sqrt K := one_mul _
  refine ⟨(show (2 : ℝ) ≤ K by linarith), ?_⟩
  intro D s hD hs hsqrt hsmall
  have hLD := claim145_caseA_highS_sourceL_le_logK
    (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
    (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
  have hmain : Real.exp 1 * suzukiSourceL (D : ℝ) K + 2 ≤
      Real.sqrt K / Real.log K := by
    apply (le_div_iff₀ hlogK).2
    have hA0 : 0 ≤ A := hA.le
    have hlogK0 : 0 ≤ Real.log K := hlogK.le
    have hLD' : Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
        Real.exp 1 * A * Real.log K := by
      calc
        Real.exp 1 * suzukiSourceL (D : ℝ) K ≤
            Real.exp 1 * (A * Real.log K) :=
          mul_le_mul_of_nonneg_left hLD (Real.exp_pos 1).le
        _ = Real.exp 1 * A * Real.log K := by ring
    have hleft :
        (Real.exp 1 * suzukiSourceL (D : ℝ) K + 2) * Real.log K ≤
          B * (Real.log K) ^ 2 := by
      dsimp [B]
      nlinarith
    exact hleft.trans hroot
  linarith
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_caseA_highS_actual_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 < C1) (hΘ : 0 ≤ Θ)
    (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧ ∀ S : BoundingSieve,
      Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 1 := by
  obtain ⟨C, M, hC, hM3, hprop⟩ :=
    proposition131iiUniformQuantitativeLower_of_source hH
  have hsource := claim145_caseA_highS_sourceLarge_eventually hC1 hΘ
  have habsorb := claim145_caseA_highS_habsorb_eventually_uniform_in_S
    (d := d) (Δ := Δ) (C1 := C1) (Θ := Θ) (C := C)
      hC1 hΘ hΔ0 hΔ1 hgap
  let A : ℝ := Θ + 2 + |Real.log C1| + |Real.log (Real.log 2)|
  have hA : 0 < A := by
    dsimp [A]
    linarith [abs_nonneg (Real.log C1), abs_nonneg (Real.log (Real.log 2))]
  have hcoordinate := claim145_sqrt_div_log_eventually_ge (max M (Real.exp A / 3))
  have hclosed : ∀ᶠ K : ℝ in atTop, 2 ≤ K ∧
      ∀ (S : BoundingSieve) (N D : ℕ) (s : ℝ),
        HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s → Real.sqrt K / Real.log K ≤ s →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s 1 := by
    filter_upwards [hsource, habsorb, hcoordinate,
      eventually_ge_atTop (3 : ℝ)] with K hsourceK habsorbK hcoordinateK hK3
    refine ⟨hsourceK.1, ?_⟩
    intro S N D s hlocal hD hs hsqrt hsmall
    have hs4 : 4 ≤ s :=
      (le_max_right (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt)
    have hMs : M ≤ s :=
      (le_max_left M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hexpAs : Real.exp A / 3 ≤ s :=
      (le_max_right M (Real.exp A / 3)).trans
        ((le_max_left (max M (Real.exp A / 3)) 4).trans (hcoordinateK.trans hsqrt))
    have hsourceLarge := hsourceK.2 D s hD hs hsqrt hsmall
    have hL1 : 1 ≤ suzukiSourceL (D : ℝ) K := by
      have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogD : Real.log 2 ≤ Real.log (D : ℝ) :=
        Real.strictMonoOn_log.monotoneOn (show (0 : ℝ) < 2 by norm_num)
          (lt_of_lt_of_le (by norm_num) hDreal) hDreal
      have hfirst : 0 ≤ Real.log (Real.log (D : ℝ) / Real.log 2) := by
        exact Real.log_nonneg ((le_div_iff₀ hlog2).2 (by simpa using hlogD))
      have hlog2le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hK0 : 0 ≤ K := by linarith
      have hKdiv : K ≤ K / Real.log 2 := by
        exact (le_div_iff₀ hlog2).2 (mul_le_of_le_one_right hK0 hlog2le)
      have hexp : Real.exp 1 ≤ 1 + K / Real.log 2 := by
        linarith [Real.exp_one_lt_three]
      have hsecond : 1 ≤ Real.log (1 + K / Real.log 2) := by
        simpa only [Real.log_exp] using
          Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
            ((Real.exp_pos 1).trans_le hexp) hexp
      unfold suzukiSourceL
      linarith
    have hLprod : suzukiSourceL (D : ℝ) K ≤
        Real.log (3 * K) * Real.log (3 * s) := by
      have hlogK1 : 1 ≤ Real.log K := by
        have hexpK : Real.exp 1 ≤ K := le_trans Real.exp_one_lt_three.le hK3
        simpa only [Real.log_exp] using
          Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1)
            ((Real.exp_pos 1).trans_le hexpK) hexpK
      have hLD := claim145_caseA_highS_sourceL_le_logK
        (D := (D : ℝ)) (K := K) (C1 := C1) (Θ := Θ)
        (by exact_mod_cast hD) hK3 hlogK1 hC1 hΘ hsmall
      have hexpAle : Real.exp A ≤ 3 * s := by nlinarith
      have hAlog : A ≤ Real.log (3 * s) := by
        simpa only [Real.log_exp] using
          Real.strictMonoOn_log.monotoneOn (Real.exp_pos A)
            ((Real.exp_pos A).trans_le hexpAle) hexpAle
      have hlogK0 : 0 ≤ Real.log K := zero_le_one.trans hlogK1
      have hlog3s0 : 0 ≤ Real.log (3 * s) :=
        Real.log_nonneg (by nlinarith)
      have hlogK3 : Real.log K ≤ Real.log (3 * K) := by
        have hKpos : 0 < K := by linarith
        exact Real.strictMonoOn_log.monotoneOn hKpos
          (show 0 < 3 * K by nlinarith) (by nlinarith)
      calc
        suzukiSourceL (D : ℝ) K ≤ A * Real.log K := by simpa [A] using hLD
        _ ≤ Real.log (3 * s) * Real.log K :=
          mul_le_mul_of_nonneg_right hAlog hlogK0
        _ ≤ Real.log (3 * s) * Real.log (3 * K) :=
          mul_le_mul_of_nonneg_left hlogK3 hlog3s0
        _ = Real.log (3 * K) * Real.log (3 * s) := by ring
    have hscalar := habsorbK.2 S (D : ℝ) s hlocal
      (by exact_mod_cast hD) hs4 hsqrt hsmall hL1 hsourceLarge hLprod
    exact suzukiLemma14_3_le_claim145Scale_of_scalar_at
      (σ := sourceSigma (D : ℝ) d) (C := C) (M := M) (C145 := 1)
      S H hlocal hD (sourceSigma_pos_of_nat_two_le hD) hs hMs
      (by linarith) (by norm_num) hprop hsourceLarge
      (by simpa only [one_mul] using hscalar)
  rcases eventually_atTop.1 hclosed with ⟨K0, hK0⟩
  refine ⟨max 2 K0, le_max_left _ _, ?_⟩
  intro S K N D s hK hlocal hD hs hsqrt hsmall
  exact (hK0 K ((le_max_right 2 K0).trans hK)).2 S N D s
    hlocal hD hs hsqrt hsmall
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem exists_claim145_caseA_closed_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1 : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ) :
    ∃ K0 CA : ℝ, 2 ≤ K0 ∧ 0 < CA ∧
      ∀ S : BoundingSieve,
        Claim145CaseABoundedKClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKLowSClosed S H d Δ C1 Θ K0 CA ∧
        Claim145CaseALargeKHighSClosed S H d Δ C1 Θ K0 CA := by
  obtain ⟨Klow, hKlow, hlow⟩ := claim145_caseA_lowS_actual_uniform_in_S H hH
    hC1.le hΘ (by linarith) hsource hΔ0.le hΔ1.le
  obtain ⟨Khigh, hKhigh, hhigh⟩ := claim145_caseA_highS_actual_uniform_in_S H hH
    hC1 hΘ.le hΔ0.le hΔ1.le hgap
  let K0 : ℝ := max Klow Khigh
  have hK0 : 2 ≤ K0 := hKlow.trans (le_max_left _ _)
  obtain ⟨Cbounded, hCbounded, hbounded⟩ :=
    exists_claim14_5Bound_caseA_boundedK_uniform_in_S H hH hd2 hC1.le hΘ.le
      (show 1 ≤ K0 by linarith)
  let CA : ℝ := max Cbounded 1
  have hCA : 0 < CA := hCbounded.trans_le (le_max_left _ _)
  refine ⟨K0, CA, hK0, hCA, ?_⟩
  intro S
  refine ⟨?_, ?_, ?_⟩
  · intro K N D s hK hKK hlocal hD hs hsmall
    have hb := hbounded S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
      (by linarith) hKK hlocal hD rfl hs hsmall
    have hb' : ActualClaim145BoundAt S H N D d Δ K s Cbounded := by
      simpa only [ActualClaim145BoundAt, Claim14_5Bound, Nat.ceil_natCast] using hb
    exact hb'.mono_constant S H hH hD hs (le_max_left _ _)
  · intro K N D s hKK hlocal hD hs hsupper hsmall
    have hKlowK : Klow ≤ K := (le_max_left Klow Khigh).trans hKK
    exact (hlow S K N D s hKlowK hlocal hD hs hsupper hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)
  · intro K N D s hKK hlocal hD hs hslower hsmall
    have hKhighK : Khigh ≤ K := (le_max_right Klow Khigh).trans hKK
    exact (hhigh S K N D s hKhighK hlocal hD hs hslower hsmall).mono_constant
      S H hH hD hs (le_max_right _ _)
theorem claim145_source_actual_of_uniform_caseB_uniform_in_S
    (H : Section13HatLayers)
    {d Δ C1 Θ C1min CB : ℝ}
    (hH : Section13HatSourceContract H)
    (hd2 : 2 < d) (hC1pos : 0 < C1) (hΘ : 0 < Θ)
    (hsource : 2 / d < 1 / Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hgap : 0 < d - 2 * Θ)
    (hC1 : C1min ≤ C1)
    (hB : ∀ S : BoundingSieve, Claim145CaseBClosed S H d Δ Θ C1min CB) :
    ∃ C145 : ℝ, 0 < C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 2 ≤ s →
        (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
          sourceSigma (D : ℝ) d ≤ s) →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨K0, CA, _hK0, hCA, hallA⟩ :=
    exists_claim145_caseA_closed_uniform_in_S H hH hd2 hC1pos hΘ hsource
      hΔ0 hΔ1 hgap
  refine ⟨max CA CB, hCA.trans_le (le_max_left _ _), ?_⟩
  intro S K N D s hK hlocal hD hs hregime
  rcases hallA S with ⟨hbounded, hlow, hhigh⟩
  exact claim145_actual_of_closed_source_branches S H hH hC1 hK hlocal hD hs
    hbounded hlow hhigh (hB S) hregime
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
structure Claim145SourceParameterPacket (Δ₀ Δ d Θ : ℝ) : Prop where
  delta0_le_one : Δ₀ ≤ 1
  delta_nonneg : 0 ≤ Δ
  d_pos : 0 < d
  theta_pos : 0 < Θ
  equation14_3 : 2 / d < 1 / Θ
  equation14_4 : 2 / Θ + 3 / d < Δ₀ - Δ
theorem Claim145SourceParameterPacket.two_lt_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    2 < Θ := by
  have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
  have hgap_le : Δ₀ - Δ ≤ 1 := by linarith [h.delta0_le_one, h.delta_nonneg]
  have htwo_div : 2 / Θ < 1 := by linarith [h.equation14_4]
  rw [div_lt_iff₀ h.theta_pos] at htwo_div
  simpa using htwo_div
 theorem Claim145SourceParameterPacket.one_le_theta
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    1 ≤ Θ := (show (1 : ℝ) < 2 by norm_num).trans h.two_lt_theta |>.le
theorem Claim145SourceParameterPacket.highS_gap
    {Δ₀ Δ d Θ : ℝ} (h : Claim145SourceParameterPacket Δ₀ Δ d Θ) :
    0 < d - 2 * Θ := by
  have := h.equation14_3
  rw [div_lt_div_iff₀ h.d_pos h.theta_pos] at this
  linarith
namespace SuzukiClaim145SourceParameters
variable {d Δ Θ : ℝ}
end SuzukiClaim145SourceParameters
end MathlibNt.SieveTheory
end
section
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem exists_claim145_source_complete_uniform_in_S
    (H : Section13HatLayers)
    {Δ₀ Δ d Θ : ℝ}
    (hparam : Claim145SourceParameterPacket Δ₀ Δ d Θ)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
    (hd : 7 / (1 - Δ) < d)
    (hH : Section13HatSourceContract H) :
    ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
      ∀ C1 : ℝ, C1min ≤ C1 →
        ∃ C145 : ℝ, 0 < C145 ∧
          ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
            2 ≤ K → HasDimensionOneLocalProductBound S K →
            2 ≤ D → 2 ≤ s →
            (Real.log (D : ℝ) ≤ C1 * K ^ Θ ∨
              sourceSigma (D : ℝ) d ≤ s) →
            ActualClaim145BoundAt S H N D d Δ K s C145 := by
  obtain ⟨C1min, CB, hC1min, hCB, hB⟩ :=
    claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hparam.one_le_theta hH
  refine ⟨C1min, CB, hC1min, hCB, ?_⟩
  intro C1 hC1
  have hC1pos : 0 < C1 := hC1min.trans_le hC1
  have hd2 : 2 < d := by
    have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
    have hseven : 7 ≤ 7 / (1 - Δ) := by
      rw [le_div_iff₀ hden]
      nlinarith
    linarith
  exact claim145_source_actual_of_uniform_caseB_uniform_in_S H hH hd2 hC1pos
    hparam.theta_pos hparam.equation14_3 hΔ0 hΔ1 hparam.highS_gap hC1 hB
end MathlibNt.SieveTheory
end
section
open Filter Topology Asymptotics
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Claim145OddLowStripSmallLogScalarUniform
    (d Δ C1 Θ : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    ∀ (K : ℝ) (D : ℕ), 2 ≤ K → 2 ≤ D →
      Real.log (D : ℝ) ≤ C1 * K ^ Θ →
      let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
      2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
          (Real.log (D : ℝ)) ^ Δ ≤
        A * Real.exp (Real.sqrt K)
theorem claim145_odd_lowStrip_smallLog_scalarUniform_one
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ K0 : ℝ, 2 ≤ K0 ∧
      ∀ (K : ℝ) (D : ℕ), K0 ≤ K → 2 ≤ D →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
        2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
            (Real.log (D : ℝ)) ^ Δ ≤ Real.exp (Real.sqrt K) := by
  have hpre := claim145_caseA_lowS_146_prefactor_eventually
    hC1 hΘ hd hsource hΔ0 hΔ1 (show (0 : ℝ) ≤ 0 by norm_num)
  have hratio := h2Sieve_oddLowStrip_eventually_two_mul_localRatio_le_exp_half hC1 hΘ.le
  have hall : ∀ᶠ K : ℝ in atTop,
      (2 ≤ K ∧ ∀ D s : ℝ, 2 ≤ D → 2 ≤ s →
        s ≤ Real.sqrt K / Real.log K → Real.log D ≤ C1 * K ^ Θ →
        (Real.log D / Real.log 2) * (1 + K / Real.log 2) *
          (Real.log D) ^ (1 + Δ) * sourceSigma D d * Real.exp (0 * s) ≤
            Real.exp (Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ ∀ D : ℝ, 2 ≤ D → Real.log D ≤ C1 * K ^ Θ →
        2 * ((Real.log D / Real.log 2) * (1 + K / Real.log 2)) ≤
          Real.exp (Real.sqrt K / 2)) ∧
      (2 ≤ K ∧ 2 ≤ Real.sqrt K / Real.log K) :=
    hpre.and (hratio.and h2Sieve_oddLowStrip_eventually_two_le_sqrt_div_log)
  rcases eventually_atTop.1 hall with ⟨K0, hK0⟩
  refine ⟨K0, ?_, ?_⟩
  · exact (hK0 K0 le_rfl).1.1
  · intro K D hKK hD hsmall
    let L : ℝ := Real.log (D : ℝ)
    let R : ℝ := (L / Real.log 2) * (1 + K / Real.log 2)
    have hk := hK0 K hKK
    have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hpreK := hk.1.2 (D : ℝ) 2 hDreal (by norm_num)
      hk.2.2.2 hsmall
    have hratioK := hk.2.1.2 (D : ℝ) hDreal hsmall
    have hL : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hR0 : 0 ≤ R := by
      dsimp [R]
      have hKnonneg : 0 ≤ K := by linarith [hk.1.1]
      exact mul_nonneg (div_nonneg hL.le (Real.log_pos (by norm_num)).le)
        (by positivity)
    have hP0 : 0 ≤ R * L ^ (1 + Δ) * sourceSigma (D : ℝ) d := by
      exact mul_nonneg (mul_nonneg hR0
        (Real.rpow_nonneg hL.le _)) (sourceSigma_pos_of_nat_two_le hD).le
    have hmul := mul_le_mul hratioK (by simpa [L, R] using hpreK)
      hP0 (Real.exp_pos _).le
    have hpow : L ^ (1 + Δ) = L * L ^ Δ := by
      rw [Real.rpow_add hL]
      simp
    dsimp only
    rw [show Real.exp (Real.sqrt K / 2) * Real.exp (Real.sqrt K / 2) =
      Real.exp (Real.sqrt K) by rw [← Real.exp_add]; congr 1; ring] at hmul
    rw [hpow] at hmul
    dsimp [R, L] at hmul ⊢
    nlinarith
theorem claim145_odd_lowStrip_smallLog_scalarUniform
    {d Δ C1 Θ : ℝ}
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    Claim145OddLowStripSmallLogScalarUniform d Δ C1 Θ := by
  rcases claim145_odd_lowStrip_smallLog_scalarUniform_one
      hC1 hΘ hd hsource hΔ0 hΔ1 with ⟨K0, hK0, hscalar⟩
  let A : ℝ := Real.exp (Real.sqrt K0)
  refine ⟨A, (Real.exp_pos _).le, ?_⟩
  intro K D hK hD hsmall
  by_cases hlarge : K0 ≤ K
  · have hs := hscalar K D hlarge hD hsmall
    have hA1 : 1 ≤ A := by
      dsimp [A]
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (Real.sqrt_nonneg K0)
    exact hs.trans (by
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hA1 (Real.exp_pos (Real.sqrt K)).le)
  · have hKK0 : K ≤ K0 := le_of_not_ge hlarge
    have hpow : K ^ Θ ≤ K0 ^ Θ :=
      Real.rpow_le_rpow (by linarith) hKK0 hΘ.le
    have hsmall0 : Real.log (D : ℝ) ≤ C1 * K0 ^ Θ :=
      hsmall.trans (mul_le_mul_of_nonneg_left hpow hC1)
    have hs0 := hscalar K0 D le_rfl hD hsmall0
    let L : ℝ := Real.log (D : ℝ)
    let R : ℝ := (L / Real.log 2) * (1 + K / Real.log 2)
    let R0 : ℝ := (L / Real.log 2) * (1 + K0 / Real.log 2)
    have hL : 0 < L := by
      dsimp [L]
      exact Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hR : R ≤ R0 := by
      dsimp [R, R0]
      gcongr
    have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
    have hRsq : R ^ 2 ≤ R0 ^ 2 := by
      have hR0nonneg : 0 ≤ R0 := hRnonneg.trans hR
      nlinarith
    have hleft :
        2 * R ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ := by
      gcongr
      exact (sourceSigma_pos_of_nat_two_le hD).le
    have hs0' :
        2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          Real.exp (Real.sqrt K0) := by
      simpa [R0, L] using hs0
    have hexpK : 1 ≤ Real.exp (Real.sqrt K) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (Real.sqrt_nonneg K)
    calc
      2 * R ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ ≤
          2 * R0 ^ 2 * L * sourceSigma (D : ℝ) d * L ^ Δ := hleft
      _ ≤ Real.exp (Real.sqrt K0) := hs0'
      _ = A * 1 := by simp [A]
      _ ≤ A * Real.exp (Real.sqrt K) :=
        mul_le_mul_of_nonneg_left hexpK (Real.exp_pos _).le
end MathlibNt.SieveTheory
end
section
open scoped Classical BigOperators
open Filter Finset Set Topology
namespace MathlibNt.SieveTheory
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiActualT_odd_lowStrip_le_exp_sourceL
    (S : BoundingSieve) {N D z : ℕ} {K s : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hD : 1 < D) (hs : 1 < s)
    (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
    suzukiActualT S N D z ≤ Real.exp (suzukiSourceL (z : ℝ) K) := by
  let L := suzukiSourceL (z : ℝ) K
  have hs0 : 0 < s := by linarith
  have hDreal : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hroot : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
    Real.one_lt_rpow hDreal (one_div_pos.mpr hs0)
  have hz2 : 2 ≤ z := by
    have hz1 : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      rw [Nat.lt_ceil]
      exact_mod_cast hroot
    rw [hz]
    omega
  have hL : 0 ≤ L := by
    let A : ℝ := ∑ p ∈ suzukiSupportedBelow S z, S.nu p
    have hA : 0 ≤ A := by
      apply Finset.sum_nonneg
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).1
      exact (S.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hpP)
        (Nat.mem_primeFactors.mp hpP).2.1).le
    have hAL : A ≤ L := by
      dsimp only [A, L]
      rw [suzukiPrimeMassBelow_natCast S z]
      exact lemmaFourteenOne_localProduct_mass hlocal (by exact_mod_cast hz2)
    exact hA.trans hAL
  have htail : suzukiActualT S N D z ≤ suzukiExponentialTail L 0 := by
    apply suzukiActualT_le_exponentialTail_of_support S hL
    · intro n hn
      omega
    · intro n
      dsimp only [L]
      exact suzukiLemma14_1_pointwise_of_localProduct S n D z hlocal hz2
  have hexp := (suzuki_lemma14_2_infinite_tail L 0 hL).2
  simpa [suzukiExponentialTail] using htail.trans hexp
theorem odd_lowStrip_half_le_errorEnvelope
    {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hD : 1 < D) (hs1 : 1 < s) (hs2 : s ≤ 2) :
    (1 / 2 : ℝ) ≤ errorEnvelope H N D d s := by
  have hs0 : 0 < s := by linarith
  have hlog : 0 < Real.log D := Real.log_pos hD
  have hbase : 1 ≤ 1 + s ^ d / Real.log D := by
    have : 0 ≤ s ^ d / Real.log D :=
      div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
    linarith
  have hpow : 1 ≤ (1 + s ^ d / Real.log D) ^ s :=
    Real.one_le_rpow hbase hs0.le
  have hinit : weightedHat H .plus s = 1 := by
    have hi := hH.initial_plus s hs0 (by linarith)
    norm_num at hi ⊢
    try exact hi
  have hweighted : s * H.Tplus s = 1 / s := by
    have hh : s ^ 2 * H.Tplus s = 1 := by
      simpa [weightedHat, Section13HatLayers.T] using hinit
    field_simp [ne_of_gt hs0]
    nlinarith
  have hTs : 0 ≤ s * H.Tplus s :=
    mul_nonneg hs0.le (hH.positive .plus s hs0).le
  rw [errorEnvelope_odd hN]
  calc
    (1 / 2 : ℝ) ≤ 1 / s := by
      apply (div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hs0).2
      linarith
    _ = s * H.Tplus s := hweighted.symm
    _ ≤ (1 + s ^ d / Real.log D) ^ s * s * H.Tplus s := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpow hTs
theorem one_le_lowStrip_localFactor_mul_claimV
    (S : BoundingSieve) {D : ℕ} {K : ℝ}
    (hlocal : HasDimensionOneLocalProductBound S K) (hD : 2 ≤ D) :
    1 ≤ ((Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)) *
      claim14_5VProduct S (D : ℝ) := by
  exact MathlibNt.SieveTheory.one_le_claim145_local_factor_mul_vProduct S hlocal hD
theorem claim145_odd_lowStrip_pointwise_of_scalar
    (S : BoundingSieve) (H : Section13HatLayers)
    {N D : ℕ} {d Δ K s A : ℝ}
    (hH : Section13HatContract H 2) (hN : Odd N)
    (hlocal : HasDimensionOneLocalProductBound S K)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 2 ≤ D) (hs1 : 1 < s) (hs2 : s ≤ 2)
    (hscalar :
      let R := (Real.log (D : ℝ) / Real.log 2) * (1 + K / Real.log 2)
      2 * R ^ 2 * Real.log (D : ℝ) * sourceSigma (D : ℝ) d *
          (Real.log (D : ℝ)) ^ Δ ≤ A * Real.exp (Real.sqrt K)) :
    ActualClaim145BoundAt S H N D d Δ K s A := by
  let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let L := Real.log (D : ℝ)
  let R := (L / Real.log 2) * (1 + K / Real.log 2)
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hL : 0 < L := by dsimp [L]; exact Real.log_pos hD1
  have hs0 : 0 < s := by linarith
  have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
    exact Real.rpow_le_self_of_one_le hD1.le ((div_le_one hs0).2 hs1.le)
  have hzD : z ≤ D := by
    dsimp [z]
    exact Nat.ceil_le.mpr hrootD
  have hz2 : 2 ≤ z := by
    have hroot1 : (1 : ℝ) < (D : ℝ) ^ (1 / s) :=
      Real.one_lt_rpow hD1 (one_div_pos.mpr hs0)
    have hz1 : 1 < ⌈(D : ℝ) ^ (1 / s)⌉₊ := by
      rw [Nat.lt_ceil]
      exact_mod_cast hroot1
    dsimp [z]
    omega
  have hlogz : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hlogzD : Real.log (z : ℝ) ≤ L := by
    dsimp [L]
    exact Real.log_le_log (by exact_mod_cast (show 0 < z by omega))
      (by exact_mod_cast hzD)
  have hKfactor : 0 < 1 + K / Real.log 2 := by
    positivity
  have hexpL : Real.exp (suzukiSourceL (z : ℝ) K) ≤ R := by
    have hzratio : 0 < Real.log (z : ℝ) / Real.log 2 := by positivity
    have heq : Real.exp (suzukiSourceL (z : ℝ) K) =
        (Real.log (z : ℝ) / Real.log 2) * (1 + K / Real.log 2) := by
      unfold suzukiSourceL
      rw [Real.exp_add, Real.exp_log hzratio, Real.exp_log hKfactor]
    rw [heq]
    dsimp [R, L]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hlogzD (Real.log_pos (by norm_num)).le)
      hKfactor.le
  have hT := suzukiActualT_odd_lowStrip_le_exp_sourceL (N := N) S hlocal
    (show 1 < D by omega) hs1 rfl
  have hE := odd_lowStrip_half_le_errorEnvelope (d := d) hH hN hD1 hs1 hs2
  have hRV := one_le_lowStrip_localFactor_mul_claimV S hlocal hD
  have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
    unfold claim14_5VProduct
    apply Finset.prod_nonneg
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    exact sub_nonneg.mpr (S.nu_lt_one_of_prime p
      (Nat.prime_of_mem_primeFactors hpS) (Nat.mem_primeFactors.mp hpS).2.1).le
  have hsigma : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hpow : 0 < L ^ Δ := Real.rpow_pos_of_pos hL _
  have hsc : 2 * R ^ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ ≤
      A * Real.exp (Real.sqrt K) := by simpa [R, L, mul_assoc] using hscalar
  have htarget : R ≤ A * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K s := by
    unfold claim14_5Scale
    rw [Real.rpow_neg (by exact hL.le)]
    have hden : 0 < L * sourceSigma (D : ℝ) d := mul_pos hL hsigma
    have hR0 : 0 ≤ R := by dsimp [R]; positivity
    have hRsqV : R ≤ R ^ 2 * claim14_5VProduct S (D : ℝ) := by
      have hh := mul_le_mul_of_nonneg_left hRV hR0
      nlinarith
    have hcoef0 : 0 ≤ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ := by positivity
    have hleft := mul_le_mul_of_nonneg_right hRsqV hcoef0
    have hmul := mul_le_mul_of_nonneg_left hsc hV0
    have hcore :
        2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ ≤
          claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := by
      calc
        2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ =
            R * (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := by ring
        _ ≤ (R ^ 2 * claim14_5VProduct S (D : ℝ)) *
            (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := hleft
        _ = claim14_5VProduct S (D : ℝ) *
            (2 * R ^ 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) := by ring
        _ ≤ claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := hmul
    have hEscale := mul_le_mul_of_nonneg_left hE
      (show 0 ≤ 2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) by positivity)
    rw [show A * (claim14_5VProduct S (D : ℝ) *
        (Real.exp (Real.sqrt K) / (L * sourceSigma (D : ℝ) d)) *
        errorEnvelope H N (D : ℝ) d s * (L ^ Δ)⁻¹) =
      (2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
        errorEnvelope H N (D : ℝ) d s) /
          (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) by
            field_simp [hden.ne', hpow.ne']]
    apply (le_div_iff₀ (show 0 < 2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ by
      positivity)).2
    calc
      R * (2 * (L * sourceSigma (D : ℝ) d) * L ^ Δ) =
          2 * R * (L * sourceSigma (D : ℝ) d) * L ^ Δ := by ring
      _ ≤ claim14_5VProduct S (D : ℝ) * (A * Real.exp (Real.sqrt K)) := hcore
      _ ≤ 2 * A * claim14_5VProduct S (D : ℝ) * Real.exp (Real.sqrt K) *
          errorEnvelope H N (D : ℝ) d s := by nlinarith
  unfold ActualClaim145BoundAt
  exact hT.trans (hexpL.trans htarget)
end MathlibNt.SieveTheory
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Lemma1028PlusAssembly
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi
noncomputable def phiPlus (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  xiPhase ξ s + c * s
noncomputable def psiPlus (r ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  phiPlus ξ c s - Real.log (r (s + 1))
noncomputable def envelopePlus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  R s * Real.exp (phiPlus ξ c s)
noncomputable def logEnvelopePlus (R ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  Real.log (R s) + xiPhase ξ s + c * s
@[simp]
lemma exp_neg_psiPlus
    {r ξ : ℝ → ℝ} {c t : ℝ} (hr : 0 < r (t + 1)) :
    Real.exp (-psiPlus r ξ c t) =
      r (t + 1) * Real.exp (-phiPlus ξ c t) := by
  rw [psiPlus, neg_sub, Real.exp_sub, Real.exp_log hr]
  rw [Real.exp_neg]
  rfl
theorem logEnvelopePlus_hasDerivAt
    {R ξ : ℝ → ℝ} (hξ : Proposition1020Xi ξ) {c s : ℝ}
    (hs : 0 < s) (hR : 0 < R s)
    (hDDE : HasDerivAt R (-(2 * R s + R (s - 1)) / s) s) :
    HasDerivAt (logEnvelopePlus R ξ c)
      (-R (s - 1) / (s * R s) + ξ s + c - 2 / s) s := by
  have hlog := hDDE.log (ne_of_gt hR)
  have hphase := xiPhase_hasDerivAt hξ s
  have hlin : HasDerivAt (fun u : ℝ => c * u) c s := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c
  have hsum := (hlog.add hphase).add hlin
  have hcoeff :
      (-(2 * R s + R (s - 1)) / s) / R s + ξ s + c =
        -R (s - 1) / (s * R s) + ξ s + c - 2 / s := by
    field_simp [ne_of_gt hs, ne_of_gt hR]
    ring
  have hfun :
      ((fun y : ℝ => Real.log (R y)) + xiPhase ξ + fun u : ℝ => c * u) =
        logEnvelopePlus R ξ c := by
    funext u
    rfl
  rw [hfun] at hsum
  exact hsum.congr_deriv hcoeff
structure PlusFirstCrossing
    (R ξ : ℝ → ℝ) (c β s₀ : ℝ) where
  s : ℝ
  slope : ℝ → ℝ
  beta_lt_s₀ : β < s₀
  s₀_lt_s : s₀ < s
  beta_add_one_le_s : β + 1 ≤ s
  slope_continuousOn : ContinuousOn slope (Ioc β s)
  logEnvelope_continuousOn :
    ContinuousOn (logEnvelopePlus R ξ c) (Icc β s)
  hasDeriv : ∀ u ∈ Ioc β s,
    HasDerivAt (logEnvelopePlus R ξ c) (slope u) u
  initial_pos : ∀ u ∈ Icc β s₀, 0 < slope u
  before_crossing_pos : ∀ u, s₀ < u → u < s → 0 < slope u
  crossing_nonpos : slope s ≤ 0
lemma PlusFirstCrossing.slope_pos_before
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀)
    {u : ℝ} (hβu : β ≤ u) (hus : u < w.s) :
    0 < w.slope u := by
  by_cases hu : u ≤ s₀
  · exact w.initial_pos u ⟨hβu, hu⟩
  · exact w.before_crossing_pos u (lt_of_not_ge hu) hus
lemma PlusFirstCrossing.slope_at_crossing_eq_zero
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    w.slope w.s = 0 := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hsub : 𝓝[<] w.s ≤ 𝓝[Ioc β w.s] w.s := by
    rw [Filter.le_def]
    intro U hU
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU ⊢
    obtain ⟨V, hV, hVU⟩ := hU
    refine ⟨V ∩ Ioi β, inter_mem hV (Ioi_mem_nhds hβs), ?_⟩
    intro u hu
    exact hVU ⟨hu.1.1, ⟨hu.1.2, hu.2.le⟩⟩
  have hsI : w.s ∈ Ioc β w.s := ⟨hβs, le_rfl⟩
  have hlim : Tendsto w.slope (𝓝[<] w.s) (𝓝 (w.slope w.s)) :=
    (w.slope_continuousOn w.s hsI).mono_left hsub
  have hevent : ∀ᶠ u in 𝓝[<] w.s, 0 ≤ w.slope u := by
    filter_upwards [eventually_mem_nhdsWithin,
      Filter.Eventually.filter_mono nhdsWithin_le_nhds (Ioi_mem_nhds hβs)] with u hus hβu
    exact (w.slope_pos_before hβu.le hus).le
  exact le_antisymm w.crossing_nonpos (ge_of_tendsto hlim hevent)
lemma PlusFirstCrossing.stationary
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    HasDerivAt (logEnvelopePlus R ξ c) 0 w.s := by
  have hsI : w.s ∈ Ioc β w.s :=
    ⟨w.beta_lt_s₀.trans w.s₀_lt_s, le_rfl⟩
  simpa [w.slope_at_crossing_eq_zero] using w.hasDeriv w.s hsI
lemma PlusFirstCrossing.stationary_equation
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hξ : Proposition1020Xi ξ)
    (w : PlusFirstCrossing R ξ c β s₀) :
    ξ w.s + c - 2 / w.s = R (w.s - 1) / (w.s * R w.s) := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  have hs0 : 0 < w.s := by linarith [h.beta_ge_one]
  have hRs : 0 < R w.s := h.positive w.s (by
    linarith [w.beta_add_one_le_s])
  have hd := logEnvelopePlus_hasDerivAt hξ (c := c) hs0 hRs
    (h.original_dde w.s hβs)
  have hz := w.stationary
  have heq := hz.unique hd
  have hneg :
      -R (w.s - 1) / (w.s * R w.s) =
        -(R (w.s - 1) / (w.s * R w.s)) := by ring
  rw [hneg] at heq
  linarith
lemma PlusFirstCrossing.log_monotoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (w : PlusFirstCrossing R ξ c β s₀) :
    MonotoneOn (logEnvelopePlus R ξ c) (Icc β w.s) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc β w.s)
    w.logEnvelope_continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.hasDeriv u ⟨hu.1, hu.2.le⟩).hasDerivWithinAt
  · intro u hu
    rw [interior_Icc] at hu
    exact (w.slope_pos_before hu.1.le hu.2).le
lemma envelopePlus_eq_exp_logEnvelopePlus_of_pos
    {R ξ : ℝ → ℝ} {c t : ℝ} (hRt : 0 < R t) :
    envelopePlus R ξ c t = Real.exp (logEnvelopePlus R ξ c t) := by
  rw [logEnvelopePlus, envelopePlus, phiPlus]
  calc
    R t * Real.exp (xiPhase ξ t + c * t) =
        Real.exp (Real.log (R t)) * Real.exp (xiPhase ξ t + c * t) := by
          rw [Real.exp_log hRt]
    _ = Real.exp (Real.log (R t) + (xiPhase ξ t + c * t)) := by
          rw [← Real.exp_add]
    _ = Real.exp (Real.log (R t) + xiPhase ξ t + c * t) := by
          congr 1
          ring
lemma PlusFirstCrossing.envelope_monotoneOn
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : PlusFirstCrossing R ξ c β s₀) :
    MonotoneOn (envelopePlus R ξ c) (Icc β w.s) := by
  intro x hx y hy hxy
  have hRx : 0 < R x := h.positive x (by linarith [hx.1])
  have hRy : 0 < R y := h.positive y (by linarith [hy.1])
  rw [envelopePlus_eq_exp_logEnvelopePlus_of_pos hRx,
    envelopePlus_eq_exp_logEnvelopePlus_of_pos hRy]
  exact Real.exp_le_exp.mpr (w.log_monotoneOn hx hy hxy)
theorem PlusFirstCrossing.window_order
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (w : PlusFirstCrossing R ξ c β s₀)
    {t : ℝ} (ht : t ∈ Icc (w.s - 1) w.s) :
    envelopePlus R ξ c (w.s - 1) ≤ envelopePlus R ξ c t ∧
      envelopePlus R ξ c t ≤ envelopePlus R ξ c w.s := by
  have hleftI : w.s - 1 ∈ Icc β w.s := by
    constructor <;> linarith [w.beta_add_one_le_s]
  have htI : t ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s, ht.1], ht.2⟩
  have hsI : w.s ∈ Icc β w.s :=
    ⟨by linarith [w.beta_add_one_le_s], le_rfl⟩
  exact ⟨w.envelope_monotoneOn h hleftI htI ht.1,
    w.envelope_monotoneOn h htI hsI ht.2⟩
theorem plus_pairing_weighted_identity
    {R ξ : ℝ → ℝ} {β c s : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hβs : β < s) (hs2 : 2 ≤ s) :
    s * explicitKappaOneAdjointPlus s * R s =
      ∫ t in s - 1..s,
        envelopePlus R ξ c t *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
  have hp := h.pairing_zero s hβs
  rw [hadj] at hp
  rw [hp]
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (s - 1) s := by
    simpa [uIcc_of_le (by linarith : s - 1 ≤ s)] using ht
  have hr : 0 < explicitKappaOneAdjointPlus (t + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith [ht'.1])
  change explicitKappaOneAdjointPlus (t + 1) * R t =
    envelopePlus R ξ c t *
      Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)
  rw [exp_neg_psiPlus hr]
  dsimp [envelopePlus]
  have hexp : Real.exp (phiPlus ξ c t) * Real.exp (-phiPlus ξ c t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc
    explicitKappaOneAdjointPlus (t + 1) * R t =
        explicitKappaOneAdjointPlus (t + 1) * R t *
          (Real.exp (phiPlus ξ c t) * Real.exp (-phiPlus ξ c t)) := by
            rw [hexp, mul_one]
    _ = R t * Real.exp (phiPlus ξ c t) *
          (explicitKappaOneAdjointPlus (t + 1) *
            Real.exp (-phiPlus ξ c t)) := by ring
theorem plus_pairing_ge_leftEndpoint_kernel
    {R ξ : ℝ → ℝ} {c β s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : PlusFirstCrossing R ξ c β s₀)
    (hs2 : 2 ≤ w.s)
    (hprodInt : IntervalIntegrable
      (fun t => envelopePlus R ξ c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s)
    (hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t))
      volume (w.s - 1) w.s) :
    envelopePlus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) ≤
      w.s * explicitKappaOneAdjointPlus w.s * R w.s := by
  have hβs : β < w.s := w.beta_lt_s₀.trans w.s₀_lt_s
  rw [plus_pairing_weighted_identity h hadj hβs hs2]
  calc
    envelopePlus R ξ c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) =
      ∫ t in w.s - 1..w.s,
        envelopePlus R ξ c (w.s - 1) *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
            rw [intervalIntegral.integral_const_mul]
    _ ≤ ∫ t in w.s - 1..w.s,
        envelopePlus R ξ c t *
          Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t) := by
            apply intervalIntegral.integral_mono_on (by linarith)
            · exact hkernelInt.const_mul _
            · exact hprodInt
            · intro t ht
              exact mul_le_mul_of_nonneg_right
                ((w.window_order h ht).1) (Real.exp_pos _).le
noncomputable def plusPairingScalarRatio
    (ξ : ℝ → ℝ) (c s : ℝ) : ℝ :=
  (ξ s + c - 2 / s) *
    (∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c t)) /
    Real.exp (-psiPlus explicitKappaOneAdjointPlus ξ c (s - 1))
theorem plusFirstCrossing_scalarRatio_le_one
    {R : ℝ → ℝ} {β c s₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (w : PlusFirstCrossing R xi c β s₀) :
    plusPairingScalarRatio xi c w.s ≤ 1 := by
  have hs2 : 2 ≤ w.s := by linarith [h.beta_ge_one, w.beta_add_one_le_s]
  have hs0 : 0 < w.s := by linarith
  have hRs : 0 < R w.s := h.positive w.s (by
    linarith [w.beta_add_one_le_s])
  have hadjs : 0 < explicitKappaOneAdjointPlus w.s :=
    explicitKappaOneAdjointPlus_pos hs2
  have hkernelCont : ContinuousOn
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hadjpos : 0 < explicitKappaOneAdjointPlus (t + 1) :=
      explicitKappaOneAdjointPlus_pos (by linarith [ht.1])
    have hadjcont : ContinuousAt
        (fun u : ℝ => explicitKappaOneAdjointPlus (u + 1)) t := by
      dsimp [explicitKappaOneAdjointPlus]
      fun_prop
    have hphase : ContinuousAt (phiPlus xi c) t := by
      exact ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).add
        (by simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul c)).continuousAt
    have hpsi : ContinuousAt (psiPlus explicitKappaOneAdjointPlus xi c) t :=
      hphase.sub (hadjcont.log (ne_of_gt hadjpos))
    exact (Real.continuous_exp.continuousAt.comp hpsi.neg).continuousWithinAt
  have hkernelInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hkernelCont.intervalIntegrable_of_Icc (by linarith)
  have hprodCont : ContinuousOn
      (fun t => envelopePlus R xi c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      (Icc (w.s - 1) w.s) := by
    intro t ht
    have hRc : ContinuousAt R t :=
      h.continuous.continuousAt
        (Ioi_mem_nhds (by linarith [w.beta_add_one_le_s, ht.1]))
    have hphase : ContinuousAt (phiPlus xi c) t := by
      exact ((xiPhase_hasDerivAt canonicalXi_proposition1020 t).add
        (by simpa only [id_eq, mul_one] using
          (hasDerivAt_id t).const_mul c)).continuousAt
    exact (hRc.mul (Real.continuous_exp.continuousAt.comp hphase)).continuousWithinAt.mul
      (hkernelCont t ht)
  have hprodInt : IntervalIntegrable
      (fun t => envelopePlus R xi c t *
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (w.s - 1) w.s :=
    hprodCont.intervalIntegrable_of_Icc (by linarith)
  have hpair := plus_pairing_ge_leftEndpoint_kernel h hadj w hs2 hprodInt hkernelInt
  have hAeq := w.stationary_equation h canonicalXi_proposition1020
  have hdenPos : 0 < w.s * explicitKappaOneAdjointPlus w.s * R w.s :=
    mul_pos (mul_pos hs0 hadjs) hRs
  have hratio : plusPairingScalarRatio xi c w.s =
      (envelopePlus R xi c (w.s - 1) *
        (∫ t in w.s - 1..w.s,
          Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))) /
        (w.s * explicitKappaOneAdjointPlus w.s * R w.s) := by
    unfold plusPairingScalarRatio
    have hadjs' : 0 < explicitKappaOneAdjointPlus (w.s - 1 + 1) := by
      simpa only [sub_add_cancel] using hadjs
    rw [hAeq, exp_neg_psiPlus hadjs']
    simp only [sub_add_cancel]
    dsimp [envelopePlus]
    field_simp [ne_of_gt hs0, ne_of_gt hRs, ne_of_gt hadjs,
      Real.exp_ne_zero]
    have hcancel :
        Real.exp (-phiPlus xi c (w.s - 1)) *
          Real.exp (phiPlus xi c (w.s - 1)) = 1 := by
      rw [← Real.exp_add]
      simp
    let I : ℝ := R (w.s - 1) * (∫ t in w.s - 1..w.s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
    change I = I * Real.exp (-phiPlus xi c (w.s - 1)) *
      Real.exp (phiPlus xi c (w.s - 1))
    calc
      I = I * 1 := by ring
      _ = I * (Real.exp (-phiPlus xi c (w.s - 1)) *
            Real.exp (phiPlus xi c (w.s - 1))) := by rw [hcancel]
      _ = _ := by ring
  rw [hratio]
  exact (div_le_one hdenPos).2 hpair
def ProducesPlusFirstCrossing
    (R : ℝ → ℝ) (β c S : ℝ) : Prop :=
  ∀ v, S ≤ v → normalizedMinusBase R xi v + c ≤ 0 →
    ∃ w : PlusFirstCrossing R xi c β S, S ≤ w.s
lemma normalizedMinusBase_continuousAt
    {R : ℝ → ℝ} {β s : ℝ} (h : FirstCrossingDDEApparatus R β)
    (hβs : β < s) : ContinuousAt (normalizedMinusBase R xi) s := by
  exact Section10MinusFirstCrossingProducer.normalizedMinusBase_continuousAt h hβs
theorem plusFirstCrossing_of_reaches
    {R : ℝ → ℝ} {β c S v : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, 0 < normalizedMinusBase R xi u + c)
    (hSv : S ≤ v) (hv : normalizedMinusBase R xi v + c ≤ 0) :
    ∃ w : PlusFirstCrossing R xi c β S, S ≤ w.s := by
  let f : ℝ → ℝ := fun u => normalizedMinusBase R xi u + c
  let K : Set ℝ := Icc S v ∩ f ⁻¹' Iic 0
  have hfcont : ContinuousOn f (Icc S v) := by
    intro u hu
    exact ((normalizedMinusBase_continuousAt h (hβS.trans_le hu.1)).add
      continuousAt_const).continuousWithinAt
  have hKclosed : IsClosed K :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hKcompact : IsCompact K :=
    isCompact_Icc.of_isClosed_subset hKclosed inter_subset_left
  have hvK : v ∈ K := ⟨⟨hSv, le_rfl⟩, hv⟩
  obtain ⟨s, hsK, hsleast⟩ := hKcompact.exists_isLeast ⟨v, hvK⟩
  have hSs : S ≤ s := hsK.1.1
  have hsv : s ≤ v := hsK.1.2
  have hcross : f s ≤ 0 := hsK.2
  have hSlt : S < s := by
    apply lt_of_le_of_ne hSs
    intro hEq
    have hfS : 0 < f S := hinitial S ⟨hβS.le, le_rfl⟩
    rw [← hEq] at hcross
    exact (not_le_of_gt hfS) hcross
  have hslopeCont : ContinuousOn f (Ioc β s) := by
    intro u hu
    exact ((normalizedMinusBase_continuousAt h hu.1).add
      continuousAt_const).continuousWithinAt
  have hlogCont : ContinuousOn (logEnvelopePlus R xi c) (Icc β s) := by
    intro u hu
    have huR : β - 1 < u := by linarith [hu.1]
    have hRu : 0 < R u := h.positive u huR
    have hRc : ContinuousAt R u :=
      h.continuous.continuousAt (Ioi_mem_nhds huR)
    have hphase : ContinuousAt (xiPhase xi) u :=
      (xiPhase_hasDerivAt canonicalXi_proposition1020 u).continuousAt
    exact ((hRc.log (ne_of_gt hRu)).add hphase |>.add
      ((hasDerivAt_id u).const_mul c).continuousAt).continuousWithinAt
  have hderiv : ∀ u ∈ Ioc β s,
      HasDerivAt (logEnvelopePlus R xi c) (f u) u := by
    intro u hu
    have hu0 : 0 < u := by linarith [h.beta_ge_one, hu.1]
    have hRu : 0 < R u := h.positive u (by linarith [hu.1])
    have hd := logEnvelopePlus_hasDerivAt canonicalXi_proposition1020
      (c := c) hu0 hRu (h.original_dde u hu.1)
    convert hd using 1
    dsimp [f, normalizedMinusBase]
    ring
  have hbefore : ∀ u, S < u → u < s → 0 < f u := by
    intro u hSu hus
    have huv : u ≤ v := le_trans hus.le hsv
    by_contra hn
    have hfu : f u ≤ 0 := le_of_not_gt hn
    have huK : u ∈ K := ⟨⟨hSu.le, huv⟩, hfu⟩
    exact (not_le_of_gt hus) (hsleast huK)
  let w : PlusFirstCrossing R xi c β S :=
    { s := s
      slope := f
      beta_lt_s₀ := hβS
      s₀_lt_s := hSlt
      beta_add_one_le_s := hβoneS.trans hSs
      slope_continuousOn := hslopeCont
      logEnvelope_continuousOn := hlogCont
      hasDeriv := hderiv
      initial_pos := hinitial
      before_crossing_pos := hbefore
      crossing_nonpos := hcross }
  exact ⟨w, hSs⟩
theorem producesPlusFirstCrossing
    {R : ℝ → ℝ} {β c S : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hβS : β < S) (hβoneS : β + 1 ≤ S)
    (hinitial : ∀ u ∈ Icc β S, 0 < normalizedMinusBase R xi u + c) :
    ProducesPlusFirstCrossing R β c S := by
  intro v hSv hv
  exact plusFirstCrossing_of_reaches h hβS hβoneS hinitial hSv hv
structure Section10PlusCommonMajorant (R : ℝ → ℝ) where
  cPlus : ℝ
  cutoff : ℝ
  one_le_cPlus : 1 ≤ cPlus
  four_le_cutoff : 4 ≤ cutoff
  envelope_slope_nonneg : ∀ s, cutoff ≤ s →
    0 ≤ -(R (s - 1)) + s * (xi s + cPlus - 2 / s) * R s
end Section10Lemma1028PlusAssembly
namespace Section10Equation1055UniformStationary
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053NonCircular
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
end Section10Equation1055UniformStationary
end
section
open Set Filter Topology MeasureTheory intervalIntegral
open scoped Interval
namespace Section10Equation1055SourceExpansion
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10Equation1053NonCircular
open Section10Equation1053KernelExpansion
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
open Section10Equation1055UniformStationary
open Section10Equation1056ScalarAbsorption
lemma psiPlus_kappaOne_hasDerivAt
    {c s : ℝ} (hs : 1 ≤ s) :
    HasDerivAt (psiPlus explicitKappaOneAdjointPlus xi c)
      (xi s + c - kappaOneLogSlope s) s := by
  have hpos : 0 < explicitKappaOneAdjointPlus (s + 1) :=
    explicitKappaOneAdjointPlus_pos (by linarith)
  have hadj0 : HasDerivAt explicitKappaOneAdjointPlus
      (2 * (s + 1) - 2) (s + 1) := by
    have hp := ((hasDerivAt_pow 2 (s + 1)).sub
      ((hasDerivAt_id (s + 1)).const_mul 2) |>.add_const (1 / 2))
    exact hp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))
      |>.congr_deriv (by norm_num)
  have hadj := hadj0.comp s ((hasDerivAt_id s).add_const 1)
  have hlog := hadj.log (ne_of_gt hpos)
  have hphase := (xiPhase_hasDerivAt canonicalXi_proposition1020 s).add
    (by simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul c)
  have hout := hphase.sub hlog
  have hden : 2 * s ^ 2 - 1 ≠ 0 := by nlinarith [sq_nonneg s]
  have hadjNe : explicitKappaOneAdjointPlus (s + 1) ≠ 0 := ne_of_gt hpos
  have hslope : (2 * (s + 1) - 2) * 1 /
      (explicitKappaOneAdjointPlus ∘ fun x => id x + 1) s =
        kappaOneLogSlope s := by
    simp only [Function.comp_apply, id_eq]
    dsimp [explicitKappaOneAdjointPlus, kappaOneLogSlope]
    apply (div_eq_div_iff hadjNe hden).2
    dsimp [explicitKappaOneAdjointPlus]
    ring
  apply (hout.congr_deriv (by rw [hslope])).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun _ => rfl)
lemma one_div_le_xi_deriv {u : ℝ} (hu : 1 < u) :
    1 / u ≤ deriv xi u := by
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < xi u := xi_pos hu
  have hB : 0 < u * (xi u - 1) + 1 := by
    have hD := xiSlope_pos hu
    rw [xiSlope_eq hu] at hD
    rcases div_pos_iff.mp hD with h | h
    · exact h.1
    · exfalso
      linarith [h.2, hx0]
  have hden : 0 < u * (u * (xi u - 1) + 1) := mul_pos hu0 hB
  have herr : 0 ≤ (u - 1) / (u * (u * (xi u - 1) + 1)) :=
    div_nonneg (by linarith) hden.le
  have heq := xi_deriv_sub_reciprocal_eq hu
  linarith
lemma xi_window_linear_lower {s t : ℝ}
    (hs : Real.exp 2 + 1 ≤ s) (ht : t ∈ Icc (s - 1) s) :
    xi t ≤ xi s - (s - t) / s := by
  let g : ℝ → ℝ := fun u => xi u - u / s
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hcont : ContinuousOn g (Icc (s - 1) s) :=
    (xi_continuous.sub (continuous_id.div_const s)).continuousOn
  have hmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hcont
    · intro u hu
      rw [interior_Icc] at hu
      have huExp : Real.exp 2 ≤ u := by linarith [hu.1]
      have hu1 : 1 < u := by linarith
      exact ((xi_hasDerivAt hu1).sub
        ((hasDerivAt_id u).div_const s)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu1 : 1 < u := by linarith [hu.1]
      have hu0 : 0 < u := by linarith
      have hus : u ≤ s := hu.2.le
      have hrecip : 1 / s ≤ 1 / u := by
        exact one_div_le_one_div_of_le hu0 hus
      have hdx : 1 / u ≤ deriv xi u := one_div_le_xi_deriv hu1
      rw [← xi_deriv hu1]
      exact sub_nonneg.mpr (hrecip.trans hdx)
  have hm := hmono ht (by exact ⟨by linarith, le_rfl⟩) ht.2
  dsimp [g] at hm ⊢
  field_simp [ne_of_gt hs0] at hm ⊢
  linarith
lemma two_div_lt_kappaOneLogSlope {s : ℝ} (hs : 1 ≤ s) :
    2 / s < kappaOneLogSlope s := by
  have hs0 : 0 < s := by linarith
  have hden : 0 < 2 * s ^ 2 - 1 := by nlinarith [sq_nonneg s]
  dsimp [kappaOneLogSlope]
  apply (div_lt_div_iff₀ hs0 hden).2
  nlinarith
lemma psiPlus_secant_upper
    {c s t : ℝ} (hs : Real.exp 2 + 1 ≤ s)
    (ht : t ∈ Icc (s - 1) s) :
    psiPlus explicitKappaOneAdjointPlus xi c t -
        psiPlus explicitKappaOneAdjointPlus xi c (s - 1) ≤
      (xi s + c - 2 / s) * (t - (s - 1)) -
        ((t - (s - 1)) - (t - (s - 1)) ^ 2 / 2) / s := by
  let A : ℝ := xi s + c - 2 / s
  let model : ℝ → ℝ := fun u =>
    A * (u - (s - 1)) -
      ((u - (s - 1)) - (u - (s - 1)) ^ 2 / 2) / s
  let g : ℝ → ℝ := fun u => model u -
    (psiPlus explicitKappaOneAdjointPlus xi c u -
      psiPlus explicitKappaOneAdjointPlus xi c (s - 1))
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hexpTwo : 2 < Real.exp 2 := by
    nlinarith [Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)]
  have hcont : ContinuousOn g (Icc (s - 1) s) := by
    intro u hu
    have hp := (psiPlus_kappaOne_hasDerivAt
      (c := c) (s := u) (by linarith [hu.1])).continuousAt
    exact (by fun_prop : ContinuousAt model u) |>.sub
      (hp.sub continuousAt_const) |>.continuousWithinAt
  have hmono : MonotoneOn g (Icc (s - 1) s) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (s - 1) s) hcont
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc (s - 1) s := ⟨hu.1.le, hu.2.le⟩
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hmodel : HasDerivAt model
          (A - (1 - (u - (s - 1))) / s) u := by
        dsimp [model]
        have hd := (((hasDerivAt_id u).sub_const (s - 1)).const_mul A).sub
          ((((hasDerivAt_id u).sub_const (s - 1)).sub
            (((((hasDerivAt_id u).sub_const (s - 1)).pow 2).div_const 2))).div_const s)
        apply hd.congr_deriv
        simp only [id_eq]
        field_simp [ne_of_gt hs0]
        ring
      exact (hmodel.sub ((psiPlus_kappaOne_hasDerivAt
        (c := c) (s := u) hu1).sub_const _)).hasDerivWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have huI : u ∈ Icc (s - 1) s := ⟨hu.1.le, hu.2.le⟩
      have hu1 : 1 ≤ u := by linarith [hu.1]
      have hxi := xi_window_linear_lower hs huI
      have hk := two_div_lt_kappaOneLogSlope hu1
      have hder := (psiPlus_kappaOne_hasDerivAt (c := c) (s := u) hu1).deriv
      change 0 ≤ (A - (1 - (u - (s - 1))) / s) -
        (xi u + c - kappaOneLogSlope u)
      dsimp [A]
      have htwo : 2 / s ≤ kappaOneLogSlope u := by
        have hks : kappaOneLogSlope s ≤ kappaOneLogSlope u :=
          kappaOneLogSlope_antitoneOn
            (show u ∈ Ici 2 by change 2 ≤ u; linarith [hu.1])
            (show s ∈ Ici 2 by change 2 ≤ s; linarith) hu.2.le
        exact (two_div_lt_kappaOneLogSlope (by linarith)).le.trans hks
      have hid : 1 - (u - (s - 1)) = s - u := by ring
      rw [hid]
      linarith
  have hout := hmono (by exact ⟨le_rfl, by linarith⟩) ht ht.1
  dsimp [g, model, A] at hout ⊢
  norm_num at hout
  linarith
theorem equation1055_internal_strict
    {c s : ℝ} (hc : 64 ≤ c) (hs : Real.exp 2 + 1 ≤ s) :
    1 < plusPairingScalarRatio xi c s := by
  let A : ℝ := xi s + c - 2 / s
  have hs0 : 0 < s := by linarith [Real.exp_pos 2]
  have hexpOne : 1 < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hs1 : 1 < s := by linarith
  have hx2 : 2 < xi s := two_lt_xi (by linarith)
  have htwo : 2 / s ≤ 1 := (div_le_iff₀ hs0).2 (by linarith)
  have htwo0 : 0 ≤ 2 / s := div_nonneg (by norm_num) hs0.le
  have hA64 : 64 ≤ A := by dsimp [A]; linarith
  have hA : 0 < A := by linarith
  have hA0 : A ≠ 0 := ne_of_gt hA
  have hphaseInt : IntervalIntegrable
      (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
      volume (s - 1) s := by
    have hcont : ContinuousOn
        (fun t => Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t))
        (Icc (s - 1) s) := by
      intro t ht
      exact (Real.continuous_exp.continuousAt.comp
        (psiPlus_kappaOne_hasDerivAt (c := c) (s := t)
          (by linarith [ht.1])).continuousAt.neg).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc (by linarith)
  have hnorm :
      (∫ t in s - 1..s,
        Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) /
          Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)) =
      ∫ t in s - 1..s,
        Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
          psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
    rw [div_eq_iff (Real.exp_ne_zero _)]
    rw [← intervalIntegral.integral_mul_const]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hpoint : ∀ t ∈ Icc (s - 1) s,
      Real.exp (-A * (t - (s - 1))) *
          (1 + (t - (s - 1)) / (2 * s)) ≤
        Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
          psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
    intro t ht
    let u := t - (s - 1)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [ht.1]
    have hu1 : u ≤ 1 := by dsimp [u]; linarith [ht.2]
    have hquad : u / 2 ≤ u - u ^ 2 / 2 := by nlinarith
    have hcorr0 : 0 ≤ (u - u ^ 2 / 2) / s :=
      div_nonneg ((div_nonneg hu0 (by norm_num)).trans hquad) hs0.le
    have hsec := psiPlus_secant_upper (c := c) hs ht
    have hexpsec :
        Real.exp (-A * u + (u - u ^ 2 / 2) / s) ≤
          Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
            psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) := by
      apply Real.exp_le_exp.mpr
      dsimp [A, u] at hsec ⊢
      linarith
    have hexpcorr : 1 + u / (2 * s) ≤
        Real.exp ((u - u ^ 2 / 2) / s) := by
      have hlin := Real.add_one_le_exp ((u - u ^ 2 / 2) / s)
      have : u / (2 * s) ≤ (u - u ^ 2 / 2) / s := by
        rw [show u / (2 * s) = (u / 2) / s by ring]
        apply (div_le_div_iff_of_pos_right hs0).2
        exact hquad
      linarith
    calc
      Real.exp (-A * u) * (1 + u / (2 * s)) ≤
          Real.exp (-A * u) * Real.exp ((u - u ^ 2 / 2) / s) :=
        mul_le_mul_of_nonneg_left hexpcorr (Real.exp_pos _).le
      _ = Real.exp (-A * u + (u - u ^ 2 / 2) / s) := by rw [← Real.exp_add]
      _ ≤ _ := hexpsec
  have hleftInt : IntervalIntegrable
      (fun t => Real.exp (-A * (t - (s - 1))) *
        (1 + (t - (s - 1)) / (2 * s))) volume (s - 1) s :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).mul
        (continuous_const.add
          ((continuous_id.sub continuous_const).div_const (2 * s)))).intervalIntegrable _ _
  have hrightInt : IntervalIntegrable
      (fun t => Real.exp (-(psiPlus explicitKappaOneAdjointPlus xi c t -
        psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))) volume (s - 1) s := by
    convert hphaseInt.const_mul
      (Real.exp (psiPlus explicitKappaOneAdjointPlus xi c (s - 1))) using 1
    ext t
    rw [← Real.exp_add]
    ring_nf
  have hint := intervalIntegral.integral_mono_on (by linarith)
    hleftInt hrightInt hpoint
  rw [plus_expansion_integral hA0 (ne_of_gt hs0)] at hint
  have hexpc : 4 * c < Real.exp (c - 1) := by
    have hz : 0 < (c - 1) / 2 := by linarith
    have he := Real.add_one_lt_exp (ne_of_gt hz)
    have hpoly : 4 * c < (1 + (c - 1) / 2) ^ 2 := by nlinarith
    calc
      4 * c < (1 + (c - 1) / 2) ^ 2 := hpoly
      _ < (Real.exp ((c - 1) / 2)) ^ 2 := by nlinarith [Real.exp_pos ((c - 1) / 2)]
      _ = Real.exp (c - 1) := by rw [pow_two, ← Real.exp_add]; congr 1; ring
  have hAupper : A ≤ c * xi s := by
    dsimp [A]
    have hsum : xi s + c ≤ c * xi s := by nlinarith
    linarith
  have hExpA : 2 * s * A + A + 1 < Real.exp A := by
    have hAs : A + 1 ≤ s * A := by nlinarith [hA64]
    have hlhs : 2 * s * A + A + 1 ≤ 3 * s * A := by linarith
    have hmid : 3 * s * A ≤ 3 * s * (c * xi s) :=
      mul_le_mul_of_nonneg_left hAupper (by positivity)
    have heqxi : Real.exp (xi s) = 1 + s * xi s := by
      linarith [xi_equation hs1]
    have hminus : -1 < -2 / s := by
      have : 2 / s < 1 := by
        apply (div_lt_iff₀ hs0).2
        linarith
      rw [show -2 / s = -(2 / s) by ring]
      exact neg_lt_neg this
    have hexpLower : Real.exp (c - 1) * Real.exp (xi s) < Real.exp A := by
      rw [← Real.exp_add]
      apply Real.exp_lt_exp.mpr
      have hminus' : -1 < -(2 / s) := by
        calc
          -1 < -2 / s := hminus
          _ = -(2 / s) := by ring
      dsimp [A]
      linarith
    calc
      2 * s * A + A + 1 ≤ 3 * s * A := hlhs
      _ ≤ 3 * s * (c * xi s) := hmid
      _ < 4 * c * (1 + s * xi s) := by
        have hc0 : 0 < c := by linarith
        have hx0 : 0 < xi s := by linarith
        nlinarith
      _ < Real.exp (c - 1) * Real.exp (xi s) := by
        rw [heqxi]
        exact mul_lt_mul_of_pos_right hexpc (by positivity)
      _ < Real.exp A := hexpLower
  have htail :
      Real.exp (-A) <
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A) := by
    have hden : 0 < 2 * s * A := by positivity
    apply (lt_div_iff₀ hden).2
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    nlinarith
  unfold plusPairingScalarRatio
  change 1 < A * (∫ t in s - 1..s,
    Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) /
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1))
  rw [div_eq_mul_inv]
  rw [show A * (∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) *
      (Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))⁻¹ =
    A * ((∫ t in s - 1..s,
      Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c t)) *
      (Real.exp (-psiPlus explicitKappaOneAdjointPlus xi c (s - 1)))⁻¹) by ring]
  rw [← div_eq_mul_inv, hnorm]
  have hmul := mul_le_mul_of_nonneg_left hint hA.le
  have htail' : Real.exp (-A) * (2 * s * A) <
      1 - (A + 1) * Real.exp (-A) :=
    (lt_div_iff₀ (by positivity : 0 < 2 * s * A)).mp htail
  calc
    1 < A * ((1 - Real.exp (-A)) / A +
        (1 - (A + 1) * Real.exp (-A)) / (2 * s * A ^ 2)) := by
      field_simp [hA0]
      nlinarith [htail']
    _ ≤ _ := hmul
noncomputable def section10_plus_commonMajorant_internal
    {R : ℝ → ℝ} {β S₀ : ℝ}
    (h : FirstCrossingDDEApparatus R β)
    (hadj : h.adjoint = explicitKappaOneAdjointPlus)
    (hβ : β ≤ 3)
    (hS : Real.exp 2 + 1 ≤ S₀)
    (hcompact : ∃ B : ℝ, ∀ u ∈ Icc β S₀,
      -normalizedMinusBase R xi u ≤ B) :
    Section10PlusCommonMajorant R := by
  let B : ℝ := Classical.choose hcompact
  have hB := Classical.choose_spec hcompact
  let c : ℝ := max 64 (max 1 (B + 1))
  have hc64 : 64 ≤ c := le_max_left _ _
  have hc1 : 1 ≤ c := (le_max_left 1 (B + 1)).trans
    (le_max_right 64 (max 1 (B + 1)))
  have hBc : B + 1 ≤ c := (le_max_right 1 (B + 1)).trans
    (le_max_right 64 (max 1 (B + 1)))
  have hexpThree : 3 < Real.exp 2 :=
    by
      have hh := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0)
      norm_num at hh ⊢
      exact hh
  have hβS : β < S₀ := by linarith
  have hβoneS : β + 1 ≤ S₀ := by linarith
  have hinitial : ∀ u ∈ Icc β S₀,
      0 < normalizedMinusBase R xi u + c := by
    intro u hu
    linarith [hB u hu]
  have hproducer : ProducesPlusFirstCrossing R β c S₀ :=
    producesPlusFirstCrossing h hβS hβoneS hinitial
  have hslope : ∀ s, S₀ ≤ s → 0 ≤ normalizedMinusBase R xi s + c := by
    intro v hvS
    by_cases hv : normalizedMinusBase R xi v + c < 0
    · obtain ⟨w, hSw⟩ := hproducer v hvS (le_of_lt hv)
      have hstrict := equation1055_internal_strict hc64 (hS.trans hSw)
      have hupper := plusFirstCrossing_scalarRatio_le_one h hadj w
      exact False.elim ((not_lt_of_ge hupper) hstrict)
    · exact le_of_not_gt hv
  refine ⟨c, S₀, hc1, ?_, ?_⟩
  · linarith
  · intro s hs
    have hs0 : 0 < s := by linarith [hS, Real.exp_pos 2]
    have hRs : 0 < R s := h.positive s (by linarith [hβ, hS, Real.exp_pos 2])
    have hn := hslope s hs
    have heq :
        -(R (s - 1)) + s * (xi s + c - 2 / s) * R s =
          (s * R s) * (normalizedMinusBase R xi s + c) := by
      dsimp [normalizedMinusBase]
      field_simp [ne_of_gt hs0, ne_of_gt hRs]
      ring
    rw [heq]
    exact mul_nonneg (mul_pos hs0 hRs).le hn
end Section10Equation1055SourceExpansion
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly
open Section10CanonicalXi
def Section10Lemma1028ReverseEnvelopeEdge (R : ℝ → ℝ) : Prop :=
  ∃ c S : ℝ, 1 ≤ c ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
    0 ≤ -R (s - 1) + s * (xi s + c - 2 / s) * R s
private lemma xi_sub_two_log_antitone_exp_two :
    AntitoneOn (fun s : ℝ => xi s - 2 * Real.log s) (Ici (Real.exp 2)) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.exp 2))
  · apply xi_continuous.continuousOn.sub
    intro s hs
    exact (Real.continuousAt_log (ne_of_gt ((Real.exp_pos 2).trans_le hs))).const_mul 2
      |>.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hspos : 0 < s := (Real.exp_pos 2).trans hs
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans hs
    exact ((xi_hasDerivAt hs1).differentiableAt.sub
      ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2).differentiableAt).differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs' : Real.exp 2 ≤ s := hs.le
    have hspos : 0 < s := (Real.exp_pos 2).trans_le hs'
    have hs1 : 1 < s :=
      (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hs'
    have hderiv : deriv (fun u : ℝ => xi u - 2 * Real.log u) s =
        deriv xi s - 2 / s := by
      simpa only [Pi.sub_def, xi_deriv hs1, div_eq_mul_inv] using
        ((xi_hasDerivAt hs1).sub
          ((Real.hasDerivAt_log (ne_of_gt hspos)).const_mul 2)).deriv
    rw [hderiv]
    exact sub_nonpos.mpr (xi_deriv_le_two_div hs')
private lemma xi_le_two_log_add_exp_two {s : ℝ} (hs : Real.exp 2 ≤ s) :
    xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
  have h := xi_sub_two_log_antitone_exp_two
    (show Real.exp 2 ∈ Ici (Real.exp 2) by simp)
    (show s ∈ Ici (Real.exp 2) from hs) hs
  dsimp at h
  rw [Real.log_exp] at h
  linarith
lemma canonicalXi_add_const_le_log_e_mul (c : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, Real.exp 2 ≤ s →
      xi s + c - 2 / s ≤ A * Real.log (Real.exp 1 * s) := by
  let A : ℝ := 2 + |xi (Real.exp 2) + c|
  have hA : 1 ≤ A := by dsimp [A]; linarith [abs_nonneg (xi (Real.exp 2) + c)]
  refine ⟨A, hA, ?_⟩
  intro s hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hs
  have hs1 : 1 ≤ s := by
    exact (Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).le.trans hs
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hxi : xi s ≤ xi (Real.exp 2) + 2 * Real.log s := by
    exact xi_le_two_log_add_exp_two hs
  have habs : xi (Real.exp 2) + c ≤ |xi (Real.exp 2) + c| := le_abs_self _
  have hlogeq : Real.log (Real.exp 1 * s) = 1 + Real.log s := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
  rw [hlogeq]
  dsimp [A]
  have hdiv : 0 ≤ 2 / s := div_nonneg (by norm_num) hspos.le
  nlinarith [abs_nonneg (xi (Real.exp 2) + c)]
theorem section10_reverse_unitShift_after_cutoff
    {R : ℝ → ℝ} (hpos : ∀ s, 0 < s → 0 < R s)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge R) :
    ∃ A S : ℝ, 1 ≤ A ∧ Real.exp 2 ≤ S ∧ 4 ≤ S ∧ ∀ s : ℝ, S ≤ s →
      R (s - 1) ≤ A * (s * Real.log (Real.exp 1 * s)) * R s := by
  rcases hedge with ⟨c, S, hc, hS, hS4, hedge⟩
  obtain ⟨A, hA, hxi⟩ := canonicalXi_add_const_le_log_e_mul c
  refine ⟨A, S, hA, hS, hS4, ?_⟩
  intro s hs
  have hsphase := hS.trans hs
  have hspos : 0 < s := (Real.exp_pos 2).trans_le hsphase
  have hRs : 0 ≤ R s := (hpos s hspos).le
  have hcoeff := hxi s hsphase
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoeff hspos.le) hRs
  have henv := hedge s hs
  nlinarith
noncomputable def proposition131iiiReverseRatio
    (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
  H.T sign.opposite (s - 1) / H.T sign s
private lemma reverseRatio_continuousOn
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ContinuousOn (proposition131iiiReverseRatio H sign) (Icc 2 S) := by
  intro s hs
  have hspos : 0 < s := by linarith [hs.1]
  have hsmpos : 0 < s - 1 := by linarith [hs.1]
  have hnumAt : ContinuousAt (H.T sign.opposite) (s - 1) :=
    (hH.continuous sign.opposite).continuousAt (Ioi_mem_nhds hsmpos)
  have hnum : ContinuousAt (fun t : ℝ => H.T sign.opposite (t - 1)) s :=
    hnumAt.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl
  have hden : ContinuousAt (H.T sign) s :=
    (hH.continuous sign).continuousAt (Ioi_mem_nhds hspos)
  exact (hnum.div hden (ne_of_gt (hH.positive sign s hspos))).continuousWithinAt
private theorem reverseRatio_compact_bound
    {H : Section13HatLayers} (hH : Section13HatContract H 2)
    (sign : ErrorSign) (S : ℝ) :
    ∃ B : ℝ, ∀ s, s ∈ Icc (2 : ℝ) S →
      proposition131iiiReverseRatio H sign s ≤ B := by
  have hb := isCompact_Icc.bddAbove_image (reverseRatio_continuousOn hH sign S)
  rw [bddAbove_def] at hb
  obtain ⟨B, hB⟩ := hb
  exact ⟨B, fun s hs => hB _ ⟨s, hs, rfl⟩⟩
theorem proposition131iii_uniform_reverse_adjacent_ratio
    {H : Section13HatLayers} (hH : Section13HatSourceContract H)
    (hedge : Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  obtain ⟨A, S, hA, hS, hS4, hshift⟩ :=
    section10_reverse_unitShift_after_cutoff
      (fun s hs => section13Qhat_pos hH.toSection13HatContract hs) hedge
  obtain ⟨Bp, hBp⟩ := reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.plus S
  obtain ⟨Bm, hBm⟩ := reverseRatio_compact_bound hH.toSection13HatContract ErrorSign.minus S
  let K : ℝ := (section13_bridgeAtThree hH ErrorSign.plus).K
  let Ctail : ℝ := K ^ 2 * A
  let Ccompact : ℝ := max 1 (max Bp Bm)
  let C : ℝ := max Ctail Ccompact
  have hK1 : 1 ≤ K := (section13_bridgeAtThree hH ErrorSign.plus).one_le_K
  have hCtail1 : 1 ≤ Ctail := by
    dsimp [Ctail]
    nlinarith [sq_nonneg K]
  have hC1 : 1 ≤ C := hCtail1.trans (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  intro sign s σ hs hsσ
  have hspos : 0 < s := by linarith
  have hσpos : 0 < σ := hspos.trans_le hsσ
  have hlogs : 0 < Real.log (Real.exp 1 * s) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hspos), Real.log_exp]
    have : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
    linarith
  have hlogσ : 0 < Real.log (Real.exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
    have : 0 ≤ Real.log σ := Real.log_nonneg (by linarith)
    linarith
  have hlogmono : Real.log (Real.exp 1 * s) ≤ Real.log (Real.exp 1 * σ) :=
    Real.log_le_log (mul_pos (Real.exp_pos 1) hspos)
      (mul_le_mul_of_nonneg_left hsσ (Real.exp_pos 1).le)
  have hprodmono : s * Real.log (Real.exp 1 * s) ≤
      σ * Real.log (Real.exp 1 * σ) :=
    mul_le_mul hsσ hlogmono hlogs.le hσpos.le
  by_cases htail : S ≤ s
  · let B := section13_bridgeAtThree hH sign
    let Bopp := section13_bridgeAtThree hH sign.opposite
    have hs4 : 4 ≤ s := hS4.trans htail
    have hs3 : 3 ≤ s := by linarith
    have hsm3 : 3 ≤ s - 1 := by linarith
    have hQshift := hshift s htail
    have hK0 : 0 ≤ K := zero_le_one.trans hK1
    have hA0 : 0 ≤ A := zero_le_one.trans hA
    have hfactor0 : 0 ≤ A * (s * Real.log (Real.exp 1 * s)) :=
      mul_nonneg hA0 (mul_nonneg hspos.le hlogs.le)
    have hraw : H.T sign.opposite (s - 1) ≤
        Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
      calc
        H.T sign.opposite (s - 1) ≤ Bopp.K * Bopp.Qhat (s - 1) := Bopp.hat_le (s - 1) hsm3
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) * B.Qhat s) := by
          apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans Bopp.one_le_K)
          change section13Qhat H (s - 1) ≤
            A * (s * Real.log (Real.exp 1 * s)) * section13Qhat H s
          exact hQshift
        _ ≤ Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left (B.Q_le s hs3) hfactor0
          · exact zero_le_one.trans Bopp.one_le_K
        _ = Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := by
          change Bopp.K * (A * (s * Real.log (Real.exp 1 * s)) *
            (B.K * H.T sign s)) = K ^ 2 * A *
              (s * Real.log (Real.exp 1 * s)) * H.T sign s
          have hKB : B.K = K := by cases sign <;> rfl
          have hKBopp : Bopp.K = K := by cases sign <;> rfl
          rw [hKB, hKBopp]
          ring
    have hTpos : 0 < H.T sign s := hH.positive sign s hspos
    apply (div_le_iff₀ hTpos).2
    calc
      H.T sign.opposite (s - 1) ≤
          Ctail * (s * Real.log (Real.exp 1 * s)) * H.T sign s := hraw
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) * H.T sign s := by
        apply mul_le_mul_of_nonneg_right _ hTpos.le
        exact mul_le_mul (le_max_left _ _) hprodmono
          (mul_nonneg hspos.le hlogs.le) (by positivity)
  · have hsS : s ≤ S := (lt_of_not_ge htail).le
    have hlocal : proposition131iiiReverseRatio H sign s ≤ Ccompact := by
      cases sign with
      | plus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.plus s ≤ Bp := hBp s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_left _ _
            _ ≤ Ccompact := le_max_right _ _
      | minus =>
          calc
            proposition131iiiReverseRatio H ErrorSign.minus s ≤ Bm := hBm s ⟨hs, hsS⟩
            _ ≤ max Bp Bm := le_max_right _ _
            _ ≤ Ccompact := le_max_right _ _
    have hσfactor : 1 ≤ σ * Real.log (Real.exp 1 * σ) := by
      have hlogge : 1 ≤ Real.log (Real.exp 1 * σ) := by
        rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσpos), Real.log_exp]
        exact le_add_of_nonneg_right (Real.log_nonneg (by linarith))
      nlinarith
    calc
      proposition131iiiReverseRatio H sign s ≤ Ccompact := hlocal
      _ ≤ Ccompact * (σ * Real.log (Real.exp 1 * σ)) := by
        exact le_mul_of_one_le_right (by dsimp [Ccompact]; positivity) hσfactor
      _ ≤ C * (σ * Real.log (Real.exp 1 * σ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly
open Section10Lemma1028
open Section10Lemma1028FirstCrossing
open Section10CanonicalXi
open Section10Lemma1028PlusAssembly
open Section10Equation1053NonCircular
open Section10Equation1055SourceExpansion
lemma section13Qhat_normalizedPlusSlope_bddBelow
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ B : ℝ, ∀ u ∈ Icc (3 : ℝ) (Real.exp 2 + 1),
      -normalizedMinusBase (section13Qhat H) xi u ≤ B := by
  let f : ℝ → ℝ := fun u => -normalizedMinusBase (section13Qhat H) xi u
  have hf : ContinuousOn f (Icc (3 : ℝ) (Real.exp 2 + 1)) := by
    intro u hu
    have hu0 : 0 < u := by linarith [hu.1]
    have hum0 : 0 < u - 1 := by linarith [hu.1]
    have hQu : 0 < section13Qhat H u :=
      section13Qhat_pos hH.toSection13HatContract hu0
    have hQc : ContinuousAt (section13Qhat H) u :=
      (section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hu0)
    have hQmc : ContinuousAt (fun v : ℝ => section13Qhat H (v - 1)) u :=
      ((section13Qhat_continuousOn hH.toSection13HatContract).continuousAt
        (Ioi_mem_nhds hum0)).comp_of_eq
          (continuousAt_id.sub continuousAt_const) (by simp)
    have hbase : ContinuousAt (normalizedMinusBase (section13Qhat H) xi) u := by
      exact (((hQmc.neg.div (continuousAt_id.mul hQc)
        (mul_ne_zero (ne_of_gt hu0) (ne_of_gt hQu))).add
          xi_continuous.continuousAt).sub
            (continuousAt_const.div continuousAt_id (ne_of_gt hu0)))
    exact hbase.neg.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hf
  refine ⟨B, ?_⟩
  intro u hu
  exact hB ⟨u, hu, rfl⟩
theorem section13Qhat_reverseEnvelopeEdge
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    Section10Lemma1028ReverseEnvelopeEdge (section13Qhat H) := by
  let h : FirstCrossingDDEApparatus (section13Qhat H) 3 :=
    { adjoint := section13AdjointPlus
      beta_ge_one := by norm_num
      continuous := (section13Qhat_continuousOn hH.toSection13HatContract).mono (by
        intro s hs
        norm_num at hs ⊢
        linarith)
      positive := by
        intro s hs
        exact section13Qhat_pos hH.toSection13HatContract (by linarith)
      original_dde := by
        intro s hs
        exact section13Qhat_dde hH.toSection13HatContract hs
      adjoint_positive := by
        intro s hs
        dsimp [section13AdjointPlus]
        nlinarith [sq_nonneg (s - 1)]
      adjoint_dde := by
        intro s _hs
        exact section13AdjointPlus_dde s
      pairing_zero := by
        intro s hs
        have hz := section13Qhat_pairing_zero hH hs
        have heq := sub_eq_zero.mp hz
        simpa [section10SignedPairing, section13AdjointPlus] using heq }
  have hadj : h.adjoint = explicitKappaOneAdjointPlus := by
    funext s
    rfl
  let M := section10_plus_commonMajorant_internal h hadj (by norm_num)
    (le_rfl : Real.exp 2 + 1 ≤ Real.exp 2 + 1)
    (section13Qhat_normalizedPlusSlope_bddBelow hH)
  refine ⟨M.cPlus, M.cutoff, M.one_le_cPlus, ?_, M.four_le_cutoff, M.envelope_slope_nonneg⟩
  have : Real.exp 2 + 1 ≤ M.cutoff := by
    dsimp [M]
    exact le_rfl
  linarith
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Set Filter Topology MeasureTheory intervalIntegral
namespace MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
theorem proposition131iii_uniform_reverse_adjacent_ratio_of_source
    {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
      2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        C * (σ * Real.log (Real.exp 1 * σ)) := by
  exact proposition131iii_uniform_reverse_adjacent_ratio hH
    (section13Qhat_reverseEnvelopeEdge hH)
end MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical BigOperators Interval
open Finset MeasureTheory Set
namespace MathlibNt.SieveTheory
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim145_odd_lowStrip_smallLog_actual_uniform_in_S
    (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
    (hH : Section13HatSourceContract H)
    (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
    (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) :
    ∃ C145 : ℝ, 0 ≤ C145 ∧
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → Odd N → HasDimensionOneLocalProductBound S K →
        2 ≤ D → 1 < s → s ≤ 2 →
        Real.log (D : ℝ) ≤ C1 * K ^ Θ →
        ActualClaim145BoundAt S H N D d Δ K s C145 := by
  rcases claim145_odd_lowStrip_smallLog_scalarUniform
      hC1 hΘ hd hsource hΔ0 hΔ1 with ⟨A, hA, hscalar⟩
  refine ⟨A, hA, ?_⟩
  intro S K N D s hK hN hlocal hD hs1 hs2 hsmall
  exact claim145_odd_lowStrip_pointwise_of_scalar S H
    hH.toSection13HatContract hN hlocal (by linarith) hA hD hs1 hs2
      (hscalar K D hK hD hsmall)
end MathlibNt.SieveTheory
end

open Filter Finset Real Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped BigOperators Classical Interval Topology

namespace H2SieveDepth

noncomputable def e (b: Bool) : ℝ:=if b then 1 else 0
noncomputable def W (F: Bool→ℝ→ℝ) b s:=s^2*F b s
noncomputable def R (F : Bool→ℝ→ℝ):=∀ b, ContinuousOn (F b) (Ioi 0) ∧ (∀ s>0,0<F b s) ∧
  (∀ s∈Ioc 0 (2+e b),W F b s=2-e b) ∧
  (∀ s>2+e b,HasDerivAt (W F b) (-s*F (!b) (s-1)) s) ∧
  Tendsto (W F b) atTop (𝓝 0) ∧ ∃ C≥0,∀ᶠ s in atTop,|F b s|≤C*exp (-s)
noncomputable def P (S: BoundingSieve):=S.prodPrimes.primeFactors
noncomputable def V (S : BoundingSieve) (z: ℝ):=∏ p ∈ (P S).filter (fun p: ℕ => (p:ℝ)<z), (1-S.nu p)
noncomputable def levels (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ := Nat.rec (fun _ _=>0) (fun m f D z=>∑ p∈P S with p<z ∧ D≤p^(m+3) ∧ (0 < m→Odd (m+1)→p^3<D),
    S.nu p*(if m=0 then V S p else f (D ⌈/⌉ p) p))
noncomputable def T (S : BoundingSieve) (n D z : ℕ) := ∑ i∈Icc 1 n with i%2=n%2, levels S i D z
noncomputable def dim (S : BoundingSieve) (K : ℝ):=∀ x y: ℝ,2≤x→x≤y→V S x/V S y≤log y/log x*(1+K/log x)
noncomputable def σ (D d: ℝ):=(log D)^(1/d)*log (log (27*D))
noncomputable def U (D d s: ℝ):=1+s^d/log D
noncomputable def q (F: Bool→ℝ→ℝ) b (D d Δ s: ℝ):=(U D d s)^(s-1)*(s-1)*F (!b) (s-1)*(s/(s-1))^Δ
noncomputable def L (F : Bool→ℝ→ℝ) (b : Bool) (D d a s: ℝ):=(U D d (s+a))^s*W F b s
noncomputable def z (D: ℕ) (s: ℝ):=⌈(D:ℝ)^(1/s)⌉₊
noncomputable def G (F : Bool→ℝ→ℝ):=∀ d Δ: ℝ,1<d→0<Δ→Δ<1→∃ A>1,∀ D≥A,∀ b,
  (∀ a,a=0∨a=1→AntitoneOn (L F b D d a) (Set.Icc (2+e b) (σ D d))) ∧
  AntitoneOn (fun s=>q F b D d Δ s*s) (Ioc (2+e b) (σ D d)) ∧
  ∀ s∈Set.Icc (2+e b) (σ D d), (∫ x in s..σ D d,q F b D d Δ x)<(1-1/σ D d)^(1-Δ)*L F b D d 0 s
noncomputable def B (F : Bool→ℝ→ℝ):=∀ d Δ θ: ℝ,0<Δ→Δ<1→7/(1-Δ)<d→0<θ→2/d<1/θ→2/θ+3/d<1-Δ→
  ∃ a>0,∀ A≥a,∃ C>0,∀ S K,2≤K→dim S K→∀ (N D: ℕ) s,2≤D→1<s→(2≤ s∨Odd N)→
  (log D≤A*K^θ∨2≤ s∧σ D d≤ s)→T S N D (z D s)≤C*V S D*
    (exp (sqrt K)/(log D*σ D d))*(U D d s)^s*s*F (decide (Odd N)) s*(log D)^(-Δ)
noncomputable def A (F : Bool→ℝ→ℝ):=∃ C≥1,∀ b s t,2≤ s→s≤t→F (!b) (s-1)/F b s≤C*(t*log (exp 1*t))


private theorem volume_pos (S : BoundingSieve) (x : ℝ) : 0 < V S x := by
  apply Finset.prod_pos
  intro p hp
  have hpS := (Finset.mem_filter.mp hp).1
  exact sub_pos.mpr (S.nu_lt_one_of_prime _ (Nat.prime_of_mem_primeFactors hpS) (Nat.mem_primeFactors.mp hpS).2.1)

theorem volume_eq (S : BoundingSieve) (x : ℝ) : V S x = suzukiVProduct S x := by
  unfold V P suzukiVProduct
  congr 1 <;> ext p <;> simp

private theorem divide_volume (S : BoundingSieve) {x y : ℝ} (h : x≤y) :
    V S x/V S y = ∏ p ∈ (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y), (1-S.nu p)⁻¹ := by
  let Q := ((P S).filter (fun p : ℕ => (p:ℝ)<y))
  have hAtLeft : Q.filter (fun p : ℕ => (p:ℝ)<x) = (P S).filter (fun p : ℕ => (p:ℝ)<x) := by
    ext p
    simp only [Q, Finset.mem_filter]
    exact ⟨fun hp => ⟨hp.1.1,hp.2⟩, fun hp => ⟨⟨hp.1,hp.2.trans_le h⟩,hp.2⟩⟩
  have hAtRight : Q.filter (fun p : ℕ => ¬(p:ℝ)<x) = (P S).filter (fun p : ℕ => x≤(p:ℝ) ∧ (p:ℝ)<y) := by
    ext p
    simp only [Q, Finset.mem_filter, not_lt]
    exact ⟨fun hp => ⟨hp.1.1,hp.2,hp.1.2⟩,fun hp => ⟨⟨hp.1,hp.2.2⟩,hp.2.1⟩⟩
  have hPart := Finset.prod_filter_mul_prod_filter_not Q (fun p : ℕ => (p:ℝ)<x) (fun p => 1-S.nu p)
  rw [hAtLeft,hAtRight] at hPart
  change V S x * _ = V S y at hPart
  rw [←hPart,div_mul_eq_div_div,div_self (volume_pos S x).ne',one_div,←Finset.prod_inv_distrib]

theorem dim_iff (S : BoundingSieve) (K : ℝ) : dim S K ↔ HasDimensionOneLocalProductBound S K := by
  constructor <;> intro h x y hx hxy
  · simpa only [divide_volume S hxy,P] using h x y hx hxy
  · rw [divide_volume S hxy]
    exact h x y hx hxy

private theorem level_eq (S : BoundingSieve) (n : ℕ) : ∀ D z, levels S n D z = suzukiSourceV S n D z := by
  induction n with
  | zero => intro D z; rfl
  | succ m ih =>
    intro D z
    cases m with
    | zero =>
      rw [suzukiSourceV_one]
      simp only [levels, Nat.zero_add, Nat.lt_irrefl, false_implies, and_true, if_pos rfl, if_true,
        P, suzukiSupportedBelow]
      rw [←Finset.filter_filter]
      apply Finset.sum_congr rfl
      intro p hp
      congr 1
      simp only [V,P,sourceDiscreteEuler,suzukiSupportedBelow,Nat.cast_lt]
    | succ m =>
      simp only [levels, Nat.succ_ne_zero, if_false, Nat.zero_lt_succ, true_implies,
        suzukiSourceV, suzukiSourceOuterCarrier, P]
      rw [←Finset.filter_filter]
      apply Finset.sum_congr rfl
      intro p hp
      exact congrArg (S.nu p*·) (ih (D ⌈/⌉ p) p)

theorem actual_eq (S : BoundingSieve) (N D z : ℕ) : T S N D z = suzukiActualT S N D z := by
  rw [suzukiActualT_eq_parity_sum]
  simp only [T,suzukiActualParityCarrier]
  have hs : (Finset.Icc 1 N).filter (fun n => n%2=N%2) =
      (Finset.range (N+1)).filter (fun n => 1≤n ∧ n%2=N%2) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
    omega
  rw [hs]
  exact Finset.sum_congr rfl (fun n _ => level_eq S n D z)

theorem from_contract (H : Section13HatLayers) (hH : Section13HatSourceContract H) :
    R (fun b => H.T (if b then .plus else .minus)) := by
  intro b
  cases b
  · refine ⟨hH.continuous .minus,hH.positive .minus,?_,hH.dde .minus,
      hH.weighted_tendsto_zero .minus,hH.t5 .minus⟩
    intro s hs
    simpa [W,e,weightedHat] using hH.initial_minus s hs.1 (by simpa [e] using hs.2)
  · refine ⟨hH.continuous .plus,hH.positive .plus,?_,hH.dde .plus,
      hH.weighted_tendsto_zero .plus,hH.t5 .plus⟩
    intro s hs
    have hh : s≤(2:ℝ)+1 := hs.2
    exact hH.initial_plus s hs.1 hh

theorem to_contract (F : Bool→ℝ→ℝ) (hF : R F) : Section13HatSourceContract ⟨2,F true,F false⟩ := by
  refine ⟨⟨rfl,by norm_num,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro b
    cases b
    · exact (hF true).1
    · exact (hF false).1
  · intro b t ht
    cases b
    · exact (hF true).2.1 t ht
    · exact (hF false).2.1 t ht
  · intro t ht hUpper
    exact (hF true).2.2.1 t ⟨ht,hUpper⟩
  · intro t ht hUpper
    have hu : t≤(2:ℝ)+0 := by simpa using hUpper
    simpa [W,e,weightedHat,Section13HatLayers.T] using (hF false).2.2.1 t ⟨ht,hu⟩
  · intro b t ht
    cases b
    · exact (hF true).2.2.2.1 t ht
    · exact (hF false).2.2.2.1 t ht
  · intro b
    cases b
    · exact (hF true).2.2.2.2.1
    · exact (hF false).2.2.2.2.1
  · intro b
    cases b
    · exact (hF true).2.2.2.2.2
    · exact (hF false).2.2.2.2.2

def sign (b : Bool) : ErrorSign := if b then .plus else .minus

def signField (H : Section13HatLayers) (b : Bool) : ℝ → ℝ := H.T (sign b)

theorem rebuild_field (F : Bool → ℝ → ℝ) : signField ⟨2,F true,F false⟩ = F := by
  funext b x
  cases b <;> rfl

private theorem lambda_eq (H : Section13HatLayers) (b : Bool) (D d a : ℝ) :
    lambda H (sign b) D d a = L (signField H) b D d a := by
  funext s
  simp [lambda,L,U,W,signField,Section13HatLayers.kappaHat,one_add_one_eq_two,Real.rpow_two,mul_assoc,add_comm]

private theorem q_eq (H : Section13HatLayers) (b : Bool) (D d Δ : ℝ) :
    qD H (sign b).opposite D d Δ = q (signField H) b D d Δ := by
  funext s
  cases b <;> simp [qD,q,U,signField,sign,ErrorSign.opposite,Section13HatLayers.kappaHat]

private theorem left_eq (H : Section13HatLayers) (hH : Section13HatSourceContract H) (b : Bool) :
    H.betaHat+(sign b).epsilon = 2+e b := by
  rw [hH.betaHat_eq]
  cases b <;> rfl

theorem sigma_eq (D d : ℝ) : σ D d = sourceSigma D d := rfl

private theorem left_num_eq (b : Bool) : 2+(sign b).epsilon = 2+e b := by cases b <;> rfl

theorem geometry_iff (H : Section13HatLayers) (hH : Section13HatSourceContract H) :
    (∀ d Δ : ℝ, 1<d → 0<Δ → Δ<1 → ∃ a>1, ∀ D≥a,
      Claim14_6_MonotoneLambdaPremise H D d (sourceSigma D d) ∧
      Claim14_6_MonotoneQPremise H D d Δ (sourceSigma D d) ∧
      ∀ (p : ErrorSign) s, 2 + p.epsilon ≤ s → s ≤ sourceSigma D d →
        (∫ t in s..sourceSigma D d,qD H p.opposite D d Δ t)<
          (1-1/sourceSigma D d)^(1-Δ)*lambda H p D d 0 s) ↔ G (signField H) := by
  constructor
  · intro h d Δ hd hΔ hΔ1
    obtain ⟨a,ha,g⟩ := h d Δ hd hΔ hΔ1
    refine ⟨a,ha,?_⟩
    intro D hD b
    obtain ⟨hL,hQ,hI⟩ := g D hD
    refine ⟨?_,?_,?_⟩
    · intro u hu
      simpa only [←lambda_eq,←left_eq H hH,sigma_eq] using hL (sign b) u hu
    · simpa only [←q_eq,←left_eq H hH,sigma_eq] using hQ (sign b)
    · intro s hs
      have hsL : 2 + (sign b).epsilon ≤ s := by rw [left_num_eq]; exact hs.1
      simpa only [←q_eq,←lambda_eq,sigma_eq] using hI (sign b) s hsL hs.2
  · intro h d Δ hd hΔ hΔ1
    obtain ⟨a,ha,g⟩ := h d Δ hd hΔ hΔ1
    refine ⟨a,ha,?_⟩
    intro D hD
    let b (p : ErrorSign) : Bool := match p with | .plus => true | .minus => false
    have hb (p : ErrorSign) : sign (b p)=p := by cases p <;> rfl
    have hL (p : ErrorSign) (u : ℝ) (hu : u=0∨u=1) := (g D hD (b p)).1 u hu
    have hQ (p : ErrorSign) := (g D hD (b p)).2.1
    have hI (p : ErrorSign) (s : ℝ) (h1 : 2 + p.epsilon ≤ s) (h2 : s ≤ sourceSigma D d) :=
      (g D hD (b p)).2.2 s ⟨by simpa only [←left_eq H hH,hH.betaHat_eq,hb] using h1,h2⟩
    refine ⟨?_,?_,?_⟩
    · intro p u hu
      simpa only [←lambda_eq,←left_eq H hH,hb,sigma_eq] using hL p u hu
    · intro p
      simpa only [←q_eq,←left_eq H hH,hb,sigma_eq] using hQ p
    · intro p s h1 h2
      simpa only [←q_eq,←lambda_eq,hb,sigma_eq] using hI p s h1 h2

theorem ratio_iff (H : Section13HatLayers) :
    (∃ C ≥ (1 : ℝ), ∀ (p : ErrorSign) s t, 2 ≤ s → s ≤ t →
      proposition131iiiReverseRatio H p s≤C*(t*log (exp 1*t))) ↔ A (signField H) := by
  constructor
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro b s t hs ht
    cases b <;> first | exact h .minus s t hs ht | exact h .plus s t hs ht
  · rintro ⟨C,hC,h⟩
    refine ⟨C,hC,?_⟩
    intro p s t hs ht
    cases p <;> first | exact h false s t hs ht | exact h true s t hs ht

theorem envelope_eq (H : Section13HatLayers) (N D : ℕ) (d s : ℝ) :
    errorEnvelope H N D d s = (U D d s)^s*s*signField H (decide (Odd N)) s := by
  rcases Nat.even_or_odd N with hEven | hOdd
  · have hNot : ¬Odd N := by rw [Nat.odd_iff,Nat.even_iff.mp hEven]; decide
    simp [errorEnvelope,Section13HatLayers.kappaHat,ErrorSign.ofDepth_of_even hEven,decide_eq_false hNot,
      U,signField,sign]
  · rw [errorEnvelope_odd hOdd, decide_eq_true hOdd]
    rfl

theorem endpoint_iff (S : BoundingSieve) (H : Section13HatLayers) (N D : ℕ) (d Δ K s C : ℝ) :
    ActualClaim145BoundAt S H N D d Δ K s C ↔
      T S N D (z D s)≤C*V S D*(exp (sqrt K)/(log D*σ D d))*(U D d s)^s*s*
        signField H (decide (Odd N)) s*(log D)^(-Δ) := by
  rw [actual_eq]
  unfold ActualClaim145BoundAt claim14_5Scale
  rw [envelope_eq]
  change _ ≤ C*(V S D*(exp (sqrt K)/(log D*σ D d))*((U D d s)^s*s*signField H (decide (Odd N)) s)*
    (log D)^(-Δ)) ↔ _
  rw [mul_assoc C (V S D)]
  simp only [mul_assoc,z]

theorem endpoint_scale_nonneg (S : BoundingSieve) (H : Section13HatLayers)
    (hH : Section13HatSourceContract H) (N D : ℕ) (d Δ K s : ℝ) (hD : 2≤D) (hs : 1<s) :
    0≤claim14_5Scale S H N (D:ℝ) d Δ (sourceSigma D d) K s := by
  have hlog : 0<log (D:ℝ) := log_pos (by exact_mod_cast (show 1<D by omega))
  have hσ : 0<sourceSigma (D:ℝ) d := sourceSigma_pos_of_nat_two_le hD
  have hHpos : 0<signField H (decide (Odd N)) s := hH.positive _ _ (zero_lt_one.trans hs)
  unfold claim14_5Scale
  rw [envelope_eq]
  change 0≤V S D*(exp (sqrt K)/(log D*sourceSigma D d))*((1+s^d/log D)^s*s*signField H (decide (Odd N)) s)*
    (log D)^(-Δ)
  exact mul_nonneg (mul_nonneg (mul_nonneg (volume_pos S D).le (by positivity)) (by positivity)) (by positivity)

end H2SieveDepth

open H2SieveDepth
open Filter Finset Real Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped BigOperators Classical Interval Topology

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1.H2 := by
  change ∀ F, R F → G F ∧ B F ∧ A F
  intro F hF
  let H : Section13HatLayers := ⟨2,F true,F false⟩
  have hH : Section13HatSourceContract H := to_contract F hF
  refine ⟨?_,?_,?_⟩
  · have h := (geometry_iff H hH).mp (fun _ _ hd hΔ hΔ1 => MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.eventually_claim14_6_full_internal_at_sourceSigma hH hd hΔ hΔ1)
    simpa only [H,rebuild_field] using h
  · intro d Δ θ hΔ hΔ1 hd hθ hA hB
    have hd0 : 0<d := (div_pos (by norm_num) (by linarith : 0<1-Δ)).trans hd
    have hParam : Claim145SourceParameterPacket 1 Δ d θ := ⟨le_rfl,hΔ.le,hd0,hθ,hA,hB⟩
    obtain ⟨a,_,ha,_,hRange⟩ := MathlibNt.SieveTheory.exists_claim145_source_complete_uniform_in_S H hParam hΔ hΔ1 hd hH
    refine ⟨a,ha,?_⟩
    intro A hAa
    obtain ⟨C,hC,hRange⟩ := hRange A hAa
    obtain ⟨B,hB,hStrip⟩ := MathlibNt.SieveTheory.claim145_odd_lowStrip_smallLog_actual_uniform_in_S H hH (ha.le.trans hAa) hθ hd0 hA hΔ.le hΔ1.le
    refine ⟨max C B,hC.trans_le (le_max_left _ _),?_⟩
    intro S K hK hdim N D s hD hs hpar hDomain
    have hdim := (dim_iff S K).mp hdim
    have hScale := endpoint_scale_nonneg S H hH N D d Δ K s hD hs
    have ht : ActualClaim145BoundAt S H N D d Δ K s (max C B) := by
      unfold ActualClaim145BoundAt
      by_cases hs2 : 2 ≤ s
      · exact (hRange S K N D s hK hdim hD hs2 (hDomain.elim .inl (fun hp => .inr hp.2))).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hScale)
      · exact (hStrip S K N D s hK (hpar.resolve_left hs2) hdim hD hs (le_of_not_ge hs2)
          (hDomain.resolve_right (fun hp => hs2 hp.1))).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hScale)
    simpa only [H,rebuild_field] using (endpoint_iff S H N D d Δ K s (max C B)).mp ht
  · have h := (ratio_iff H).mp (MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne.proposition131iii_uniform_reverse_adjacent_ratio_of_source hH)
    simpa only [H,rebuild_field] using h
