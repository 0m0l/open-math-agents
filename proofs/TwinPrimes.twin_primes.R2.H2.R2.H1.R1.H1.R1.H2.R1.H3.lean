import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

open scoped BigOperators Interval

open _root_.Real (log exp sqrt)

/-! Ingredients of the dimension-one moving-cutoff estimate. -/
-- Credit: @ZJU-LAPUTA
-- Adapted from subfish-zhou/goldbach-lean (revision 9d4c3a4) by selecting declarations,
-- threading explicit hypotheses and proving interfaces for this reduction.
-- Apache-2.0 license text is included in the parent reduction.

namespace MathlibNt.SieveTheory
namespace LinearSieve
end LinearSieve
namespace SwitchingPrinciple.SuzukiLemma144Equation1410
end SwitchingPrinciple.SuzukiLemma144Equation1410
section
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta
namespace SwitchingPrinciple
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
   log z₂ / log z₁ * (1 + K / log z₁)
noncomputable def suzukiLocalRatio
  (S : BoundingSieve) (w z : ℝ) : ℝ :=
 ∏ p ∈ S.prodPrimes.primeFactors.filter
   (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
  (1 - S.nu p)⁻¹
noncomputable def suzukiLemmaEightSixPrimeSum
  (S : BoundingSieve) (D w z : ℝ) (H : ℝ → ℝ) : ℝ :=
 ∑ p ∈ S.prodPrimes.primeFactors.filter
   (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z),
  S.nu p *
   (∏ q ∈ S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
   H (log D / log p)
noncomputable def suzukiSupportedBelow (S : BoundingSieve) (z : ℕ) : Finset ℕ :=
 S.prodPrimes.primeFactors.filter (fun q => q < z)
end SwitchingPrinciple
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
noncomputable def sourceDiscreteEuler (S : BoundingSieve) (z : ℕ) : ℝ :=
 ∏ p ∈ suzukiSupportedBelow S z, (1 - S.nu p)
def sourceParityIndices (N : ℕ) : Finset ℕ :=
 (Icc 1 N).filter (fun n => n % 2 = N % 2)
end
end
section
open scoped Classical
open Finset
section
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
end
end
section
open scoped Classical
open Finset
section
open SwitchingPrinciple
noncomputable def suzukiActualT (S : BoundingSieve) : ℕ → ℕ → ℕ → ℝ
 | 0, _, _ => 0
 | 1, D, z => suzukiSourceV S 1 D z
 | n + 2, D, z => suzukiSourceV S (n + 2) D z + suzukiActualT S n D z
@[simp]
theorem suzukiActualT_one (S : BoundingSieve) (D z : ℕ) :
  suzukiActualT S 1 D z = suzukiSourceV S 1 D z := rfl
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
   rw [hc]
   simp [suzukiActualT_one]
 | more n ih ih1 =>
   rw [suzukiActualT_add_two, ih]
   simp only [suzukiActualParityCarrier, Finset.sum_filter,
    Finset.sum_range_succ]
   have hsame : (n + 2) % 2 = n % 2 := by omega
   have hflip : (n + 1) % 2 ≠ n % 2 := by omega
   simp [hsame, hflip]
   ring
theorem suzukiSourceV_eq_zero_of_pow_le_allDepth
  (S : BoundingSieve) (n D z : ℕ) (hzD : z ^ (n + 2) ≤ D) :
  suzukiSourceV S n D z = 0 := by
 cases n with
 | zero => rfl
 | succ n =>
   cases n with
   | zero =>
     rw [suzukiSourceV_one]
     apply Finset.sum_eq_zero
     intro p hp
     simp only [Finset.mem_filter] at hp
     rcases hp with ⟨hpSupport, hDp⟩
     have hpSupport' :
       (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
      simpa [suzukiSupportedBelow] using hpSupport
     have hpz : p < z := hpSupport'.2
     have hpow : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by omega)
     have hzD' : z ^ 3 ≤ D := by simpa using hzD
     exfalso
     exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
   | succ n =>
     rw [suzukiSourceV_succ_of_pos S (by omega : 0 < n + 1)]
     apply Finset.sum_eq_zero
     intro p hp
     simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
     rcases hp with ⟨⟨hpP, hpz⟩, hDp, _⟩
     have hpow : p ^ ((n + 2) + 2) < z ^ ((n + 2) + 2) :=
      Nat.pow_lt_pow_left hpz (by omega)
     have hzD' : z ^ ((n + 2) + 2) ≤ D := by
      convert hzD using 1
     exfalso
     exact (not_lt_of_ge hDp) (hpow.trans_le hzD')
noncomputable def suzukiSigmaZero
  (S : BoundingSieve) (N D z : ℕ) (a : ℝ) : ℝ :=
 ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a),
  S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
noncomputable def suzukiSigmaOne
  (S : BoundingSieve) (N D z : ℕ) (a b : ℝ) : ℝ :=
 ∑ p ∈ (suzukiSupportedBelow S z).filter
   (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
  S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
noncomputable def suzukiSigmaTwo
  (S : BoundingSieve) (N D z : ℕ) (b : ℝ) : ℝ :=
 ∑ p ∈ (suzukiSupportedBelow S z).filter (fun p : ℕ => b ≤ (p : ℝ)),
  S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
end
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
theorem suzukiSourceV_eq_zero_of_pow_le
  (S : BoundingSieve) {n D z : ℕ} (hn : 1 ≤ n) (hzD : z ^ (n + 2) ≤ D) :
  suzukiSourceV S n D z = 0 := by
 classical
 cases n with
 | zero => omega
 | succ n =>
   cases n with
   | zero =>
     rw [suzukiSourceV_one]
     norm_num at hzD
     apply sum_eq_zero
     intro p hp
     have hmem := mem_filter.mp hp
     have hpz : p < z := (mem_filter.mp hmem.1).2
     have hp3z3 : p ^ 3 < z ^ 3 := Nat.pow_lt_pow_left hpz (by norm_num)
     omega
   | succ n =>
     rw [suzukiSourceV_succ_of_pos S (by omega)]
     apply sum_eq_zero
     intro p hp
     have hcarrier := mem_filter.mp hp
     have hpz : p < z := (mem_filter.mp hcarrier.1).2
     have hDpow : D ≤ p ^ (n + 4) := by
      simpa [Nat.add_assoc] using hcarrier.2.1
     have hzD' : z ^ (n + 4) ≤ D := by
      simpa [Nat.add_assoc] using hzD
     have hpPow : p ^ (n + 4) < z ^ (n + 4) :=
      Nat.pow_lt_pow_left hpz (by omega)
     omega
theorem suzukiSourceV_inner_eq_zero_of_outer_lower_fails
  (S : BoundingSieve) {n D p : ℕ} (hn : 1 ≤ n) (hp : 0 < p)
  (hfail : ¬ D ≤ p ^ (n + 3)) :
  suzukiSourceV S n (D ⌈/⌉ p) p = 0 := by
 apply suzukiSourceV_eq_zero_of_pow_le S hn
 by_contra h
 have hceil : D ⌈/⌉ p ≤ p ^ (n + 2) := Nat.le_of_not_ge h
 have hDmul : D ≤ p * p ^ (n + 2) :=
  (ceilDiv_le_iff_le_mul hp).1 hceil
 have hpow : p * p ^ (n + 2) = p ^ (n + 3) := by ring
 apply hfail
 simpa [hpow] using hDmul
end
end
section
namespace SuzukiFiniteContinuousLayers
open MeasureTheory intervalIntegral
def sourceEpsilon (n : ℕ) : ℕ := n % 2
noncomputable def dPowDensity (κ t : ℝ) : ℝ := κ * t ^ (κ - 1)
def baseLower (β s : ℝ) : ℝ := min s (β + 1)
def recursionLower (β s : ℝ) (n : ℕ) : ℝ :=
 min (max s (β + sourceEpsilon n)) (β + n)
noncomputable def suzukiLayer (κ β : ℝ) : ℕ → ℝ → ℝ
 | 0, _ => 0
 | 1, s => (s ^ κ)⁻¹ *
   ∫ t in baseLower β s..(β + 1), dPowDensity κ t
 | n + 2, s => (s ^ κ)⁻¹ *
   ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
    suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t
noncomputable def suzukiLayerNumerator (κ β : ℝ) : ℕ → ℝ → ℝ
 | 0, _ => 0
 | 1, s => ∫ t in baseLower β s..(β + 1), dPowDensity κ t
 | n + 2, s =>
   ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
    suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t
noncomputable def finiteSourceLayer (κ β : ℝ) (N : ℕ) (s : ℝ) : ℝ :=
 ∑ n ∈ Finset.Icc 1 N,
  if n % 2 = N % 2 then suzukiLayer κ β n s else 0
theorem suzukiLayer_one (κ β s : ℝ) :
  suzukiLayer κ β 1 s = (s ^ κ)⁻¹ *
   ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl
theorem suzukiLayer_succ_succ (κ β s : ℝ) (n : ℕ) :
  suzukiLayer κ β (n + 2) s = (s ^ κ)⁻¹ *
   ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
    suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl
theorem suzukiLayerNumerator_one (κ β s : ℝ) :
  suzukiLayerNumerator κ β 1 s =
   ∫ t in baseLower β s..(β + 1), dPowDensity κ t := rfl
theorem suzukiLayerNumerator_succ_succ (κ β s : ℝ) (n : ℕ) :
  suzukiLayerNumerator κ β (n + 2) s =
   ∫ t in recursionLower β s (n + 2)..(β + (n + 2)),
    suzukiLayer κ β (n + 1) (t - 1) * dPowDensity κ t := rfl
theorem suzukiLayer_eq_inv_rpow_mul_numerator (κ β : ℝ) (n : ℕ) (s : ℝ) :
  suzukiLayer κ β n s =
   (s ^ κ)⁻¹ * suzukiLayerNumerator κ β n s := by
 cases n with
 | zero => simp [suzukiLayer, suzukiLayerNumerator]
 | succ n =>
   cases n with
   | zero => rfl
   | succ n => rfl
theorem rpow_mul_suzukiLayer_of_ne (κ β : ℝ) (n : ℕ) (s : ℝ)
  (hs : s ^ κ ≠ 0) :
  s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
 rw [suzukiLayer_eq_inv_rpow_mul_numerator]
 field_simp
theorem rpow_mul_suzukiLayer (κ β : ℝ) (n : ℕ) {s : ℝ} (hs : 0 < s) :
  s ^ κ * suzukiLayer κ β n s = suzukiLayerNumerator κ β n s := by
 exact rpow_mul_suzukiLayer_of_ne κ β n s
  (ne_of_gt (Real.rpow_pos_of_pos hs κ))
@[simp]
theorem baseLower_eq_upper {β s : ℝ} (hs : β + 1 ≤ s) :
  baseLower β s = β + 1 := by simp [baseLower, hs]
@[simp]
theorem recursionLower_eq_upper {β s : ℝ} {n : ℕ}
  (hs : β + n ≤ s) : recursionLower β s n = β + n := by
 simp [recursionLower, hs]
theorem suzukiLayerNumerator_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
  (hs : β + n ≤ s) : suzukiLayerNumerator κ β n s = 0 := by
 cases n with
 | zero => rfl
 | succ n =>
   cases n with
   | zero =>
     have hs' : β + 1 ≤ s := by norm_num at hs ⊢; exact hs
     rw [suzukiLayerNumerator_one, baseLower_eq_upper hs']
     exact intervalIntegral.integral_same
   | succ n =>
     have hlower : recursionLower β s (n + 2) = β + ((n : ℝ) + 2) := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
       (recursionLower_eq_upper (β := β) (s := s) (n := n + 2) hs)
     rw [suzukiLayerNumerator_succ_succ, hlower]
     exact intervalIntegral.integral_same
theorem suzukiLayer_eq_zero_of_le (κ β : ℝ) (n : ℕ) {s : ℝ}
  (hs : β + n ≤ s) : suzukiLayer κ β n s = 0 := by
 rw [suzukiLayer_eq_inv_rpow_mul_numerator,
  suzukiLayerNumerator_eq_zero_of_le κ β n hs, mul_zero]
end SuzukiFiniteContinuousLayers
end
section
namespace SuzukiFiniteContinuousLayers.KappaOneModel
open MeasureTheory intervalIntegral
noncomputable section
def eps (n : ℕ) : ℕ := n % 2
def closedDomain (β : ℝ) (n : ℕ) : Set ℝ := Set.Ici (β - eps n)
def parityDomain (β : ℝ) (n : ℕ) : Set ℝ :=
 if n % 2 = 1 then Set.Ioi (β - 1) else Set.Ici β
def lower (β s : ℝ) (n : ℕ) : ℝ :=
 min (max s (β + eps n)) (β + n)
noncomputable def layer (β : ℝ) : ℕ → ℝ → ℝ
 | 0, _ => 0
 | 1, s => s⁻¹ * ∫ _t in min s (β + 1)..(β + 1), (1 : ℝ)
 | n + 2, s =>
   s⁻¹ * ∫ t in lower β s (n + 2)..(β + (n + 2)), layer β (n + 1) (t - 1)
lemma eps_succ_add (n : ℕ) : eps (n + 1) + eps n = 1 := by
 unfold eps
 omega
lemma eps_succ_succ_add (n : ℕ) : eps (n + 2) + eps (n + 1) = 1 := by
 simpa [Nat.add_assoc] using eps_succ_add (n + 1)
lemma parityDomain_subset_closedDomain (β : ℝ) (n : ℕ) :
  parityDomain β n ⊆ closedDomain β n := by
 intro s hs
 change β - ((n % 2 : ℕ) : ℝ) ≤ s
 unfold parityDomain at hs
 split at hs
 ·
  simp only [Set.mem_Ioi] at hs
  norm_num [*]
  linarith
 ·
  simp only [Set.mem_Ici] at hs ⊢
  have hn : n % 2 = 0 := by omega
  rw [hn]
  norm_num at hs ⊢
  exact hs
lemma closedDomain_pos {β : ℝ} (hβ : 1 < β) {n : ℕ} {s : ℝ}
  (hs : s ∈ closedDomain β n) : 0 < s := by
 unfold closedDomain eps at hs
 simp only [Set.mem_Ici] at hs
 have heN : n % 2 < 2 := Nat.mod_lt _ (by norm_num)
 have he : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ heN)
 linarith
lemma lower_mem (β s : ℝ) (n : ℕ) :
  lower β s n ∈ Set.Icc (β + eps n) (β + n) := by
 unfold lower
 constructor
 ·
  apply le_min
  ·
   exact le_max_right _ _
  ·
   have : eps n ≤ n := by
    unfold eps
    omega
   have hcast : (eps n : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
   simpa [add_comm] using add_le_add_left hcast β
 ·
  exact min_le_right _ _
lemma lower_mono (β : ℝ) (n : ℕ) : Monotone (fun s => lower β s n) := by
 intro s t hst
 exact min_le_min_right _ (max_le_max_right _ hst)
lemma lower_continuous (β : ℝ) (n : ℕ) : Continuous (fun s => lower β s n) := by
 unfold lower
 exact (continuous_id.max continuous_const).min continuous_const
structure Regular (β : ℝ) (n : ℕ) : Prop where
 continuous : ContinuousOn (layer β n) (closedDomain β n)
 nonneg : ∀ s ∈ closedDomain β n, 0 ≤ layer β n s
 weighted_antitone : AntitoneOn (fun s => s * layer β n s) (closedDomain β n)
lemma shifted_mem_previous {β : ℝ} {n : ℕ} {t : ℝ}
  (ht : β + eps (n + 2) ≤ t) : t - 1 ∈ closedDomain β (n + 1) := by
 unfold closedDomain
 simp only [Set.mem_Ici]
 have he := eps_succ_succ_add n
 have heR : (eps (n + 2) : ℝ) + eps (n + 1) = 1 := by exact_mod_cast he
 linarith
lemma regular_zero (β : ℝ) : Regular β 0 := by
 constructor
 ·
  exact continuousOn_const
 ·
  simp [layer]
 ·
  intro a ha b hb hab
  simp [layer]
lemma regular_one {β : ℝ} (hβ : 1 < β) : Regular β 1 := by
 let a : ℝ := β - 1
 let b : ℝ := β + 1
 have hab : a ≤ b := by dsimp [a, b]; linarith
 have hF : ContinuousOn (fun x => ∫ _t in x..b, (1 : ℝ)) (Set.Icc a b) :=
  continuousOn_integral_to_const hab continuousOn_const
 have hmin_cont : ContinuousOn (fun s => min s b) (closedDomain β 1) :=
  (continuous_id.min continuous_const).continuousOn
 have hmin_map : Set.MapsTo (fun s => min s b) (closedDomain β 1) (Set.Icc a b) := by
  intro s hs
  change a ≤ min s b ∧ min s b ≤ b
  constructor
  ·
   apply le_min
   ·
    simpa [closedDomain, eps, a] using hs
   ·
    exact hab
  ·
   exact min_le_right _ _
 have hnum : ContinuousOn (fun s => ∫ _t in min s b..b, (1 : ℝ))
   (closedDomain β 1) := by
  change ContinuousOn ((fun x => ∫ _t in x..b, (1 : ℝ)) ∘ fun s => min s b)
   (closedDomain β 1)
  exact hF.comp hmin_cont hmin_map
 constructor
 ·
  rw [show layer β 1 = (fun s => s⁻¹ * ∫ _t in min s b..b, (1 : ℝ)) by
   funext s; rfl]
  exact (continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))).mul hnum
 ·
  intro s hs
  rw [layer]
  exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
   (intervalIntegral.integral_nonneg (min_le_right _ _) (by simp))
 ·
  intro s hs t ht hst
  have hspos := closedDomain_pos hβ hs
  have htpos := closedDomain_pos hβ ht
  simp only [layer]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
   ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
  apply intervalIntegral.integral_mono_interval
    (min_le_min_right b hst) (min_le_right _ _) le_rfl
  ·
   filter_upwards [] with x
   norm_num
  ·
   exact continuous_const.intervalIntegrable _ _
lemma regular_step {β : ℝ} (hβ : 1 < β) (n : ℕ)
  (ih : Regular β (n + 1)) : Regular β (n + 2) := by
 let a : ℝ := β + eps (n + 2)
 let b : ℝ := β + (n + 2)
 let g : ℝ → ℝ := fun t => layer β (n + 1) (t - 1)
 have hab : a ≤ b := by
  dsimp [a, b]
  have : eps (n + 2) ≤ n + 2 := by unfold eps; omega
  have hcast : (eps (n + 2) : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast this
  simpa [add_comm, Nat.cast_add, Nat.cast_ofNat] using add_le_add_left hcast β
 have hg : ContinuousOn g (Set.Icc a b) := by
  apply ih.continuous.comp (continuous_id.sub continuous_const).continuousOn
  intro t ht
  exact shifted_mem_previous ht.1
 have hg_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ g t := by
  intro t ht
  exact ih.nonneg _ (shifted_mem_previous ht.1)
 have hF : ContinuousOn (fun x => ∫ t in x..b, g t) (Set.Icc a b) :=
  continuousOn_integral_to_const hab hg
 have hnum : Continuous (fun s => ∫ t in lower β s (n + 2)..b, g t) := by
  apply hF.comp_continuous (lower_continuous β (n + 2))
  intro s
  simpa [a, b] using lower_mem β s (n + 2)
 constructor
 ·
  have hinv : ContinuousOn (fun s : ℝ => s⁻¹) (closedDomain β (n + 2)) :=
   continuousOn_id.inv₀ (fun s hs => ne_of_gt (closedDomain_pos hβ hs))
  rw [show layer β (n + 2) =
   (fun s => s⁻¹ * ∫ t in lower β s (n + 2)..b, g t) by funext s; rfl]
  exact hinv.mul hnum.continuousOn
 ·
  intro s hs
  rw [layer]
  have hl := lower_mem β s (n + 2)
  have hI : 0 ≤ ∫ t in lower β s (n + 2)..(β + (n + 2 : ℕ)),
    layer β (n + 1) (t - 1) :=
   intervalIntegral.integral_nonneg hl.2 (by
    intro t ht
    apply hg_nonneg t
    constructor
    ·
     exact hl.1.trans ht.1
    ·
     simpa [b, Nat.cast_add, Nat.cast_ofNat] using ht.2)
  exact mul_nonneg (le_of_lt (inv_pos.mpr (closedDomain_pos hβ hs)))
   (by simpa [Nat.cast_add, Nat.cast_ofNat] using hI)
 ·
  intro s hs t ht hst
  have hspos := closedDomain_pos hβ hs
  have htpos := closedDomain_pos hβ ht
  simp only [layer]
  rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt htpos), one_mul,
   ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hspos), one_mul]
  have hmono :
    (∫ x in lower β t (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1)) ≤
    ∫ x in lower β s (n + 2)..(β + (n + 2 : ℕ)), layer β (n + 1) (x - 1) := by
   apply intervalIntegral.integral_mono_interval
     (lower_mono β (n + 2) hst) (lower_mem β t (n + 2)).2 le_rfl
   ·
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    apply hg_nonneg x
    constructor
    ·
     exact (lower_mem β s (n + 2)).1.trans hx.1.le
    ·
     simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
   ·
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (lower_mem β s (n + 2)).2]
    apply hg.mono
    intro x hx
    constructor
    ·
     exact (lower_mem β s (n + 2)).1.trans hx.1
    ·
     simpa [b, Nat.cast_add, Nat.cast_ofNat] using hx.2
  simpa [Nat.cast_add, Nat.cast_ofNat] using hmono
theorem regular {β : ℝ} (hβ : 1 < β) (n : ℕ) : Regular β n := by
 induction n using Nat.twoStepInduction with
 | zero => exact regular_zero β
 | one => exact regular_one hβ
 | more n _ ih => exact regular_step hβ n ih
theorem continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
  ContinuousOn (layer β n) (parityDomain β n) :=
 (regular hβ n).continuous.mono (parityDomain_subset_closedDomain β n)
theorem nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
  ∀ s ∈ parityDomain β n, 0 ≤ layer β n s := by
 intro s hs
 exact (regular hβ n).nonneg s (parityDomain_subset_closedDomain β n hs)
theorem weighted_antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
  AntitoneOn (fun s => s * layer β n s) (parityDomain β n) :=
 (regular hβ n).weighted_antitone.mono (parityDomain_subset_closedDomain β n)
theorem antitoneOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
  AntitoneOn (layer β n) (parityDomain β n) := by
 intro s hs t ht hst
 have hs' := parityDomain_subset_closedDomain β n hs
 have ht' := parityDomain_subset_closedDomain β n ht
 have hweighted := (regular hβ n).weighted_antitone hs' ht' hst
 have hscale : s * layer β n t ≤ t * layer β n t :=
  mul_le_mul_of_nonneg_right hst ((regular hβ n).nonneg t ht')
 nlinarith [hscale.trans hweighted, closedDomain_pos hβ hs']
theorem layer_eq_suzukiLayer (β : ℝ) (n : ℕ) (s : ℝ) :
  layer β n s = MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer 1 β n s := by
 induction n using Nat.twoStepInduction generalizing s with
 | zero => rfl
 | one =>
   simp [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer,
    MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.baseLower,
    MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
 | more n _ ih =>
   rw [layer, MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.suzukiLayer]
   have hinv : s⁻¹ = (s ^ (1 : ℝ))⁻¹ := by norm_num
   rw [← hinv]
   have hlower : lower β s (n + 2) =
     MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.recursionLower β s (n + 2) := rfl
   rw [hlower]
   congr 1
   apply intervalIntegral.integral_congr
   intro t _
   dsimp
   rw [ih]
   norm_num [MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers.dPowDensity]
end
end SuzukiFiniteContinuousLayers.KappaOneModel
namespace SuzukiFiniteContinuousLayers
abbrev suzukiParityDomainOne := KappaOneModel.parityDomain
theorem suzukiLayer_one_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β) (n : ℕ) :
  ContinuousOn (suzukiLayer 1 β n) (suzukiParityDomainOne β n) := by
 exact (KappaOneModel.continuousOn_parityDomain hβ n).congr
  (fun s _ => (KappaOneModel.layer_eq_suzukiLayer β n s).symm)
end SuzukiFiniteContinuousLayers
end
section
namespace SuzukiFiniteContinuousLayers
open KappaOneModel
noncomputable section
theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
  (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
  suzukiLayerNumerator 1 β n s =
   ∫ t in recursionLower β s n..(β + n),
    suzukiLayer 1 β (n - 1) (t - 1) := by
 obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
 simpa [dPowDensity, Nat.cast_add, Nat.cast_ofNat] using
  suzukiLayerNumerator_succ_succ (1 : ℝ) β s k
private lemma parityDomain_eq_of_mod_eq {β : ℝ} {m n : ℕ}
  (h : m % 2 = n % 2) : parityDomain β m = parityDomain β n := by
 simp only [parityDomain, h]
private lemma sourceTerm_continuousOn {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
  ContinuousOn (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
   (parityDomain β N) := by
 by_cases h : n % 2 = N % 2
 ·
  simp only [h, if_true]
  have hn := continuousOn_parityDomain hβ n
  rw [parityDomain_eq_of_mod_eq h] at hn
  exact hn.congr fun s _ => (layer_eq_suzukiLayer β n s).symm
 ·
  simp only [h, if_false]
  exact continuousOn_const
private lemma sourceTerm_nonneg {β : ℝ} (hβ : 1 < β) (N n : ℕ)
  {s : ℝ} (hs : s ∈ parityDomain β N) :
  0 ≤ (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0) := by
 by_cases h : n % 2 = N % 2
 ·
  simp only [h, if_true]
  rw [← layer_eq_suzukiLayer]
  apply nonneg_on_parityDomain hβ n s
  rwa [parityDomain_eq_of_mod_eq h]
 ·
  simp [h]
private lemma sourceTerm_weighted_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
  AntitoneOn
   (fun s => s * (if n % 2 = N % 2 then suzukiLayer 1 β n s else 0))
   (parityDomain β N) := by
 by_cases h : n % 2 = N % 2
 ·
  simp only [h, if_true]
  have hn := weighted_antitoneOn_parityDomain hβ n
  rw [parityDomain_eq_of_mod_eq h] at hn
  intro s hs t ht hst
  simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
 ·
  simp only [h, if_false, mul_zero]
  intro s hs t ht hst
  exact le_rfl
private lemma sourceTerm_antitone {β : ℝ} (hβ : 1 < β) (N n : ℕ) :
  AntitoneOn
   (fun s => if n % 2 = N % 2 then suzukiLayer 1 β n s else 0)
   (parityDomain β N) := by
 by_cases h : n % 2 = N % 2
 ·
  simp only [h, if_true]
  have hn := antitoneOn_parityDomain hβ n
  rw [parityDomain_eq_of_mod_eq h] at hn
  intro s hs t ht hst
  simpa only [← layer_eq_suzukiLayer] using hn hs ht hst
 ·
  simp only [h, if_false]
  intro s hs t ht hst
  exact le_rfl
theorem finiteSourceLayer_continuousOn_parityDomain {β : ℝ} (hβ : 1 < β)
  (N : ℕ) : ContinuousOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
 classical
 unfold finiteSourceLayer
 exact continuousOn_finsetSum _ fun n _ => sourceTerm_continuousOn hβ N n
theorem finiteSourceLayer_nonneg_on_parityDomain {β : ℝ} (hβ : 1 < β)
  (N : ℕ) {s : ℝ} (hs : s ∈ parityDomain β N) :
  0 ≤ finiteSourceLayer 1 β N s := by
 unfold finiteSourceLayer
 exact Finset.sum_nonneg fun n _ => sourceTerm_nonneg hβ N n hs
theorem finiteSourceLayer_weighted_antitoneOn_parityDomain
  {β : ℝ} (hβ : 1 < β) (N : ℕ) :
  AntitoneOn (fun s => s * finiteSourceLayer 1 β N s) (parityDomain β N) := by
 intro s hs t ht hst
 unfold finiteSourceLayer
 simp only [Finset.mul_sum]
 exact Finset.sum_le_sum fun n _ =>
  sourceTerm_weighted_antitone hβ N n hs ht hst
theorem finiteSourceLayer_antitoneOn_parityDomain
  {β : ℝ} (hβ : 1 < β) (N : ℕ) :
  AntitoneOn (finiteSourceLayer 1 β N) (parityDomain β N) := by
 intro s hs t ht hst
 unfold finiteSourceLayer
 exact Finset.sum_le_sum fun n _ => sourceTerm_antitone hβ N n hs ht hst
theorem finiteSourceLayer_eq_zero_of_le (β : ℝ) (N : ℕ) {s : ℝ}
  (hs : β + N ≤ s) : finiteSourceLayer 1 β N s = 0 := by
 classical
 unfold finiteSourceLayer
 apply Finset.sum_eq_zero
 intro n hn
 have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
 have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
 have hβnN : β + (n : ℝ) ≤ β + (N : ℝ) := by linarith
 have hns : β + n ≤ s := hβnN.trans hs
 rw [suzukiLayer_eq_zero_of_le 1 β n hns]
 split <;> rfl
end
end SuzukiFiniteContinuousLayers
end
section
open scoped Classical
open Finset
section
namespace SwitchingPrinciple
open SuzukiFiniteContinuousLayers
noncomputable def suzukiYOne (D β : ℝ) : ℝ := D ^ (1 / (β + 1))
noncomputable def suzukiVOneNormalized
  (S : BoundingSieve) (D β z : ℝ) : ℝ :=
 suzukiLemmaEightSixPrimeSum S D (suzukiYOne D β) z (fun _ => 1)
noncomputable def suzukiVProduct (S : BoundingSieve) (z : ℝ) : ℝ :=
 ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < z),
  (1 - S.nu p)

theorem sieveDepthVolume_pos (S : BoundingSieve) (z : ℝ) : 0 < suzukiVProduct S z :=
 suzukiVProduct_pos S z
noncomputable def suzukiVOne
  (S : BoundingSieve) (D β z : ℝ) : ℝ :=
 suzukiVProduct S z * suzukiVOneNormalized S D β z
private theorem sum_prime_times_tail_product (P : Finset ℕ) (f : ℕ → ℝ)
  (hf : ∀ p ∈ P, f p ≠ 1) :
  (∑ p ∈ P, f p * ∏ q ∈ P.filter (p ≤ ·), (1 - f q)⁻¹) =
   (∏ p ∈ P, (1 - f p)⁻¹) - 1 := by
 classical
 induction P using Finset.strongInductionOn
 rename_i P ih
 by_cases hP : P.Nonempty
 ·
  let p := P.min' hP
  let Q := P.erase p
  have hp : p ∈ P := P.min'_mem hP
  have hQ : Q ⊂ P := Finset.erase_ssubset hp
  have hinsert : insert p Q = P := Finset.insert_erase hp
  have hnot : p ∉ Q := Finset.notMem_erase p P
  have hfirst : P.filter (p ≤ ·) = P := by
   ext q
   exact Finset.mem_filter.trans ⟨And.left, fun hq => ⟨hq, P.min'_le q hq⟩⟩
  have htail (q) (hq : q ∈ Q) : P.filter (q ≤ ·) = Q.filter (q ≤ ·) := by
   ext r
   simp only [Finset.mem_filter, Q, Finset.mem_erase]
   refine ⟨fun h => ⟨⟨?_, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
   intro hr
   have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
   have hpq : p ≤ q := P.min'_le q (Finset.mem_erase.mp hq).2
   exact hqp (le_antisymm (hr ▸ h.2) hpq)
  have hprod := Finset.prod_insert (s := Q) (f := fun q => (1 - f q)⁻¹) hnot
  rw [hinsert] at hprod
  have hsum := Finset.sum_insert (s := Q)
   (f := fun q => f q * ∏ r ∈ P.filter (q ≤ ·), (1 - f r)⁻¹) hnot
  rw [hinsert, hfirst] at hsum
  have htailSum := Finset.sum_congr rfl (fun q hq =>
   congrArg (fun A : Finset ℕ => f q * ∏ r ∈ A, (1 - f r)⁻¹) (htail q hq))
  have hn : 1 - f p ≠ 0 := sub_ne_zero.mpr (hf p hp).symm
  have hv : f p * (1 - f p)⁻¹ + 1 = (1 - f p)⁻¹ := by
   field_simp <;> ring
  rw [hsum, htailSum, ih Q hQ (fun q hq => hf q (hQ.subset hq)), hprod]
  linear_combination (∏ q ∈ Q, (1 - f q)⁻¹) * hv
 ·
  simp [Finset.not_nonempty_iff_eq_empty.mp hP]

theorem suzukiVOneNormalized_eq_localRatio_sub_one
  (S : BoundingSieve) (D β z : ℝ)
  (_hyz : suzukiYOne D β ≤ z) :
  suzukiVOneNormalized S D β z = suzukiLocalRatio S (suzukiYOne D β) z - 1 := by
 classical
 let P := S.prodPrimes.primeFactors.filter (fun q : ℕ => suzukiYOne D β ≤ (q : ℝ) ∧ (q : ℝ) < z)
 have hP (p) (hp : p ∈ P) : S.nu p ≠ 1 := by
  have hpS := (Finset.mem_filter.mp hp).1
  exact ne_of_lt (S.nu_lt_one_of_prime p (Nat.prime_of_mem_primeFactors hpS)
   (Nat.mem_primeFactors.mp hpS).2.1)
 unfold suzukiVOneNormalized suzukiLemmaEightSixPrimeSum suzukiLocalRatio
 simp only [mul_one]
 rw [← sum_prime_times_tail_product P S.nu hP]
 apply Finset.sum_congr rfl
 intro p hp
 congr 1
 apply Finset.prod_congr _ (fun _ _ => rfl)
 ext q
 simp only [P, Finset.mem_filter]
 rcases Finset.mem_filter.mp hp with ⟨_, hpy, _⟩
 refine ⟨fun ⟨hq, hpq, hqz⟩ => ⟨⟨hq, hpy.trans ?_, hqz⟩, hpq⟩,
  fun ⟨⟨hq, _, hqz⟩, hpq⟩ => ⟨hq, hpq, hqz⟩⟩
 exact_mod_cast hpq

theorem suzukiLayer_one_eq_base_main
  {β s : ℝ} (hs : 0 < s) (hsβ : s ≤ β + 1) :
  suzukiLayer 1 β 1 s = (β + 1 - s) / s := by
 rw [suzukiLayer_one]
 simp only [baseLower, min_eq_left hsβ, dPowDensity]
 norm_num
 field_simp
theorem finiteSourceLayer_one_eq_suzukiLayer (β s : ℝ) :
  finiteSourceLayer 1 β 1 s = suzukiLayer 1 β 1 s := by
 simp [finiteSourceLayer]
theorem suzukiLocalRatio_eq_max_two
  (S : BoundingSieve) (w z : ℝ) :
  suzukiLocalRatio S w z = suzukiLocalRatio S (max w 2) z := by
 unfold suzukiLocalRatio
 congr 1
 ext p
 simp only [Finset.mem_filter]
 constructor
 ·
  rintro ⟨hp, hwp, hpz⟩
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpprime.two_le
  exact ⟨hp, max_le hwp hp2, hpz⟩
 ·
  rintro ⟨hp, hwp, hpz⟩
  exact ⟨hp, (le_max_left w 2).trans hwp, hpz⟩
theorem suzukiVOneNormalized_le_fOne_add_localError
  {S : BoundingSieve} {D β z s K : ℝ}
  (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
  (hz : z = D ^ (1 / s))
  (hz2 : 2 ≤ z)
  (hK : 0 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiVOneNormalized S D β z ≤
   finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * log D) := by
 have hβp : 0 < β + 1 := by linarith
 have hD0 : 0 < D := zero_lt_one.trans hD
 have hlogD : 0 < log D := Real.log_pos hD
 have hy_formula : log (suzukiYOne D β) = log D / (β + 1) := by
  rw [suzukiYOne, Real.log_rpow hD0]
  ring
 have hz_formula : log z = log D / s := by
  rw [hz, Real.log_rpow hD0]
  ring
 have hExp : 1 / (β + 1) ≤ 1 / s := by
  exact one_div_le_one_div_of_le hs hsβ
 have hyz : suzukiYOne D β ≤ z := by
  rw [suzukiYOne, hz]
  exact Real.rpow_le_rpow_of_exponent_le hD.le hExp
 let w : ℝ := max (suzukiYOne D β) 2
 have hw2 : 2 ≤ w := le_max_right _ _
 have hwz : w ≤ z := max_le hyz hz2
 have hy1 : 1 < suzukiYOne D β := by
  rw [suzukiYOne]
  exact Real.one_lt_rpow hD (by positivity)
 have hw1 : 1 < w := hy1.trans_le (le_max_left _ _)
 have hlogy : 0 < log (suzukiYOne D β) := Real.log_pos hy1
 have hlogw : 0 < log w := Real.log_pos hw1
 have hlogz : 0 < log z := Real.log_pos (lt_of_lt_of_le (by norm_num) hz2)
 have hyw : suzukiYOne D β ≤ w := le_max_left _ _
 have hlogyw : log (suzukiYOne D β) ≤ log w :=
  Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hy1) (zero_lt_one.trans hw1) hyw
 have hinv : 1 / log w ≤ 1 / log (suzukiYOne D β) :=
  one_div_le_one_div_of_le hlogy hlogyw
 have hquot : log z / log w ≤
   log z / log (suzukiYOne D β) := by
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hlogz.le
 have hKquot : K / log w ≤ K / log (suzukiYOne D β) := by
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hinv hK
 have hprodmono :
   (log z / log w) * (1 + K / log w) ≤
    (log z / log (suzukiYOne D β)) *
     (1 + K / log (suzukiYOne D β)) := by
  exact mul_le_mul hquot (by linarith [hKquot])
   (by positivity) (by positivity)
 rw [suzukiVOneNormalized_eq_localRatio_sub_one S D β z hyz]
 have hprod := hlocal w z hw2 hwz
 have hratioMax : suzukiLocalRatio S w z - 1 ≤
   (log z / log (suzukiYOne D β)) *
    (1 + K / log (suzukiYOne D β)) - 1 :=
  (sub_le_sub_right hprod 1).trans (sub_le_sub_right hprodmono 1)
 have hratio : suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
   (log z / log (suzukiYOne D β)) *
    (1 + K / log (suzukiYOne D β)) - 1 :=
  by simpa [w, suzukiLocalRatio_eq_max_two] using hratioMax
 calc
  suzukiLocalRatio S (suzukiYOne D β) z - 1 ≤
    (log z / log (suzukiYOne D β)) *
     (1 + K / log (suzukiYOne D β)) - 1 := hratio
  _ = (β + 1 - s) / s + K * (β + 1) ^ 2 / (s * log D) := by
   rw [hy_formula, hz_formula]
   field_simp
   ring
  _ = finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 /
     (s * log D) := by
   rw [finiteSourceLayer_one_eq_suzukiLayer,
    suzukiLayer_one_eq_base_main hs hsβ]
theorem suzukiVOne_le_V_mul_fOne_add_localError
  {S : BoundingSieve} {D β z s K : ℝ}
  (hD : 1 < D) (hβ : 1 < β) (hs : 0 < s) (hsβ : s ≤ β + 1)
  (hz : z = D ^ (1 / s)) (hz2 : 2 ≤ z) (hK : 0 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiVOne S D β z ≤ suzukiVProduct S z *
   (finiteSourceLayer 1 β 1 s + K * (β + 1) ^ 2 / (s * log D)) := by
 unfold suzukiVOne
 exact mul_le_mul_of_nonneg_left
  (suzukiVOneNormalized_le_fOne_add_localError
   hD hβ hs hsβ hz hz2 hK hlocal)
  (sieveDepthVolume_pos S z).le
end SwitchingPrinciple
end
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
@[simp]
theorem suzukiYOne_two (D : ℝ) :
  suzukiYOne D 2 = D ^ (1 / 3 : ℝ) := by
 norm_num [suzukiYOne]
theorem suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler
  (S : BoundingSieve) {p : ℕ} {z : ℝ} (hpz : (p : ℝ) < z) :
  suzukiVProduct S z * suzukiLocalRatio S (p : ℝ) z = sourceDiscreteEuler S p := by
 classical
 let B := S.prodPrimes.primeFactors.filter (fun q : ℕ => (q : ℝ) < z)
 let A := S.prodPrimes.primeFactors.filter (fun q : ℕ => q < p)
 let C := S.prodPrimes.primeFactors.filter
  (fun q : ℕ => (p : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) < z)
 have hA : B.filter (fun q => q < p) = A := by
  ext q
  simp only [B, A, Finset.mem_filter]
  constructor
  ·
   exact fun h => ⟨h.1.1, h.2⟩
  ·
   rintro ⟨hqP, hqp⟩
   have hqr : (q : ℝ) < (p : ℝ) := by exact_mod_cast hqp
   exact ⟨⟨hqP, hqr.trans hpz⟩, hqp⟩
 have hC : B.filter (fun q => ¬ q < p) = C := by
  ext q
  simp only [B, C, Finset.mem_filter]
  constructor
  ·
   rintro ⟨⟨hqP, hqz⟩, hnqp⟩
   have hpq : p ≤ q := Nat.le_of_not_gt hnqp
   exact ⟨hqP, (by exact_mod_cast hpq), hqz⟩
  ·
   rintro ⟨hqP, hpq, hqz⟩
   have hpq' : p ≤ q := by exact_mod_cast hpq
   exact ⟨⟨hqP, hqz⟩, Nat.not_lt_of_ge hpq'⟩
 have hpartition :
   (∏ q ∈ B, (1 - S.nu q)) =
    (∏ q ∈ A, (1 - S.nu q)) * (∏ q ∈ C, (1 - S.nu q)) := by
  rw [← hA, ← hC]
  exact (Finset.prod_filter_mul_prod_filter_not B (fun q => q < p)
   (fun q => 1 - S.nu q)).symm
 have hCne : (∏ q ∈ C, (1 - S.nu q)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro q hq
  have hqP : q ∈ S.prodPrimes.primeFactors := by
   exact (Finset.mem_filter.mp hq).1
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hqP
  have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hqP).2.1
  exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime q hqprime hqdiv))
 unfold suzukiVProduct suzukiLocalRatio sourceDiscreteEuler suzukiSupportedBelow
 change (∏ q ∈ B, (1 - S.nu q)) *
   (∏ q ∈ C, (1 - S.nu q)⁻¹) = ∏ q ∈ A, (1 - S.nu q)
 rw [Finset.prod_inv_distrib, hpartition, mul_assoc, mul_inv_cancel₀ hCne, mul_one]
end
end
section
open scoped Classical
open MeasureTheory Set
namespace SwitchingPrinciple
noncomputable def suzukiLemmaEightSevenPrimeSum
  (S : BoundingSieve) (D w v z : ℝ) (H : ℝ → ℝ) : ℝ :=
 ∑ p ∈ S.prodPrimes.primeFactors.filter
   (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v),
  S.nu p *
   (∏ q ∈ S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹) *
   H (log D / log p)
class _root_.H2SievePrimeSumBound : Prop where
 bound
  {S : BoundingSieve} {D z v w s τ σ K : ℝ} {H : ℝ → ℝ}
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hHcont : Continuous H)
  (hH0 : ∀ t ∈ Set.Icc τ σ, 0 ≤ H t)
  (hHt : AntitoneOn (fun t => H t * t) (Set.Icc τ σ))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiLemmaEightSevenPrimeSum S D w v z H ≤
   (1 / s) * (∫ t in τ..σ, H t) +
    (6 * K ^ 2 * H τ / log w) * (τ / s)
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem suzukiLemmaEightSevenDimensionOne
  {S : BoundingSieve} {D z v w s τ σ K : ℝ} {H : ℝ → ℝ}
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hHcont : Continuous H)
  (hH0 : ∀ t ∈ Set.Icc τ σ, 0 ≤ H t)
  (hHt : AntitoneOn (fun t => H t * t) (Set.Icc τ σ))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiLemmaEightSevenPrimeSum S D w v z H ≤
   (1 / s) * (∫ t in τ..σ, H t) +
    (6 * K ^ 2 * H τ / log w) * (τ / s) := hPrimeSum.bound hD hz2 hv2 hw2 hwv hvz hz hv hw hHcont hH0 hHt hK hlocal
end
end SwitchingPrinciple
end
section
open scoped Classical
open Set
namespace SwitchingPrinciple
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
theorem ofDepth_pred_eq_opposite {N : ℕ} (hN : 1 ≤ N) :
  ofDepth (N - 1) = (ofDepth N).opposite := by
 rcases Nat.even_or_odd N with hEven | hOdd
 ·
  have hPredOdd : Odd (N - 1) := by
   obtain ⟨k, hk⟩ := hEven
   have hkpos : 0 < k := by omega
   refine ⟨k - 1, ?_⟩
   omega
  simp [ofDepth_of_even hEven, ofDepth_of_odd hPredOdd, opposite]
 ·
  have hPredEven : Even (N - 1) := by
   obtain ⟨k, hk⟩ := hOdd
   refine ⟨k, ?_⟩
   omega
  simp [ofDepth_of_odd hOdd, ofDepth_of_even hPredEven, opposite]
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
 (1 + s ^ d / log D) ^ s *
  s ^ (H.kappaHat - 1 + 1) * H.T (ErrorSign.ofDepth N) s
noncomputable def qD
  (H : Section13HatLayers) (sign : ErrorSign) (D d Δ s : ℝ) : ℝ :=
 (1 + s ^ d / log D) ^ (s - 1) *
  (s - 1) ^ (H.kappaHat - 1 + 1) * H.T sign (s - 1) *
   (s / (s - 1)) ^ Δ
noncomputable def lambda
  (H : Section13HatLayers) (sign : ErrorSign) (D d ε t : ℝ) : ℝ :=
 (1 + (t + ε) ^ d / log D) ^ t *
  t ^ (H.kappaHat + 1) * H.T sign t
theorem errorEnvelope_odd {N : ℕ} (hN : Odd N) (H : Section13HatLayers) (D d s : ℝ) :
  errorEnvelope H N D d s =
   (1 + s ^ d / log D) ^ s * s * H.Tplus s := by
 simp [errorEnvelope, Section13HatLayers.kappaHat, ErrorSign.ofDepth_of_odd hN,
  Section13HatLayers.T]
theorem equation14_13_source_normalization
  (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N) (x d s : ℝ) :
  errorEnvelope H (N - 1) x d (s - 1) =
   (1 + (s - 1) ^ d / log x) ^ (s - 1) *
    (s - 1) *
     H.T (ErrorSign.ofDepth N).opposite (s - 1) := by
 unfold errorEnvelope Section13HatLayers.kappaHat
 rw [ErrorSign.ofDepth_pred_eq_opposite hN]
 norm_num [Real.rpow_one]
def Claim14_13PointwisePremise
  (H : Section13HatLayers) (N : ℕ) (D d Δ s x : ℝ) : Prop :=
 errorEnvelope H (N - 1) x d (s - 1) * (log x) ^ (-Δ) ≤
  (log D) ^ (-Δ) * qD H (ErrorSign.ofDepth N).opposite D d Δ s
theorem errorEnvelope_nonneg
  (H : Section13HatLayers) (N : ℕ) {D d s : ℝ}
  (hD : 1 < D) (hs : 0 ≤ s) (hT : 0 ≤ H.T (ErrorSign.ofDepth N) s) :
  0 ≤ errorEnvelope H N D d s := by
 unfold errorEnvelope
 have hbase : 0 ≤ 1 + s ^ d / log D := (h2Sieve_errorBase_pos hD hs).le
 exact mul_nonneg
  (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg hs _)) hT
theorem lambda_nonneg
  (H : Section13HatLayers) (sign : ErrorSign) {D d ε t : ℝ}
  (hD : 1 < D) (hε : 0 ≤ ε) (ht : 0 ≤ t) (hT : 0 ≤ H.T sign t) :
  0 ≤ lambda H sign D d ε t := by
 unfold lambda
 have hte : 0 ≤ t + ε := add_nonneg ht hε
 have hbase : 0 ≤ 1 + (t + ε) ^ d / log D := (h2Sieve_errorBase_pos hD hte).le
 exact mul_nonneg
  (mul_nonneg (Real.rpow_nonneg hbase _) (Real.rpow_nonneg ht _)) hT
theorem qD_pos
  (H : Section13HatLayers) (sign : ErrorSign) {D d Δ s : ℝ}
  (hD : 1 < D) (hs : 1 < s) (hT : 0 < H.T sign (s - 1)) :
  0 < qD H sign D d Δ s := by
 unfold qD
 have hs0 : 0 < s := zero_lt_one.trans hs
 have hsm0 : 0 < s - 1 := sub_pos.mpr hs
 have hbase : 0 < 1 + s ^ d / log D := h2Sieve_errorBase_pos hD hs0.le
 exact mul_pos
  (mul_pos
   (mul_pos (Real.rpow_pos_of_pos hbase _) (Real.rpow_pos_of_pos hsm0 _)) hT)
  (Real.rpow_pos_of_pos (div_pos hs0 hsm0) _)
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
end SwitchingPrinciple
end
section
open Set Filter Topology MeasureTheory intervalIntegral
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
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
   (1 + (t + ε) ^ d / log D) ^ t * weightedHat H sign t := by
 norm_num [lambda, weightedHat, Section13HatLayers.kappaHat]
 ac_rfl
def hatTailIntegrand (H : Section13HatLayers) (sign : ErrorSign) (t : ℝ) : ℝ :=
 t * H.T sign.opposite (t - 1)
theorem integrableOn_hatTailIntegrand_Ioi
  {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
  (sign : ErrorSign) (ha : β + sign.epsilon < a) :
  IntegrableOn (hatTailIntegrand H sign) (Ioi a) := by
 let f : ℝ → ℝ := weightedHat H sign
 let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
 have hcont : ContinuousWithinAt f (Ici a) a :=
  (hH.dde sign a ha).continuousAt.continuousWithinAt
 have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
  intro x hx
  simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
 have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
  intro x hx
  have hx1 : 1 < x := by
   have hβ : 1 < β := hH.beta_gt_one
   have hax : a < x := hx
   cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
  dsimp only [f', hatTailIntegrand]
  exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
   (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
 have hi : IntegrableOn f' (Ioi a) :=
  integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
   (by simpa only [f] using hH.weighted_tendsto_zero sign)
 have hineg := hi.neg
 change IntegrableOn (fun t => -f' t) (Ioi a) at hineg
 dsimp only [f'] at hineg
 simpa only [neg_neg] using hineg
theorem integral_Ioi_hatTailIntegrand
  {H : Section13HatLayers} {β a : ℝ} (hH : Section13HatContract H β)
  (sign : ErrorSign) (ha : β + sign.epsilon < a) :
  (∫ t in Ioi a, hatTailIntegrand H sign t) = weightedHat H sign a := by
 let f : ℝ → ℝ := weightedHat H sign
 let f' : ℝ → ℝ := fun t => -hatTailIntegrand H sign t
 have hcont : ContinuousWithinAt f (Ici a) a :=
  (hH.dde sign a ha).continuousAt.continuousWithinAt
 have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x := by
  intro x hx
  simpa [f, f', hatTailIntegrand, neg_mul] using hH.dde sign x (ha.trans hx)
 have hnonpos : ∀ x ∈ Ioi a, f' x ≤ 0 := by
  intro x hx
  have hx1 : 1 < x := by
   have hβ : 1 < β := hH.beta_gt_one
   have hax : a < x := hx
   cases sign <;> simp [ErrorSign.epsilon] at ha <;> linarith
  dsimp only [f', hatTailIntegrand]
  exact neg_nonpos.mpr (mul_nonneg (zero_le_one.trans hx1.le)
   (le_of_lt (hH.positive sign.opposite (x - 1) (sub_pos.mpr hx1))))
 have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
  (by simpa only [f] using hH.weighted_tendsto_zero sign)
 simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open Set Filter Topology
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def perturbation (D d ε t : ℝ) : ℝ :=
 (1 + (t + ε) ^ d / log D) ^ t
noncomputable def perturbationSlope (D d ε t : ℝ) : ℝ :=
 log (1 + (t + ε) ^ d / log D) +
  t * (d * (t + ε) ^ (d - 1) / log D) /
   (1 + (t + ε) ^ d / log D)
lemma perturbationSlope_le
  {D d ε t σ : ℝ} (hlog : 0 < log D) (hd : 0 ≤ d)
  (ht : 1 ≤ t) (htσ : t ≤ σ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
  perturbationSlope D d ε t ≤
   (1 + σ * d) * (σ + 1) ^ d / log D := by
 let x := t + ε
 let u := x ^ d / log D
 have hx1 : 1 ≤ x := by dsimp [x]; linarith
 have hx0 : 0 ≤ x := le_trans (by norm_num) hx1
 have hu0 : 0 ≤ u := div_nonneg (Real.rpow_nonneg hx0 _) hlog.le
 have hB1 : 1 ≤ 1 + u := by linarith
 have hBpos : 0 < 1 + u := lt_of_lt_of_le (by norm_num) hB1
 have hlogB : log (1 + u) ≤ u := by
  linarith [Real.log_le_sub_one_of_pos hBpos]
 have hxm : x ^ (d - 1) ≤ x ^ d :=
  Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
 have hnum0 : 0 ≤ d * x ^ (d - 1) / log D :=
  div_nonneg (mul_nonneg hd (Real.rpow_nonneg hx0 _)) hlog.le
 have hdiv : (d * x ^ (d - 1) / log D) / (1 + u) ≤
   d * x ^ (d - 1) / log D := div_le_self hnum0 hB1
 have ht0 : 0 ≤ t := zero_le_one.trans ht
 have hσ0 : 0 ≤ σ := ht0.trans htσ
 have hterm1 : (t * (d * x ^ (d - 1) / log D)) / (1 + u) ≤
   σ * (d * x ^ d / log D) := by
  rw [show (t * (d * x ^ (d - 1) / log D)) / (1 + u) =
   t * ((d * x ^ (d - 1) / log D) / (1 + u)) by ring]
  calc
   t * ((d * x ^ (d - 1) / log D) / (1 + u)) ≤
     t * (d * x ^ (d - 1) / log D) :=
    mul_le_mul_of_nonneg_left hdiv ht0
   _ ≤ t * (d * x ^ d / log D) := by
    gcongr
   _ ≤ σ * (d * x ^ d / log D) := by
    gcongr
 have hxσ : x ≤ σ + 1 := by dsimp [x]; linarith
 have hxpow : x ^ d ≤ (σ + 1) ^ d :=
  Real.rpow_le_rpow hx0 hxσ hd
 dsimp [perturbationSlope, x, u] at *
 calc
  log (1 + (t + ε) ^ d / log D) +
    t * (d * (t + ε) ^ (d - 1) / log D) /
     (1 + (t + ε) ^ d / log D) ≤
    (t + ε) ^ d / log D +
     σ * (d * (t + ε) ^ d / log D) := add_le_add hlogB hterm1
  _ = (1 + σ * d) * (t + ε) ^ d / log D := by ring
  _ ≤ (1 + σ * d) * (σ + 1) ^ d / log D := by
   gcongr
lemma hasDerivAt_perturbation
  {D d ε t : ℝ} (hlog : 0 < log D) (hte : 0 < t + ε) :
  HasDerivAt (perturbation D d ε)
   (perturbation D d ε t *
    (log (1 + (t + ε) ^ d / log D) +
     t * (d * (t + ε) ^ (d - 1) / log D) /
      (1 + (t + ε) ^ d / log D))) t := by
 let B : ℝ → ℝ := fun x => 1 + (x + ε) ^ d / log D
 have hpow0 := ((hasDerivAt_id t).add_const ε).rpow_const
  (p := d) (Or.inl (ne_of_gt hte))
 have hpow : HasDerivAt (fun x : ℝ => (x + ε) ^ d)
   (d * (t + ε) ^ (d - 1)) t := by
  convert hpow0 using 1 <;> simp only [id_eq]; ring
 have hB : HasDerivAt B (d * (t + ε) ^ (d - 1) / log D) t := by
  simpa [B] using hpow.div_const (log D) |>.const_add 1
 have hBpos : 0 < B t := by
  dsimp [B]
  have hu : 0 ≤ (t + ε) ^ d / log D :=
   div_nonneg (Real.rpow_nonneg hte.le _) hlog.le
  linarith
 have hout := hB.rpow (hasDerivAt_id t) hBpos
 have hout' : HasDerivAt (fun x => B x ^ x)
   ((d * (t + ε) ^ (d - 1) / log D) * t * B t ^ (t - 1) +
    B t ^ t * log (B t)) t := by
  simpa only [id_eq, one_mul] using hout
 have hfac := h2Sieve_rpow_deriv_factor (B := B t)
  (F := d * (t + ε) ^ (d - 1) / log D) (t := t) hBpos
 rw [show perturbation D d ε = fun x => B x ^ x by rfl]
 change HasDerivAt (fun x => B x ^ x)
  (B t ^ t * (log (B t) +
   t * (d * (t + ε) ^ (d - 1) / log D) / B t)) t
 rw [← hfac]
 exact hout'
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open MeasureTheory Set
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
noncomputable def claim14_5VProduct (S : BoundingSieve) (x : ℝ) : ℝ :=
 ∏ p ∈ S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < x),
  (1 - S.nu p)
noncomputable def claim14_5Scale
  (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
  (D d Δ σ K s : ℝ) : ℝ :=
 claim14_5VProduct S D * (exp (sqrt K) / (log D * σ)) *
  errorEnvelope H N D d s * (log D) ^ (-Δ)
def Claim14_5Regime (β D σ C1 K ΘK s : ℝ) : Prop :=
 β ≤ s ∧ (log D ≤ C1 * K ^ ΘK ∨ σ ≤ s)
noncomputable def qDClamp
  (H : Section13HatLayers) (sign : ErrorSign)
  (D d Δ τ t : ℝ) : ℝ :=
 qD H sign D d Δ (max τ t)
@[simp]
theorem qDClamp_eq_of_le
  (H : Section13HatLayers) (sign : ErrorSign) (D d Δ : ℝ)
  {τ t : ℝ} (hτt : τ ≤ t) :
  qDClamp H sign D d Δ τ t = qD H sign D d Δ t := by
 simp [qDClamp, max_eq_right hτt]
theorem one_div_mul_lambda_eq_errorEnvelope
  (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
  (1 / s) * lambda H (ErrorSign.ofDepth N) D d 0 s =
   errorEnvelope H N D d s := by
 simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
 norm_num [Real.rpow_one]
 field_simp [ne_of_gt hs]
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open MeasureTheory Set Finset
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
theorem odd_layer_weighted_eq_at_beta_add_one
  {β s : ℝ} {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n)
  (hs : 0 < s) (hsβ : s ≤ β + 1) :
  s * suzukiLayer 1 β n s =
   (β + 1) * suzukiLayer 1 β n (β + 1) := by
 obtain ⟨k, hk⟩ := hn
 have hkpos : 0 < k := by omega
 obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
 subst k
 subst n
 let m : ℕ := 2 * j + 1
 have hnform : 2 * (j + 1) + 1 = m + 2 := by dsimp [m]; omega
 rw [hnform]
 have hbpos : 0 < β + 1 := hs.trans_le hsβ
 have hlower_s : recursionLower β s (m + 2) = β + 1 := by
  unfold recursionLower sourceEpsilon
  have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
  rw [hmod]
  norm_num only [Nat.cast_one]
  rw [max_eq_right hsβ]
  apply min_eq_left
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  push_cast
  linarith
 have hlower_b : recursionLower β (β + 1) (m + 2) = β + 1 := by
  unfold recursionLower sourceEpsilon
  have hmod : (m + 2) % 2 = 1 := by dsimp [m]; omega
  rw [hmod]
  norm_num only [Nat.cast_one, max_self]
  apply min_eq_left
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  push_cast
  linarith
 calc
  s * suzukiLayer 1 β (m + 2) s =
    s ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) s := by norm_num
  _ = suzukiLayerNumerator 1 β (m + 2) s :=
   rpow_mul_suzukiLayer 1 β (m + 2) hs
  _ = suzukiLayerNumerator 1 β (m + 2) (β + 1) := by
   rw [suzukiLayerNumerator_succ_succ, suzukiLayerNumerator_succ_succ,
    hlower_s, hlower_b]
  _ = (β + 1) ^ (1 : ℝ) * suzukiLayer 1 β (m + 2) (β + 1) :=
   (rpow_mul_suzukiLayer 1 β (m + 2) hbpos).symm
  _ = (β + 1) * suzukiLayer 1 β (m + 2) (β + 1) := by norm_num
theorem finiteSourceLayer_caseII_identity
  {β s : ℝ} {N : ℕ} (hN : Odd N)
  (hs : 0 < s) (hsβ : s ≤ β + 1) :
  ((β + 1) / s) * finiteSourceLayer 1 β N (β + 1) +
    finiteSourceLayer 1 β 1 s = finiteSourceLayer 1 β N s := by
 classical
 have hN1 : 1 ≤ N := by rcases hN with ⟨k, rfl⟩; omega
 have hpar : N % 2 = 1 := Nat.odd_iff.mp hN
 have hrepr (x : ℝ) : finiteSourceLayer 1 β N x =
   ∑ n ∈ sourceParityIndices N, suzukiLayer 1 β n x := by
  unfold finiteSourceLayer sourceParityIndices
  rw [hpar]
  simp only [Finset.sum_filter]
 have hone_mem : 1 ∈ sourceParityIndices N := by
  simp [sourceParityIndices, hN1, hpar]
 rw [hrepr, hrepr, finiteSourceLayer_one_eq_suzukiLayer]
 have hsplit_s := Finset.sum_erase_add (sourceParityIndices N)
  (fun n => suzukiLayer 1 β n s) hone_mem
 have hsplit_b := Finset.sum_erase_add (sourceParityIndices N)
  (fun n => suzukiLayer 1 β n (β + 1)) hone_mem
 rw [← hsplit_s, ← hsplit_b]
 have hbase_b : suzukiLayer 1 β 1 (β + 1) = 0 := by
  apply suzukiLayer_eq_zero_of_le 1 β 1
  norm_num
 rw [hbase_b, add_zero]
 have hsum : s * (∑ x ∈ (sourceParityIndices N).erase 1, suzukiLayer 1 β x s) =
   (β + 1) * (∑ x ∈ (sourceParityIndices N).erase 1,
    suzukiLayer 1 β x (β + 1)) := by
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hnmem
  have hnidx := Finset.mem_of_mem_erase hnmem
  have hnrange : 1 ≤ n ∧ n ≤ N := by
   exact Finset.mem_Icc.mp (Finset.mem_filter.mp hnidx).1
  have hnpar : n % 2 = 1 := (Finset.mem_filter.mp hnidx).2.trans hpar
  have hnodd : Odd n := Nat.odd_iff.mpr hnpar
  have hnneq : n ≠ 1 := (Finset.mem_erase.mp hnmem).1
  exact odd_layer_weighted_eq_at_beta_add_one hnodd (by omega) hs hsβ
 have hsne : s ≠ 0 := ne_of_gt hs
 field_simp [hsne]
 nlinarith
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
theorem suzukiSupportedBelow_ceil_real
  (S : BoundingSieve) (y : ℝ) :
  suzukiSupportedBelow S ⌈y⌉₊ =
   S.prodPrimes.primeFactors.filter (fun p : ℕ => (p : ℝ) < y) := by
 ext p
 simp [suzukiSupportedBelow, Nat.lt_ceil]
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiSourceV_eq_recurrence_of_supported_cube
  (S : BoundingSieve) {n D z : ℕ} (hn : 2 ≤ n)
  (hcube : Odd n → ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
  suzukiSourceV S n D z =
   ∑ p ∈ suzukiSupportedBelow S z,
    S.nu p * suzukiSourceV S (n - 1) (D ⌈/⌉ p) p := by
 classical
 have hpred : 0 < n - 1 := by omega
 have hnrepr : n - 1 + 1 = n := by omega
 rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred]
 apply sum_subset
 ·
  intro p hp
  exact (mem_filter.mp hp).1
 ·
  intro p hpfull hpsource
  have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hpfull).1
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hpP
  have hp0 : 0 < p := hpprime.pos
  have hnotPred : ¬ (D ≤ p ^ ((n - 1 + 1) + 2) ∧
    (Odd (n - 1 + 1) → p ^ 3 < D)) := by
   intro hpreds
   apply hpsource
   exact mem_filter.mpr ⟨hpfull, hpreds⟩
  have hlowerFail : ¬ D ≤ p ^ (n + 2) := by
   intro hlower
   apply hnotPred
   refine ⟨?_, ?_⟩
   ·
    simpa [hnrepr] using hlower
   ·
    intro hnodd
    exact hcube (by simpa [hnrepr] using hnodd) p hpfull
  have hzero : suzukiSourceV S (n - 1) (D ⌈/⌉ p) p = 0 := by
   apply suzukiSourceV_inner_eq_zero_of_outer_lower_fails S (by omega) hp0
   simpa [show n - 1 + 3 = n + 2 by omega] using hlowerFail
  rw [hzero, mul_zero]
theorem sourceParityIndices_odd_eq_insert_image_pred
  {N : ℕ} (hN : Odd N) :
  sourceParityIndices N =
   insert 1 ((sourceParityIndices (N - 1)).image (fun m => m + 1)) := by
 classical
 ext n
 simp only [sourceParityIndices, mem_filter, mem_Icc, mem_insert, mem_image]
 have hN1 : 1 ≤ N := by
  obtain ⟨k, rfl⟩ := hN
  omega
 constructor
 ·
  rintro ⟨⟨hn1, hnN⟩, hpar⟩
  by_cases hn : n = 1
  ·
   exact Or.inl hn
  ·
   right
   refine ⟨n - 1, ?_, by omega⟩
   constructor
   ·
    constructor <;> omega
   ·
    have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
 ·
  rintro (rfl | ⟨m, ⟨⟨hm1, hmN⟩, hmpar⟩, rfl⟩)
  ·
   exact ⟨⟨le_rfl, hN1⟩, by simpa using (Nat.odd_iff.mp hN).symm⟩
  ·
   constructor
   ·
    constructor <;> omega
   ·
    have hNodd : N % 2 = 1 := Nat.odd_iff.mp hN
    omega
theorem suzukiSourceParitySum_recurrence_of_odd_of_supported_cube
  (S : BoundingSieve) {N D z : ℕ} (hN : Odd N)
  (hcube : ∀ p ∈ suzukiSupportedBelow S z, p ^ 3 < D) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
   ∑ p ∈ suzukiSupportedBelow S z, S.nu p *
    (∑ m ∈ sourceParityIndices (N - 1),
     suzukiSourceV S m (D ⌈/⌉ p) p) := by
 classical
 rw [sourceParityIndices_odd_eq_insert_image_pred hN, sum_insert]
 ·
  have hbase : suzukiSourceV S 1 D z = 0 := by
   rw [suzukiSourceV_one]
   apply sum_eq_zero
   intro p hp
   have hpfull : p ∈ suzukiSupportedBelow S z := (mem_filter.mp hp).1
   exact False.elim ((Nat.not_lt_of_ge (mem_filter.mp hp).2) (hcube p hpfull))
  rw [hbase, zero_add]
  rw [sum_image]
  ·
   apply Eq.trans (sum_congr rfl (fun n hn =>
    suzukiSourceV_eq_recurrence_of_supported_cube S (by
     simp only [sourceParityIndices, mem_filter, mem_Icc] at hn
     omega) (fun _ p hp => hcube p hp)))
   rw [sum_comm]
   simp_rw [mul_sum, Nat.add_sub_cancel]
  ·
   intro a ha b hb hab
   exact Nat.add_right_cancel hab
 ·
  simp only [mem_image]
  rintro ⟨m, hm, h⟩
  simp only [sourceParityIndices, mem_filter, mem_Icc] at hm
  omega
noncomputable def caseITau (D s : ℝ) : ℝ :=
 max s (1 - log 2 / log D)⁻¹
end
end
section
open scoped Classical
open Finset
namespace SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiLemma144KappaOne
noncomputable def sigmaOneCarrier
  (support : Finset ℕ) (D : ℕ) (σ τ : ℝ) : Finset ℕ :=
 support.filter fun p =>
  (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) ∧ (p : ℝ) < (D : ℝ) ^ (1 / τ)
noncomputable def inheritedCoordinate (D p : ℕ) : ℝ :=
 log (D : ℝ) / log (p : ℝ) - 1
noncomputable def recursiveCoordinate (D p : ℕ) : ℝ :=
 log ((D ⌈/⌉ p : ℕ) : ℝ) / log (p : ℝ)
lemma inheritedCoordinate_eq_log_div (D p : ℕ) (hD : 0 < D) (hp : 2 ≤ p) :
  inheritedCoordinate D p = log ((D : ℝ) / p) / log p := by
 have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
 have hlogp : log (p : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hp1)
 rw [inheritedCoordinate, Real.log_div (Nat.cast_ne_zero.mpr (ne_of_gt hD))
  (Nat.cast_ne_zero.mpr (by omega))]
 field_simp [hlogp]
theorem coordinate_bounds {D p : ℕ} (hp : 2 ≤ p) (hDp : 2 * p ≤ D) :
  inheritedCoordinate D p ≤ recursiveCoordinate D p ∧
   recursiveCoordinate D p ≤ inheritedCoordinate D p +
    log (3 / 2 : ℝ) / log (p : ℝ) := by
 have hp0 : 0 < p := by omega
 have hD0 : 0 < D := by omega
 have hpR : (0 : ℝ) < (p : ℝ) := by positivity
 have hlogp : 0 < log (p : ℝ) := Real.log_pos (by
  exact_mod_cast (show 1 < p by omega))
 have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
 have hlowerNat := hmul.1
 have hupperNat := hmul.2
 have hlowerR : (D : ℝ) / p ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
  rw [div_le_iff₀ hpR]
  exact_mod_cast hlowerNat
 have hDdivpos : (0 : ℝ) < (D : ℝ) / p := div_pos (by positivity) hpR
 have hqpos : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) :=
  hDdivpos.trans_le hlowerR
 have hloglower : log ((D : ℝ) / p) ≤ log ((D ⌈/⌉ p : ℕ) : ℝ) :=
  Real.strictMonoOn_log.monotoneOn hDdivpos hqpos hlowerR
 have hupperProdR : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (3 / 2 : ℝ) * D := by
  have hraw : (((D ⌈/⌉ p : ℕ) : ℝ) * p) ≤ (D : ℝ) + p := by
   have : (D ⌈/⌉ p) * p ≤ D + p := hupperNat.trans (Nat.sub_le _ _)
   exact_mod_cast this
  have hhalf : (2 : ℝ) * p ≤ D := by exact_mod_cast hDp
  linarith
 have hupperR : (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * ((D : ℝ) / p) := by
  calc
   (((D ⌈/⌉ p : ℕ) : ℝ)) ≤ ((3 / 2 : ℝ) * D) / p :=
    (le_div_iff₀ hpR).2 hupperProdR
   _ = (3 / 2 : ℝ) * ((D : ℝ) / p) := by ring
 have hthreepos : (0 : ℝ) < 3 / 2 := by norm_num
 have hrhspos : 0 < (3 / 2 : ℝ) * ((D : ℝ) / p) := mul_pos hthreepos hDdivpos
 have hlogupper : log ((D ⌈/⌉ p : ℕ) : ℝ) ≤
   log ((3 / 2 : ℝ) * ((D : ℝ) / p)) :=
  Real.strictMonoOn_log.monotoneOn hqpos hrhspos hupperR
 rw [inheritedCoordinate_eq_log_div D p hD0 hp]
 constructor
 ·
  exact (div_le_div_iff_of_pos_right hlogp).2 hloglower
 ·
  rw [Real.log_mul (ne_of_gt hthreepos) (ne_of_gt hDdivpos)] at hlogupper
  calc
   log ((D ⌈/⌉ p : ℕ) : ℝ) / log (p : ℝ) ≤
     (log (3 / 2 : ℝ) + log ((D : ℝ) / p)) / log p :=
    (div_le_div_iff_of_pos_right hlogp).2 hlogupper
   _ = log ((D : ℝ) / p) / log p +
     log (3 / 2 : ℝ) / log p := by ring
theorem finiteSourceLayer_recursive_le_inherited
  {β : ℝ} (hβ : 1 < β) (N D p : ℕ) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
  (hx : inheritedCoordinate D p ∈ KappaOneModel.parityDomain β N)
  (hy : recursiveCoordinate D p ∈ KappaOneModel.parityDomain β N) :
  finiteSourceLayer 1 β N (recursiveCoordinate D p) ≤
   finiteSourceLayer 1 β N (inheritedCoordinate D p) := by
 exact finiteSourceLayer_antitoneOn_parityDomain hβ N hx hy (coordinate_bounds hp hDp).1
theorem errorEnvelope_antitone_cutoff
  (H : Section13HatLayers) (n : ℕ) {X Y d s : ℝ}
  (hX : 1 < X) (hXY : X ≤ Y) (hs : 0 ≤ s)
  (hT : 0 ≤ H.T (ErrorSign.ofDepth n) s) :
  errorEnvelope H n Y d s ≤ errorEnvelope H n X d s := by
 have hY : 1 < Y := hX.trans_le hXY
 have hlogX : 0 < log X := Real.log_pos hX
 have hlogY : 0 < log Y := Real.log_pos hY
 have hlogXY : log X ≤ log Y :=
  Real.strictMonoOn_log.monotoneOn (zero_lt_one.trans hX)
   (zero_lt_one.trans hY) hXY
 have hsd : 0 ≤ s ^ d := Real.rpow_nonneg hs _
 have hquot : s ^ d / log Y ≤ s ^ d / log X :=
  div_le_div_of_nonneg_left hsd hlogX hlogXY
 have hbase : 1 + s ^ d / log Y ≤ 1 + s ^ d / log X := by
  linarith
 have hbaseY : 0 ≤ 1 + s ^ d / log Y := by
  have : 0 ≤ s ^ d / log Y := div_nonneg hsd hlogY.le
  linarith
 have hpow := Real.rpow_le_rpow hbaseY hbase hs
 have hspow : 0 ≤ s ^ (H.kappaHat - 1 + 1) := Real.rpow_nonneg hs _
 unfold errorEnvelope
 exact mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_right hpow hspow) hT
def NaturalCeilPointwiseInductionContract
  (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
  (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
  (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
 ∀ p ∈ sigmaOneCarrier support D σ τ,
  T (N - 1) (D ⌈/⌉ p) p ≤
   V p *
    (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
     C * exp (sqrt K) *
      E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
       (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))
def PointwiseInductionContract
  (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
  (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
  (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ) : Prop :=
 ∀ p ∈ sigmaOneCarrier support D σ τ,
  T (N - 1) (D ⌈/⌉ p) p ≤
   V p *
    (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
     C * exp (sqrt K) *
      E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
       (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))
theorem naturalCeilContract_to_sourceCoordinate
  (support : Finset ℕ) (T : ℕ → ℕ → ℕ → ℝ)
  (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
  (β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
  (hV : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ V p)
  (hC : 0 ≤ C)
  (hlog : ∀ p ∈ sigmaOneCarrier support D σ τ,
   0 ≤ log ((D ⌈/⌉ p : ℕ) : ℝ))
  (hSource : ∀ p ∈ sigmaOneCarrier support D σ τ,
   finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p))
  (hError : ∀ p ∈ sigmaOneCarrier support D σ τ,
   E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) ≤
    E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p))
  (hIH : NaturalCeilPointwiseInductionContract support T V E β C K Δ N D σ τ) :
  PointwiseInductionContract support T V E β C K Δ N D σ τ := by
 intro p hp
 calc
  T (N - 1) (D ⌈/⌉ p) p ≤
    V p *
     (finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) +
      C * exp (sqrt K) *
       E (N - 1) (D ⌈/⌉ p) (recursiveCoordinate D p) *
        (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := hIH p hp
  _ ≤ V p *
     (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
      C * exp (sqrt K) *
       E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
        (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)) := by
   apply mul_le_mul_of_nonneg_left _ (hV p hp)
   apply add_le_add (hSource p hp)
   apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (hlog p hp) _)
   exact mul_le_mul_of_nonneg_left (hError p hp)
    (mul_nonneg hC (Real.exp_nonneg _))
noncomputable def sigmaOne
  (support : Finset ℕ) (omega : ℕ → ℝ) (T : ℕ → ℕ → ℕ → ℝ)
  (N D : ℕ) (σ τ : ℝ) : ℝ :=
 ∑ p ∈ sigmaOneCarrier support D σ τ,
  omega p * T (N - 1) (D ⌈/⌉ p) p
noncomputable def sigmaEleven
  (support : Finset ℕ) (omega V : ℕ → ℝ) (Vz β : ℝ)
  (N D : ℕ) (σ τ : ℝ) : ℝ :=
 Vz * ∑ p ∈ sigmaOneCarrier support D σ τ,
  omega p * V p / Vz *
   finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)
noncomputable def sigmaTwelve
  (support : Finset ℕ) (omega V : ℕ → ℝ)
  (E : ℕ → ℕ → ℝ → ℝ) (Vz C K Δ : ℝ)
  (N D : ℕ) (σ τ : ℝ) : ℝ :=
 C * exp (sqrt K) * Vz *
  ∑ p ∈ sigmaOneCarrier support D σ τ,
   omega p * V p / Vz *
    E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
     (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ)
theorem equation14_10_finset_assembly
  (support : Finset ℕ) (omega V : ℕ → ℝ)
  (T : ℕ → ℕ → ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
  (Vz β C K Δ : ℝ) (N D : ℕ) (σ τ : ℝ)
  (hVz : Vz ≠ 0)
  (homega : ∀ p ∈ sigmaOneCarrier support D σ τ, 0 ≤ omega p)
  (hIH : PointwiseInductionContract support T V E β C K Δ N D σ τ) :
  sigmaOne support omega T N D σ τ ≤
   sigmaEleven support omega V Vz β N D σ τ +
    sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
 unfold sigmaOne sigmaEleven sigmaTwelve
 calc
  (∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p * T (N - 1) (D ⌈/⌉ p) p) ≤
   ∑ p ∈ sigmaOneCarrier support D σ τ,
    omega p *
     (V p *
      (finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) +
       C * exp (sqrt K) *
        E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
         (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ))) := by
   apply Finset.sum_le_sum
   intro p hp
   exact mul_le_mul_of_nonneg_left (hIH p hp) (homega p hp)
  _ = Vz *
     (∑ p ∈ sigmaOneCarrier support D σ τ,
      omega p * V p / Vz *
       finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p)) +
    C * exp (sqrt K) * Vz *
     ∑ p ∈ sigmaOneCarrier support D σ τ,
      omega p * V p / Vz *
       E (N - 1) (D ⌈/⌉ p) (inheritedCoordinate D p) *
        (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) := by
   simp only [Finset.mul_sum]
   rw [← Finset.sum_add_distrib]
   apply Finset.sum_congr rfl
   intro p hp
   field_simp
end SuzukiLemma144Equation1410
end SwitchingPrinciple
end
section
open Set
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiLemma144Equation1410
theorem errorEnvelope_eq_lambda_div
  (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
  errorEnvelope H N D d s =
   lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
 simp only [lambda, errorEnvelope, Section13HatLayers.kappaHat]
 norm_num [Real.rpow_one]
 field_simp [ne_of_gt hs]
theorem errorEnvelope_antitoneOn_of_claim14_6
  {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
  (hH : Section13HatContract H β) (hD : 1 < D)
  (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
  AntitoneOn (errorEnvelope H N D d)
   (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
 let sign := ErrorSign.ofDepth N
 have heps : 0 ≤ sign.epsilon := by
  cases sign <;> simp [ErrorSign.epsilon]
 have hleft : 0 < H.betaHat + sign.epsilon := by
  rw [hH.betaHat_eq]
  linarith [hH.beta_gt_one]
 intro x hx y hy hxy
 have hx0 : 0 < x := hleft.trans_le hx.1
 have hy0 : 0 < y := hleft.trans_le hy.1
 have hlam : lambda H sign D d 0 y ≤ lambda H sign D d 0 x :=
  hi sign 0 (Or.inl rfl) hx hy hxy
 have hlamx0 : 0 ≤ lambda H sign D d 0 x :=
  lambda_nonneg H sign hD (by norm_num) hx0.le
   (hH.positive sign x hx0).le
 change errorEnvelope H N D d y ≤ errorEnvelope H N D d x
 rw [errorEnvelope_eq_lambda_div H hy0, errorEnvelope_eq_lambda_div H hx0]
 exact (div_le_div_of_nonneg_right hlam hy0.le).trans
  (div_le_div_of_nonneg_left hlamx0 hx0 hxy)
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseITau_eq_s_of_beta_le
  {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s)
  (hDcorr : 1 / β ≤ 1 - log 2 / log D) :
  caseITau D s = s := by
 have hβ0 : 0 < β := zero_lt_one.trans hβ
 have hden : 0 < 1 - log 2 / log D :=
  (div_pos (by norm_num) hβ0).trans_le hDcorr
 rw [caseITau, max_eq_left]
 exact ((inv_le_comm₀ hden hβ0).2 (by simpa [one_div] using hDcorr)).trans hβs
theorem caseITau_eq_s_of_log_threshold
  {β D s : ℝ} (hβ : 1 < β) (hβs : β ≤ s) (hD : 1 < D)
  (hDlarge : β * log 2 ≤ (β - 1) * log D) :
  caseITau D s = s := by
 have hβ0 : 0 < β := zero_lt_one.trans hβ
 have hlogD : 0 < log D := Real.log_pos hD
 have hlog2 : log 2 ≤ ((β - 1) * log D) / β := by
  rw [le_div_iff₀ hβ0]
  simpa [mul_comm] using hDlarge
 have hratio : log 2 / log D ≤ (β - 1) / β := by
  rw [div_le_iff₀ hlogD]
  calc
   log 2 ≤ ((β - 1) * log D) / β := hlog2
   _ = ((β - 1) / β) * log D := by ring
 apply caseITau_eq_s_of_beta_le hβ hβs
 have hid : (β - 1) / β = 1 - 1 / β := by
  field_simp [ne_of_gt hβ0]
 rw [hid] at hratio
 linarith
theorem claim14_5_sigma_endpoint_regime
  {β D σ C1 K ΘK : ℝ} (hβσ : β ≤ σ) :
  Claim14_5Regime β D σ C1 K ΘK σ :=
 ⟨hβσ, Or.inr le_rfl⟩
end
end
section
open scoped Classical
open Finset
namespace SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
theorem sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
  (S : BoundingSieve) (β σ τ w v : ℝ) (N D znat : ℕ)
  (hw : w = (D : ℝ) ^ (1 / σ))
  (hv : v = (D : ℝ) ^ (1 / τ))
  (hvz : v ≤ (znat : ℝ)) :
  sigmaEleven (suzukiSupportedBelow S znat) S.nu
    (fun p => suzukiVProduct S p) (suzukiVProduct S znat)
    β N D σ τ =
   suzukiVProduct S znat *
    suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (znat : ℝ)
     (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
 classical
 have hcarrier :
   sigmaOneCarrier (suzukiSupportedBelow S znat) D σ τ =
    S.prodPrimes.primeFactors.filter
     (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
  ext p
  simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
  rw [← hw, ← hv]
  constructor
  ·
   rintro ⟨⟨hpS, _hpz⟩, hpw, hpv⟩
   exact ⟨hpS, hpw, hpv⟩
  ·
   rintro ⟨hpS, hpw, hpv⟩
   have hpzR : (p : ℝ) < (znat : ℝ) := hpv.trans_le hvz
   have hpz : p < znat := by exact_mod_cast hpzR
   exact ⟨⟨hpS, hpz⟩, hpw, hpv⟩
 unfold sigmaEleven suzukiLemmaEightSevenPrimeSum
 rw [hcarrier]
 congr 1
 apply Finset.sum_congr rfl
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 have hpz : (p : ℝ) < (znat : ℝ) := hp'.2.2.trans_le hvz
 have hprod :
   suzukiVProduct S znat * suzukiLocalRatio S (p : ℝ) (znat : ℝ) =
    suzukiVProduct S p := by
  rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]
  unfold sourceDiscreteEuler suzukiVProduct suzukiSupportedBelow
  congr 1
  ext q
  simp
 have hratio :
   suzukiVProduct S p / suzukiVProduct S znat =
    suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
  have hzpos : 0 < suzukiVProduct S znat := sieveDepthVolume_pos S znat
  apply (div_eq_iff (ne_of_gt hzpos)).2
  simpa [mul_comm] using hprod.symm
 have hsuffix :
   (∏ q ∈ S.prodPrimes.primeFactors.filter
     (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (znat : ℝ)),
    (1 - S.nu q)⁻¹) =
    suzukiLocalRatio S (p : ℝ) (znat : ℝ) := by
  unfold suzukiLocalRatio
  congr 2
  ext q
  simp
 simp only
 rw [mul_div_assoc, hratio, hsuffix]
 rfl
end SuzukiLemma144Equation1410
end SwitchingPrinciple
end
section
namespace SuzukiFiniteContinuousLayers
open Set
noncomputable section
private theorem suzukiParityDomainOne_upperClosed {β : ℝ} {N : ℕ} :
  ∀ {x y : ℝ}, x ∈ suzukiParityDomainOne β N → x ≤ y →
   y ∈ suzukiParityDomainOne β N := by
 intro x y hx hxy
 by_cases hpar : N % 2 = 1
 ·
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar] at hx ⊢
  exact hx.trans_le hxy
 ·
  have hzero : N % 2 = 0 := by omega
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain, hzero] at hx ⊢
  exact hx.trans hxy
noncomputable def finiteSourceLayerOneClamp
  (β : ℝ) (N : ℕ) (s : ℝ) (t : ℝ) : ℝ :=
 finiteSourceLayer 1 β N (max s t)
@[simp]
theorem finiteSourceLayerOneClamp_eq_of_le
  (β : ℝ) (N : ℕ) {s t : ℝ} (hst : s ≤ t) :
  finiteSourceLayerOneClamp β N s t = finiteSourceLayer 1 β N t := by
 simp [finiteSourceLayerOneClamp, max_eq_right hst]
theorem finiteSourceLayerOneClamp_continuous
  {β s : ℝ} (hβ : 1 < β) (N : ℕ)
  (hsdom : s ∈ suzukiParityDomainOne β N) :
  Continuous (finiteSourceLayerOneClamp β N s) := by
 unfold finiteSourceLayerOneClamp
 apply (finiteSourceLayer_continuousOn_parityDomain hβ N).comp_continuous
  (continuous_const.max continuous_id)
 intro t
 exact suzukiParityDomainOne_upperClosed hsdom (le_max_left s t)
end
end SuzukiFiniteContinuousLayers
namespace SwitchingPrinciple
open MeasureTheory intervalIntegral
open SuzukiFiniteContinuousLayers
end SwitchingPrinciple
end
section
open scoped Classical
open MeasureTheory Set
namespace SwitchingPrinciple
open SuzukiFiniteContinuousLayers
noncomputable def finiteSourceLayerShiftClamp
  (β : ℝ) (M : ℕ) (τ : ℝ) (t : ℝ) : ℝ :=
 finiteSourceLayerOneClamp β M (τ - 1) (t - 1)
@[simp]
theorem finiteSourceLayerShiftClamp_eq_of_le
  (β : ℝ) (M : ℕ) {τ t : ℝ} (hτt : τ ≤ t) :
  finiteSourceLayerShiftClamp β M τ t = finiteSourceLayer 1 β M (t - 1) := by
 unfold finiteSourceLayerShiftClamp
 rw [finiteSourceLayerOneClamp_eq_of_le β M (by linarith)]
private theorem shifted_parityDomain_mono
  {β x y : ℝ} {M : ℕ}
  (hx : x - 1 ∈ suzukiParityDomainOne β M) (hxy : x ≤ y) :
  y - 1 ∈ suzukiParityDomainOne β M := by
 by_cases hpar : M % 2 = 1
 ·
  simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
   if_true, Set.mem_Ioi] at hx ⊢
  linarith
 ·
  simp only [suzukiParityDomainOne, KappaOneModel.parityDomain, hpar,
   if_false, Set.mem_Ici] at hx ⊢
  linarith
theorem finiteSourceLayerShiftClamp_lemmaEightSeven_conditions
  {β τ σ : ℝ} (hβ : 1 < β) (M : ℕ)
  (hτdom : τ - 1 ∈ suzukiParityDomainOne β M) (_hτσ : τ ≤ σ) :
  Continuous (finiteSourceLayerShiftClamp β M τ) ∧
   (∀ t ∈ Set.Icc τ σ, 0 ≤ finiteSourceLayerShiftClamp β M τ t) ∧
   AntitoneOn (fun t => finiteSourceLayerShiftClamp β M τ t * t)
    (Set.Icc τ σ) := by
 have hcont0 := finiteSourceLayerOneClamp_continuous hβ M hτdom
 have hcont : Continuous (finiteSourceLayerShiftClamp β M τ) := by
  unfold finiteSourceLayerShiftClamp
  exact hcont0.comp (continuous_id.sub continuous_const)
 refine ⟨hcont, ?_, ?_⟩
 ·
  intro t ht
  rw [finiteSourceLayerShiftClamp_eq_of_le β M ht.1]
  exact finiteSourceLayer_nonneg_on_parityDomain hβ M
   (shifted_parityDomain_mono hτdom ht.1)
 ·
  intro x hx y hy hxy
  change finiteSourceLayerShiftClamp β M τ y * y ≤
   finiteSourceLayerShiftClamp β M τ x * x
  rw [finiteSourceLayerShiftClamp_eq_of_le β M hx.1,
   finiteSourceLayerShiftClamp_eq_of_le β M hy.1]
  have hxdom := shifted_parityDomain_mono hτdom hx.1
  have hydom := shifted_parityDomain_mono hτdom hy.1
  have hw := finiteSourceLayer_weighted_antitoneOn_parityDomain hβ M
   hxdom hydom (by linarith : x - 1 ≤ y - 1)
  have hu := finiteSourceLayer_antitoneOn_parityDomain hβ M
   hxdom hydom (by linarith : x - 1 ≤ y - 1)
  nlinarith
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem suzukiLemmaEightSeven_finiteSourceLayer_shift
  {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
  (hβ : 1 < β)
  (hτdom : τ - 1 ∈ suzukiParityDomainOne β (N - 1))
  (hτσ : τ ≤ σ)
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiLemmaEightSevenPrimeSum S D w v z
    (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
   (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
    (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
     log w) * (τ / s) := by
 let H : ℝ → ℝ := finiteSourceLayerShiftClamp β (N - 1) τ
 obtain ⟨hcont, hnonneg, hanti⟩ :=
  finiteSourceLayerShiftClamp_lemmaEightSeven_conditions hβ (N - 1) hτdom hτσ
 have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
  hz hv hw hcont hnonneg hanti hK hlocal
 have hτpos : 0 < τ := by
  have hprevpos : 0 < τ - 1 :=
   KappaOneModel.closedDomain_pos hβ
    (KappaOneModel.parityDomain_subset_closedDomain β (N - 1) hτdom)
  linarith
 have hcoord : ∀ x ∈ Set.Icc w v,
   log D / log x ∈ Set.Icc τ σ := by
  intro x hx
  exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
 have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
   suzukiLemmaEightSevenPrimeSum S D w v z
    (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
  rw [show H (log D / log p) =
    finiteSourceLayer 1 β (N - 1) (log D / log p - 1) by
   exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1]
 have hint : (∫ t in τ..σ, H t) =
   ∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1) := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hτσ]
  intro t ht
  exact finiteSourceLayerShiftClamp_eq_of_le β (N - 1) ht.1
 rw [hprime, hint,
  finiteSourceLayerShiftClamp_eq_of_le β (N - 1) le_rfl] at h87
 exact h87
end
def finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
 (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)
noncomputable def finiteSourceRecursionIntegrand
  (β : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
 ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β (n - 1) (t - 1)
theorem finiteSourceRecursionIntegrand_eq
  (β : ℝ) (N : ℕ) (t : ℝ) :
  finiteSourceRecursionIntegrand β N t =
   finiteSourceLayer 1 β (N - 1) (t - 1) := by
 classical
 unfold finiteSourceRecursionIntegrand finiteSourceRecursionIndices
  finiteSourceLayer
 rw [← Finset.sum_filter]
 symm
 apply Finset.sum_bij (fun m _ => m + 1)
 ·
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  constructor
  ·
   omega
  ·
   omega
 ·
  intro a ha b hb hab
  omega
 ·
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  refine ⟨n - 1, ?_, ?_⟩
  ·
   constructor <;> omega
  ·
   omega
 ·
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  congr 1
theorem integral_finiteSourceLayer_shift_eq_recursionIntegrand
  (β : ℝ) (N : ℕ) (τ σ : ℝ) :
  (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) =
   ∫ t in τ..σ, finiteSourceRecursionIntegrand β N t := by
 apply intervalIntegral.integral_congr
 intro t _
 exact (finiteSourceRecursionIntegrand_eq β N t).symm
theorem suzukiLayerNumerator_eq_sourceRecursion_of_two_le
  (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
  suzukiLayerNumerator 1 β n s =
   ∫ t in recursionLower β s n..(β + n),
    suzukiLayer 1 β (n - 1) (t - 1) := by
 exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
  β s hn
private theorem one_step
  {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
  (hsdom : s ∈ KappaOneModel.parityDomain β n)
  (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1))
  (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
  (1 / s) * (∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
   suzukiLayer 1 β n s := by
 obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
 let f : ℝ → ℝ := fun t => suzukiLayer 1 β (k + 1) (t - 1)
 let a : ℝ := recursionLower β s (k + 2)
 let b : ℝ := β + (k + 2 : ℕ)
 have hspos : 0 < s := KappaOneModel.closedDomain_pos hβ
  (KappaOneModel.parityDomain_subset_closedDomain β (k + 2) hsdom)
 have hpred : k + 2 - 1 = k + 1 := by omega
 rw [hpred] at hτdom
 have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
  unfold KappaOneModel.parityDomain at hτdom
  by_cases hp : (k + 2) % 2 = 1
  ·
   have hprev : (k + 1) % 2 = 0 := by omega
   simp [hprev] at hτdom
   simp [KappaOneModel.eps, hp]
   linarith
  ·
   have hp0 : (k + 2) % 2 = 0 := by omega
   have hprev : (k + 1) % 2 = 1 := by omega
   simp [hprev] at hτdom
   simp [KappaOneModel.eps, hp0]
   linarith
 have hab : a ≤ b := by
  dsimp [a, b]
  exact (KappaOneModel.lower_mem β s (k + 2)).2
 have hthra : β + KappaOneModel.eps (k + 2) ≤ a := by
  dsimp [a]
  exact (KappaOneModel.lower_mem β s (k + 2)).1
 have haτ : a ≤ τ := by
  dsimp [a]
  calc
   recursionLower β s (k + 2) ≤ max s (β + KappaOneModel.eps (k + 2)) :=
    min_le_left _ _
   _ ≤ τ := max_le hsτ hthreshold
 have hmodelcont : ContinuousOn
   (fun t : ℝ => KappaOneModel.layer β (k + 1) (t - 1))
   (Set.Icc a (max b σ)) := by
  apply (KappaOneModel.regular hβ (k + 1)).continuous.comp
   (continuous_id.sub continuous_const).continuousOn
  intro t ht
  exact KappaOneModel.shifted_mem_previous (hthra.trans ht.1)
 have hfcont : ContinuousOn f (Set.Icc a (max b σ)) := by
  apply hmodelcont.congr
  intro t ht
  exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm
 have hfnonneg : ∀ t ∈ Set.Icc a (max b σ), 0 ≤ f t := by
  intro t ht
  rw [show f t = KappaOneModel.layer β (k + 1) (t - 1) by
   exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm]
  exact (KappaOneModel.regular hβ (k + 1)).nonneg _
   (KappaOneModel.shifted_mem_previous (hthra.trans ht.1))
 have hfullint : IntervalIntegrable f MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact hfcont.mono (Set.Icc_subset_Icc_right (le_max_left _ _))
 have hrhs_nonneg : 0 ≤ suzukiLayer 1 β (k + 2) s := by
  rw [← KappaOneModel.layer_eq_suzukiLayer]
  exact KappaOneModel.nonneg_on_parityDomain hβ (k + 2) s hsdom
 by_cases hτb : τ ≤ b
 ·
  have hmain : (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := by
   by_cases hσb : σ ≤ b
   ·
    apply intervalIntegral.integral_mono_interval haτ hτσ hσb
    ·
     filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
     apply hfnonneg t
     exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
    ·
     exact hfullint
   ·
    have hbσ : b ≤ σ := le_of_not_ge hσb
    have hτb_int : IntervalIntegrable f MeasureTheory.volume τ b := by
     apply ContinuousOn.intervalIntegrable
     rw [Set.uIcc_of_le hτb]
     exact hfcont.mono (by
      intro t ht
      exact ⟨haτ.trans ht.1, ht.2.trans (le_max_left _ _)⟩)
    have hbσ_int : IntervalIntegrable f MeasureTheory.volume b σ := by
     apply ContinuousOn.intervalIntegrable
     rw [Set.uIcc_of_le hbσ]
     exact hfcont.mono (by
      intro t ht
      exact ⟨hab.trans ht.1, ht.2.trans (le_max_right _ _)⟩)
    have hsuffix : (∫ t in b..σ, f t) = 0 := by
     calc
      (∫ t in b..σ, f t) = ∫ _t in b..σ, (0 : ℝ) := by
       apply intervalIntegral.integral_congr
       rw [Set.uIcc_of_le hbσ]
       intro t ht
       dsimp [f, b]
       apply suzukiLayer_eq_zero_of_le
       have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
       dsimp [b] at ht
       rw [hcast] at ht
       linarith [ht.1]
      _ = 0 := intervalIntegral.integral_zero
    rw [← intervalIntegral.integral_add_adjacent_intervals hτb_int hbσ_int,
     hsuffix, add_zero]
    apply intervalIntegral.integral_mono_interval haτ hτb le_rfl
    ·
     filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
     apply hfnonneg t
     exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
    ·
     exact hfullint
  have hraw : (∫ t in τ..σ, f t) ≤ suzukiLayerNumerator 1 β (k + 2) s := by
   calc
    (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := hmain
    _ = suzukiLayerNumerator 1 β (k + 2) s := by
     symm
     simpa [a, b, f] using
      suzukiLayerNumerator_eq_sourceRecursion_of_two_le β s (by omega : 2 ≤ k + 2)
  have hscale := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ 1 / s)
  rw [← rpow_mul_suzukiLayer 1 β (k + 2) hspos] at hscale
  simpa [f, one_div, hspos.ne'] using hscale
 ·
  have hbτ : b ≤ τ := le_of_not_ge hτb
  have hzero : (∫ t in τ..σ, f t) = 0 := by
   calc
    (∫ t in τ..σ, f t) = ∫ _t in τ..σ, (0 : ℝ) := by
     apply intervalIntegral.integral_congr
     rw [Set.uIcc_of_le hτσ]
     intro t ht
     dsimp [f, b] at hbτ ⊢
     apply suzukiLayer_eq_zero_of_le
     have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
     rw [hcast] at hbτ
     linarith [ht.1]
    _ = 0 := intervalIntegral.integral_zero
  rw [hpred]
  rw [show (∫ t in τ..σ, suzukiLayer 1 β (k + 1) (t - 1)) = 0 by
   simpa [f] using hzero, mul_zero]
  exact hrhs_nonneg
theorem parityDomain_upperClosed {β : ℝ} {m : ℕ} :
  ∀ {x y : ℝ}, x ∈ KappaOneModel.parityDomain β m → x ≤ y →
   y ∈ KappaOneModel.parityDomain β m := by
 intro x y hx hxy
 by_cases hpar : m % 2 = 1
 ·
  simp [KappaOneModel.parityDomain, hpar] at hx ⊢
  exact hx.trans_le hxy
 ·
  simp [KappaOneModel.parityDomain, hpar] at hx ⊢
  exact hx.trans hxy
theorem Sigma11FiniteLayerMajorization
  {β s τ σ : ℝ} {N : ℕ} (hβ : 1 < β)
  (hsdom : s ∈ KappaOneModel.parityDomain β N)
  (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
  (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
  (1 / s) *
    (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
   finiteSourceLayer 1 β N s := by
 classical
 rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
 unfold finiteSourceRecursionIntegrand
 have hint : ∀ n ∈ finiteSourceRecursionIndices N,
   IntervalIntegrable (fun t => suzukiLayer 1 β (n - 1) (t - 1))
    MeasureTheory.volume τ σ := by
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn'.1).2
  have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
  have hdom : τ - 1 ∈ KappaOneModel.parityDomain β (n - 1) := by
   simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hτσ]
  apply (suzukiLayer_one_continuousOn_parityDomain hβ (n - 1)).comp
   (continuous_id.sub continuous_const).continuousOn
  intro t ht
  have hm := parityDomain_upperClosed hdom (sub_le_sub_right ht.1 1)
  simpa using hm
 rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
 calc
  (∑ n ∈ finiteSourceRecursionIndices N,
    (1 / s) * ∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
    ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 β n s := by
   apply Finset.sum_le_sum
   intro n hn
   have hn' := Finset.mem_filter.mp hn
   have hnmem := Finset.mem_Icc.mp hn'.1
   have hnpar : n % 2 = N % 2 := hn'.2
   have hpredpar : (n - 1) % 2 = (N - 1) % 2 := by omega
   apply one_step hβ hnmem.1
   ·
    simpa [KappaOneModel.parityDomain, hnpar] using hsdom
   ·
    simpa [KappaOneModel.parityDomain, hpredpar] using hτdom
   ·
    exact hsτ
   ·
    exact hτσ
  _ ≤ finiteSourceLayer 1 β N s := by
   unfold finiteSourceRecursionIndices finiteSourceLayer
   rw [← Finset.sum_filter]
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
   ·
    intro n hn hnnot
    have hn' := Finset.mem_filter.mp hn
    have hndom : s ∈ KappaOneModel.parityDomain β n := by
     simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    exact KappaOneModel.nonneg_on_parityDomain hβ n s hndom
end SwitchingPrinciple
end
section
open scoped Classical
open MeasureTheory Set
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem sigma11_finiteSourceLayer_lemma8_7
  {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
  (hβ : 1 < β)
  (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
  (hτσ : τ ≤ σ)
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiLemmaEightSevenPrimeSum S D w v z
    (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
   (1 / s) * (∫ t in τ..σ, finiteSourceLayer 1 β (N - 1) (t - 1)) +
    (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
     log w) * (τ / s) := by
 exact suzukiLemmaEightSeven_finiteSourceLayer_shift
  hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal
end
theorem suzukiLemmaEightSevenPrimeSum_mono_on_middle
  (S : BoundingSieve) (D w v z : ℝ) (F G : ℝ → ℝ)
  (hFG : ∀ p ∈ S.prodPrimes.primeFactors,
   w ≤ (p : ℝ) → (p : ℝ) < v →
   F (log D / log p) ≤ G (log D / log p)) :
  suzukiLemmaEightSevenPrimeSum S D w v z F ≤
   suzukiLemmaEightSevenPrimeSum S D w v z G := by
 classical
 unfold suzukiLemmaEightSevenPrimeSum
 apply Finset.sum_le_sum
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
 have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp'.1).2.1
 have hnu : 0 ≤ S.nu p := (S.nu_pos_of_prime p hpprime hpdiv).le
 have hsuffix : 0 ≤ ∏ q ∈ S.prodPrimes.primeFactors.filter
   (fun q : ℕ => p ≤ q ∧ (q : ℝ) < z), (1 - S.nu q)⁻¹ := by
  apply Finset.prod_nonneg
  intro q hq
  have hq' := Finset.mem_filter.mp hq
  have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
  have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hq'.1).2.1
  exact inv_nonneg.mpr
   (sub_nonneg.mpr (S.nu_lt_one_of_prime q hqprime hqdiv).le)
 exact mul_le_mul_of_nonneg_left
  (hFG p hp'.1 hp'.2.1 hp'.2.2) (mul_nonneg hnu hsuffix)
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem sigma11_middle_le_finiteSourceLayer_add_endpoint
  {S : BoundingSieve} {D z v w s τ σ K β : ℝ} {N : ℕ}
  (hβ : 1 < β)
  (hsdom : s ∈ KappaOneModel.parityDomain β N)
  (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
  (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiLemmaEightSevenPrimeSum S D w v z
    (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) ≤
   finiteSourceLayer 1 β N s +
    (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
     log w) * (τ / s) := by
 have h87 := sigma11_finiteSourceLayer_lemma8_7
  hβ hτdom hτσ hD hz2 hv2 hw2 hwv hvz hz hv hw hK hlocal
 exact h87.trans (add_le_add
  (Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ) le_rfl)
end
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open Finset MeasureTheory Set
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiLemma144Equation1410
theorem naturalCeil_inherited_error_le_claim14_13
  (H : Section13HatLayers) {N D p : ℕ} {d Δ : ℝ}
  (hp : 2 ≤ p) (hDp : 2 * p ≤ D) (hΔ : 0 ≤ Δ)
  (hT : 0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
  (h1413 : Claim14_13PointwisePremise H N (D : ℝ) d Δ
   (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
  errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (inheritedCoordinate D p) *
    (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
   (log (D : ℝ)) ^ (-Δ) *
    qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
     (log (D : ℝ) / log (p : ℝ)) := by
 have hpR : (0 : ℝ) < (p : ℝ) := by positivity
 have hdiv2 : (2 : ℝ) ≤ (D : ℝ) / (p : ℝ) := by
  rw [le_div_iff₀ hpR]
  exact_mod_cast hDp
 have hceilLower : (D : ℝ) / (p : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
  rw [div_le_iff₀ hpR]
  exact_mod_cast (ceilDiv_mul_bounds (D := D) (p := p) (by omega : 0 < p)).1
 have hlogdiv : 0 ≤ log ((D : ℝ) / (p : ℝ)) :=
  (Real.log_pos (lt_of_lt_of_le (by norm_num) hdiv2)).le
 have hlogp : 0 < log (p : ℝ) := Real.log_pos (by
  exact_mod_cast (show 1 < p by omega))
 have hinherited_nonneg : 0 ≤ inheritedCoordinate D p := by
  rw [inheritedCoordinate_eq_log_div D p (by omega) hp]
  exact div_nonneg hlogdiv hlogp.le
 have hcutoff := errorEnvelope_antitone_cutoff H (N - 1) (d := d)
  (lt_of_lt_of_le (by norm_num) hdiv2) hceilLower hinherited_nonneg hT
 have hceil2 : (2 : ℝ) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := hdiv2.trans hceilLower
 have herror_nonneg := errorEnvelope_nonneg H (N - 1) (d := d)
  (lt_of_lt_of_le (by norm_num) hceil2) hinherited_nonneg hT
 have hdivFactor : 0 ≤ (log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
  Real.rpow_nonneg hlogdiv _
 have hfactor := ceilDiv_log_rpow_neg_le_div_log_rpow_neg hp hDp hΔ
 have hsourceCoord :
   log (D : ℝ) / log (p : ℝ) - 1 = inheritedCoordinate D p := rfl
 calc
  errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (inheritedCoordinate D p) *
    (log ((D ⌈/⌉ p : ℕ) : ℝ)) ^ (-Δ) ≤
   errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (inheritedCoordinate D p) *
    (log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
   mul_le_mul_of_nonneg_left hfactor herror_nonneg
  _ ≤ errorEnvelope H (N - 1) ((D : ℝ) / (p : ℝ)) d
     (inheritedCoordinate D p) *
    (log ((D : ℝ) / (p : ℝ))) ^ (-Δ) :=
   mul_le_mul_of_nonneg_right hcutoff hdivFactor
  _ ≤ (log (D : ℝ)) ^ (-Δ) *
    qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
     (log (D : ℝ) / log (p : ℝ)) := by
   rw [← hsourceCoord]
   exact h1413
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open Finset
namespace SwitchingPrinciple
namespace SuzukiLemma144Equation1410
theorem sigmaOneCarrier_filter_lt_eq
  (support : Finset ℕ) {D z : ℕ} {σ τ : ℝ}
  (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
  sigmaOneCarrier (support.filter fun p => p < z) D σ τ =
   sigmaOneCarrier support D σ τ := by
 ext p
 simp only [sigmaOneCarrier, Finset.mem_filter]
 constructor
 ·
  rintro ⟨⟨hp, _⟩, hlow, hupp⟩
  exact ⟨hp, hlow, hupp⟩
 ·
  rintro ⟨hp, hlow, hupp⟩
  refine ⟨⟨hp, ?_⟩, hlow, hupp⟩
  exact_mod_cast hupp.trans_le hvz
theorem sigmaTwelve_filter_lt_eq
  (support : Finset ℕ) (omega V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
  (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
  (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
  sigmaTwelve (support.filter fun p => p < z) omega V E
    Vz C K Δ N D σ τ =
   sigmaTwelve support omega V E Vz C K Δ N D σ τ := by
 unfold sigmaTwelve
 rw [sigmaOneCarrier_filter_lt_eq support hvz]
theorem sigmaTwelve_supportedBelow_eq_full
  (S : BoundingSieve) (V : ℕ → ℝ) (E : ℕ → ℕ → ℝ → ℝ)
  (Vz C K Δ : ℝ) (N D z : ℕ) (σ τ : ℝ)
  (hvz : (D : ℝ) ^ (1 / τ) ≤ (z : ℝ)) :
  sigmaTwelve (S.prodPrimes.primeFactors.filter fun p => p < z)
    S.nu V E Vz C K Δ N D σ τ =
   sigmaTwelve S.prodPrimes.primeFactors S.nu V E
    Vz C K Δ N D σ τ :=
 sigmaTwelve_filter_lt_eq S.prodPrimes.primeFactors S.nu V E
  Vz C K Δ N D z σ τ hvz
end SuzukiLemma144Equation1410
end SwitchingPrinciple
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseITau_eq_beta_add_one_of_log_threshold
  {β D : ℝ} (hβ : 1 < β) (hD : 1 < D)
  (hDlarge : β * log 2 ≤ (β - 1) * log D) :
  caseITau D (β + 1) = β + 1 :=
 caseITau_eq_s_of_log_threshold hβ (by linarith) hD hDlarge
end
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
theorem supported_cube_lt_of_eq_natCeil_cuberoot
  (S : BoundingSieve) {D y : ℕ} (hD : 0 < D)
  (hy : y = ⌈(D : ℝ) ^ (1 / 3 : ℝ)⌉₊) :
  ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D := by
 intro p hp
 have hpP : p ∈ S.prodPrimes.primeFactors := (mem_filter.mp hp).1
 have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hpP).pos
 have hroot0 : 0 < (D : ℝ) ^ (1 / 3 : ℝ) := by positivity
 have hplt : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
  (nat_lt_natCeil_iff_lt_real hroot0 hy).1 (mem_filter.mp hp).2
 have hr := Real.lt_rpow_inv_iff_of_pos
  (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
  (by positivity) (by positivity) (by norm_num)
 norm_num [one_div] at hr
 have hcubeR : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hplt
 exact_mod_cast hcubeR
end
end
section
open scoped Classical
open Finset
section
open SwitchingPrinciple
theorem suzukiSourceV_one_eq_zero_of_cube_lt_below
  (S : BoundingSieve) {D z : ℕ}
  (hCube : ∀ p < z, p ^ 3 < D) :
  suzukiSourceV S 1 D z = 0 := by
 rw [suzukiSourceV_one]
 apply Finset.sum_eq_zero
 intro p hp
 simp only [Finset.mem_filter] at hp
 rcases hp with ⟨hpSupport, hDp⟩
 have hpz : p < z := (Finset.mem_filter.mp hpSupport).2
 exact (not_lt_of_ge hDp (hCube p hpz)).elim
theorem suzukiSourceV_succ_eq_unrestricted_strict
  (S : BoundingSieve) {n D z : ℕ} (hn : 0 < n)
  (hOddCarrier : Odd (n + 1) → ∀ p < z, p ^ 3 < D) :
  suzukiSourceV S (n + 1) D z =
   ∑ p ∈ suzukiSupportedBelow S z,
    S.nu p * suzukiSourceV S n (D ⌈/⌉ p) p := by
 rw [suzukiSourceV_succ_of_pos S hn]
 apply Finset.sum_subset
 ·
  intro p hp
  simp only [suzukiSourceOuterCarrier, Finset.mem_filter] at hp
  simpa [suzukiSupportedBelow] using hp.1
 ·
  intro p hpSupport hpNotCarrier
  have hpSupport' :
    (p ∈ S.prodPrimes.primeFactors) ∧ p < z := by
   simpa [suzukiSupportedBelow] using hpSupport
  have hpz : p < z := hpSupport'.2
  have hpPrime : Nat.Prime p := by
   apply Nat.prime_of_mem_primeFactors
   exact hpSupport'.1
  have hp0 : 0 < p := hpPrime.pos
  have hUpper : Odd (n + 1) → p ^ 3 < D := by
   intro hodd
   exact hOddCarrier hodd p hpz
  have hLowerFails : ¬ D ≤ p ^ ((n + 1) + 2) := by
   intro hLower
   apply hpNotCarrier
   simp only [suzukiSourceOuterCarrier, Finset.mem_filter]
   exact ⟨⟨hpSupport'.1, hpz⟩, hLower, hUpper⟩
  have hpowD : p ^ (n + 3) < D := by
   have h := Nat.lt_of_not_ge hLowerFails
   convert h using 1
  have hDceil : D ≤ p * (D ⌈/⌉ p) :=
   (ceilDiv_le_iff_le_mul hp0).1 le_rfl
  have hpowCeil : p ^ (n + 2) ≤ D ⌈/⌉ p := by
   by_contra h
   have hlt : D ⌈/⌉ p < p ^ (n + 2) := Nat.lt_of_not_ge h
   have hmul : p * (D ⌈/⌉ p) < p * p ^ (n + 2) :=
    (Nat.mul_lt_mul_left hp0).2 hlt
   have hpowsucc : p * p ^ (n + 2) = p ^ (n + 3) := by
    calc
     p * p ^ (n + 2) = p ^ (n + 2) * p := Nat.mul_comm _ _
     _ = p ^ ((n + 2) + 1) := (pow_succ _ _).symm
     _ = p ^ (n + 3) := by congr 1
   rw [hpowsucc] at hmul
   omega
  rw [suzukiSourceV_eq_zero_of_pow_le_allDepth S n (D ⌈/⌉ p) p hpowCeil, mul_zero]
theorem suzukiActualT_caseI_recurrence_strict
  (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
  (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D) :
  suzukiActualT S N D z =
   ∑ p ∈ suzukiSupportedBelow S z,
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
 induction N using Nat.twoStepInduction with
 | zero => omega
 | one => omega
 | more n ih ih1 =>
   cases n with
   | zero =>
     have hv := suzukiSourceV_succ_eq_unrestricted_strict
      (S := S) (n := 1) (D := D) (z := z) (by omega)
      (by simp)
     simpa [suzukiActualT] using hv
   | succ n =>
     cases n with
     | zero =>
       have hCube : ∀ p < z, p ^ 3 < D :=
        hOddCarrier (by norm_num)
       have hv1 := suzukiSourceV_one_eq_zero_of_cube_lt_below S hCube
       have hv3 := suzukiSourceV_succ_eq_unrestricted_strict
        (S := S) (n := 2) (D := D) (z := z) (by omega)
        (by intro _; exact hCube)
       simpa [suzukiActualT, hv1] using hv3
     | succ k =>
       have hOddSmall : Odd (k + 2) → ∀ p < z, p ^ 3 < D := by
        intro hk
        apply hOddCarrier
        have hk' : Odd ((k + 2) + 2) :=
         hk.add_even (by norm_num : Even (2 : ℕ))
        convert hk' using 1
       have hrecSmall := ih (by omega : 2 ≤ k + 2) hOddSmall
       have hv := suzukiSourceV_succ_eq_unrestricted_strict
        (S := S) (n := k + 3) (D := D) (z := z) (by omega)
        (by
         intro hk
         apply hOddCarrier
         convert hk using 1)
       rw [suzukiActualT_add_two, hv, hrecSmall]
       rw [← Finset.sum_add_distrib]
       apply Finset.sum_congr rfl
       intro p hp
       change S.nu p * suzukiSourceV S (k + 3) (D ⌈/⌉ p) p +
         S.nu p * suzukiActualT S (k + 1) (D ⌈/⌉ p) p =
        S.nu p * suzukiActualT S (k + 3) (D ⌈/⌉ p) p
       rw [show k + 3 = (k + 1) + 2 by omega, suzukiActualT_add_two]
       ring
theorem suzuki_equation14_9_strict
  (S : BoundingSieve) {N D z : ℕ} (hN : 2 ≤ N)
  (hOddCarrier : Odd N → ∀ p < z, p ^ 3 < D)
  {a b : ℝ} (hab : a ≤ b) :
  suzukiActualT S N D z =
   suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
    suzukiSigmaTwo S N D z b := by
 rw [suzukiActualT_caseI_recurrence_strict S hN hOddCarrier]
 unfold suzukiSigmaZero suzukiSigmaOne suzukiSigmaTwo
 let P := suzukiSupportedBelow S z
 let f : ℕ → ℝ := fun p => S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p
 change (∑ p ∈ P, f p) =
  (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
   (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
    ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p
 calc
  (∑ p ∈ P, f p) =
    (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
     ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) < a), f p :=
   (Finset.sum_filter_add_sum_filter_not P
    (fun p : ℕ => (p : ℝ) < a) f).symm
  _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
     ((∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
      ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p) := by
   congr 1
   have hsplit := Finset.sum_filter_add_sum_filter_not
    (P.filter (fun p : ℕ => ¬ (p : ℝ) < a))
    (fun p : ℕ => (p : ℝ) < b) f
   rw [← hsplit]
   congr 1
   ·
    apply Finset.sum_congr
     (by ext p; simp [not_lt, and_assoc])
    intro p hp
    rfl
   ·
    apply Finset.sum_congr
     (by
      ext p
      simp only [Finset.mem_filter, not_lt]
      constructor
      ·
       rintro ⟨⟨hpP, hap⟩, hbp⟩
       exact ⟨hpP, hbp⟩
      ·
       rintro ⟨hpP, hbp⟩
       exact ⟨⟨hpP, hab.trans hbp⟩, hbp⟩)
    intro p hp
    rfl
  _ = (∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < a), f p) +
     (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), f p) +
      ∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), f p := by ring
theorem suzukiActualT_caseI_recurrence_natCeil
  (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
  (hD : 0 < D) (hs : 3 ≤ s)
  (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
  suzukiActualT S N D z =
   ∑ p ∈ suzukiSupportedBelow S z,
    S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p := by
 apply suzukiActualT_caseI_recurrence_strict S hN
 intro _ p hpz
 exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz
theorem suzuki_equation14_9_natCeil
  (S : BoundingSieve) {N D z : ℕ} {s : ℝ} (hN : 2 ≤ N)
  (hD : 0 < D) (hs : 3 ≤ s)
  (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  {a b : ℝ} (hab : a ≤ b) :
  suzukiActualT S N D z =
   suzukiSigmaZero S N D z a + suzukiSigmaOne S N D z a b +
    suzukiSigmaTwo S N D z b := by
 apply suzuki_equation14_9_strict S hN _ hab
 intro _ p hpz
 exact cube_lt_of_lt_natCeil_rpow hD hs hz hpz
end
end
section
open scoped Classical
open MeasureTheory Set
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
theorem lambda_three_le_perturb_three_mul_lambda_caseII
  {H : Section13HatLayers} {D d s : ℝ}
  (hH : Section13HatContract H 2) (hD : 1 < D) (_hd : 0 ≤ d)
  (hs : 0 < s) (hs3 : s ≤ 3) :
  lambda H .plus D d 0 3 ≤
   perturbation D d 0 3 * lambda H .plus D d 0 s := by
 have hlogD : 0 < log D := Real.log_pos hD
 have hbase : 1 ≤ 1 + s ^ d / log D := by
  have hquot : 0 ≤ s ^ d / log D :=
   div_nonneg (Real.rpow_nonneg hs.le d) hlogD.le
  linarith
 have hpert_s : 1 ≤ perturbation D d 0 s := by
  rw [perturbation]
  norm_num
  exact Real.one_le_rpow hbase hs.le
 have hpert3 : 0 ≤ perturbation D d 0 3 := by
  rw [perturbation]
  positivity
 rw [lambda_eq_perturb_mul_weightedHat,
   lambda_eq_perturb_mul_weightedHat]
 have hinit3 := hH.initial_plus 3 (by norm_num) (by norm_num)
 norm_num at hinit3
 have hinits := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
 norm_num at hinits
 rw [hinit3, hinits]
 have hm := mul_le_mul_of_nonneg_left hpert_s hpert3
 simpa only [perturbation, zero_add, mul_one] using hm
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
def SuzukiSourceCubeCut
  (S : BoundingSieve) (D y z : ℕ) : Prop :=
 ∀ p ∈ suzukiSupportedBelow S z, (p < y ↔ p ^ 3 < D)
theorem suzukiSourceCubeCut_of_ceilingCube
  (S : BoundingSieve) {D y z : ℕ}
  (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
  SuzukiSourceCubeCut S D y z := by
 intro p _
 constructor
 ·
  intro hpy
  have hp : p ≤ y - 1 := by omega
  have hpow : p ^ 3 ≤ (y - 1) ^ 3 := Nat.pow_le_pow_left hp 3
  omega
 ·
  intro hpD
  by_contra hpy
  have hyp : y ≤ p := Nat.le_of_not_gt hpy
  have hpow : y ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hyp 3
  omega
theorem suzukiSourceV_one_eq_zero_of_cubeCut
  (S : BoundingSieve) {D y z : ℕ} (hyz : y ≤ z)
  (hcut : SuzukiSourceCubeCut S D y z) :
  suzukiSourceV S 1 D y = 0 := by
 classical
 rw [suzukiSourceV_one]
 apply sum_eq_zero
 intro p hp
 have hp' := mem_filter.mp hp
 have hpy : p ∈ suzukiSupportedBelow S y := hp'.1
 have hpz : p ∈ suzukiSupportedBelow S z := by
  simp only [suzukiSupportedBelow, mem_filter] at hpy ⊢
  exact ⟨hpy.1, hpy.2.trans_le hyz⟩
 have hp3 : p ^ 3 < D := (hcut p hpz).mp ((mem_filter.mp hpy).2)
 exact False.elim ((Nat.not_lt_of_ge hp'.2) hp3)
theorem suzukiSourceV_eq_of_cubeCut_of_odd
  (S : BoundingSieve) {n D y z : ℕ} (hn2 : 2 ≤ n) (hn : Odd n)
  (hyz : y ≤ z) (hcut : SuzukiSourceCubeCut S D y z) :
  suzukiSourceV S n D z = suzukiSourceV S n D y := by
 classical
 have hpred : 0 < n - 1 := by omega
 have hnrepr : n - 1 + 1 = n := by omega
 rw [← hnrepr, suzukiSourceV_succ_of_pos S hpred,
  suzukiSourceV_succ_of_pos S hpred]
 apply sum_congr
 ·
  ext p
  simp only [suzukiSourceOuterCarrier, mem_filter]
  constructor
  ·
   rintro ⟨⟨hpP, hpzlt⟩, hlower, hupper⟩
   have hpz : p ∈ suzukiSupportedBelow S z := by
    exact mem_filter.mpr ⟨hpP, hpzlt⟩
   have hp3 : p ^ 3 < D := hupper (by simpa [hnrepr] using hn)
   exact ⟨⟨hpP, (hcut p hpz).mpr hp3⟩, hlower, hupper⟩
  ·
   rintro ⟨⟨hpP, hpylt⟩, hlower, hupper⟩
   exact ⟨⟨hpP, hpylt.trans_le hyz⟩, hlower, hupper⟩
 ·
  intro p hp
  rfl
theorem suzukiSourceParitySum_caseII_cut
  (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
  (hcut : SuzukiSourceCubeCut S D y z) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
    suzukiSourceV S 1 D z := by
 classical
 have hN1 : 1 ≤ N := by
  obtain ⟨k, rfl⟩ := hN
  omega
 have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
 have hone : 1 ∈ sourceParityIndices N := by
  simp [sourceParityIndices, hN1, hNmod]
 have hbase : suzukiSourceV S 1 D y = 0 :=
  suzukiSourceV_one_eq_zero_of_cubeCut S hyz hcut
 rw [← Finset.sum_erase_add _ _ hone, ← Finset.sum_erase_add _ _ hone]
 rw [hbase, add_zero]
 have htail :
   (∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D z) =
    ∑ n ∈ (sourceParityIndices N).erase 1, suzukiSourceV S n D y := by
  apply sum_congr rfl
  intro n hnmem
  have hnsel : n ∈ sourceParityIndices N := mem_of_mem_erase hnmem
  have hn1 : n ≠ 1 := ne_of_mem_erase hnmem
  have hnbounds : 1 ≤ n ∧ n ≤ N := by
   exact mem_Icc.mp (mem_filter.mp hnsel).1
  have hnodd : Odd n := by
   rw [Nat.odd_iff]
   exact (mem_filter.mp hnsel).2.trans hNmod
  exact suzukiSourceV_eq_of_cubeCut_of_odd S (by omega) hnodd hyz hcut
 rw [htail]
theorem suzukiSourceParitySum_caseII_cut_of_ceilingCube
  (S : BoundingSieve) {N D y z : ℕ} (hN : Odd N) (hyz : y ≤ z)
  (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) =
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
    suzukiSourceV S 1 D z :=
 suzukiSourceParitySum_caseII_cut S hN hyz
  (suzukiSourceCubeCut_of_ceilingCube S hyLower hyUpper)
end
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiSourceV_one_eq_suzukiVOne_two
  (S : BoundingSieve) (D z : ℕ) :
  suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 (z : ℝ) := by
 classical
 rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne_two,
  suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
 apply Finset.sum_congr
 ·
  ext p
  simp only [suzukiSupportedBelow, Finset.mem_filter]
  constructor
  ·
   rintro ⟨⟨hpP, hpz⟩, hp3⟩
   exact ⟨hpP, (cube_carrier_bridge D p).mp hp3, by exact_mod_cast hpz⟩
  ·
   rintro ⟨hpP, hrootp, hpz⟩
   exact ⟨⟨hpP, by exact_mod_cast hpz⟩,
    (cube_carrier_bridge D p).mpr hrootp⟩
 ·
  intro p hp
  have hpz : (p : ℝ) < (z : ℝ) := (Finset.mem_filter.mp hp).2.2
  simp only [mul_one]
  symm
  have hratio :
    (∏ q ∈ S.prodPrimes.primeFactors.filter
      (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
     (1 - S.nu q)⁻¹) = suzukiLocalRatio S (p : ℝ) (z : ℝ) := by
   unfold suzukiLocalRatio
   congr 2
   ext q
   simp
  rw [hratio]
  calc
   suzukiVProduct S (z : ℝ) *
     (S.nu p * suzukiLocalRatio S (p : ℝ) (z : ℝ)) =
     S.nu p * (suzukiVProduct S (z : ℝ) *
      suzukiLocalRatio S (p : ℝ) (z : ℝ)) := by ring
   _ = S.nu p * sourceDiscreteEuler S p := by
    rw [suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpz]
theorem caseII_source_finite_assembly
  {S : BoundingSieve} {β s K Vz endpointErr : ℝ} {N D y z : ℕ}
  (hN : Odd N) (hs : 0 < s) (hsβ : s ≤ β + 1)
  (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
  (hendpoint :
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
    Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr)
  (hbase : suzukiSourceV S 1 D z ≤
   Vz * (finiteSourceLayer 1 β 1 s +
    K * (β + 1) ^ 2 / (s * log (D : ℝ)))) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
   Vz * finiteSourceLayer 1 β N s + endpointErr +
    Vz * (K * (β + 1) ^ 2 / (s * log (D : ℝ))) := by
 rw [suzukiSourceParitySum_caseII_cut_of_ceilingCube S hN hyz hyLower hyUpper]
 calc
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) +
    suzukiSourceV S 1 D z ≤
   Vz * (((β + 1) / s) * finiteSourceLayer 1 β N (β + 1)) + endpointErr +
    Vz * (finiteSourceLayer 1 β 1 s +
     K * (β + 1) ^ 2 / (s * log (D : ℝ))) :=
   add_le_add hendpoint hbase
  _ = Vz * finiteSourceLayer 1 β N s + endpointErr +
     Vz * (K * (β + 1) ^ 2 / (s * log (D : ℝ))) := by
   rw [← finiteSourceLayer_caseII_identity hN hs hsβ]
   ring
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseIIEndpointSigma11
  (K : ℝ) (N : ℕ) (D σ : ℝ) : ℝ :=
 (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 /
  log (D ^ (1 / σ))) * (3 / 3)
noncomputable def caseIIEndpointQD
  (H : Section13HatLayers) (N : ℕ) (D d Δ σ C K : ℝ) : ℝ :=
 C * exp (sqrt K) * (log D) ^ (-Δ) *
  ((1 / 3) * (∫ t in (3 : ℝ)..σ,
   qD H (ErrorSign.ofDepth N).opposite D d Δ t) +
   (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite D d Δ 3 /
    log (D ^ (1 / σ))) * (3 / 3))
theorem caseII_finiteSourceLayer_three_nonneg {N : ℕ} (hN : Odd N) :
  0 ≤ finiteSourceLayer 1 2 N 3 := by
 apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) N
 have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
 simp [KappaOneModel.parityDomain, hmod]
 norm_num
theorem caseIIEndpointSigma11_nonneg {N D : ℕ} {K σ : ℝ}
  (hN : Odd N) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) :
  0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ := by
 have hFprev : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
  have hprev : (N - 1) % 2 = 0 := by omega
  simp [KappaOneModel.parityDomain, hprev]
 have hlogw : 0 < log ((D : ℝ) ^ (1 / σ)) :=
  Real.log_pos (by linarith)
 unfold caseIIEndpointSigma11
 positivity
theorem caseIIEndpointQD_nonneg
  {H : Section13HatLayers} {N D : ℕ} {d Δ σ C K : ℝ}
  (hH : Section13HatContract H 2) (hD : 1 < (D : ℝ))
  (h3σ : 3 ≤ σ) (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ)) (hC : 0 ≤ C) :
  0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
 have hqnonneg : ∀ t ∈ Set.Icc (3 : ℝ) σ,
   0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t := by
  intro t ht
  rcases ht with ⟨ht3, _htσ⟩
  exact (qD_pos H (ErrorSign.ofDepth N).opposite hD (by linarith)
   (hH.positive (ErrorSign.ofDepth N).opposite (t - 1) (by linarith))).le
 have hint : 0 ≤ ∫ t in (3 : ℝ)..σ,
   qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t :=
  intervalIntegral.integral_nonneg h3σ hqnonneg
 have hq3 : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 :=
  (qD_pos H (ErrorSign.ofDepth N).opposite hD (by norm_num)
   (hH.positive (ErrorSign.ofDepth N).opposite (3 - 1) (by norm_num))).le
 have hlogw : 0 < log ((D : ℝ) ^ (1 / σ)) :=
  Real.log_pos (by linarith)
 unfold caseIIEndpointQD
 positivity
end
end
section
open scoped Classical
open MeasureTheory Set
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
theorem one_third_le_errorEnvelope_caseII
  {H : Section13HatLayers} {N : ℕ} {D d s : ℝ}
  (hH : Section13HatContract H 2) (hN : Odd N)
  (hD : 1 < D) (hs1 : 1 < s) (hs3 : s ≤ 3) :
  (1 / 3 : ℝ) ≤ errorEnvelope H N D d s := by
 have hs : 0 < s := zero_lt_one.trans hs1
 have hlog : 0 < log D := Real.log_pos hD
 have hbase : 1 ≤ 1 + s ^ d / log D := by
  have hq : 0 ≤ s ^ d / log D :=
   div_nonneg (Real.rpow_nonneg hs.le d) hlog.le
  linarith
 have hpert : 1 ≤ perturbation D d 0 s := by
  rw [perturbation]
  norm_num
  exact Real.one_le_rpow hbase hs.le
 have hinit := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
 norm_num at hinit
 rw [errorEnvelope_eq_lambda_div H hs,
   lambda_eq_perturb_mul_weightedHat,
   ErrorSign.ofDepth_of_odd hN, hinit]
 have hinv : (1 / 3 : ℝ) ≤ 1 / s := by
  exact one_div_le_one_div_of_le hs hs3
 have hmul : 1 / s ≤ perturbation D d 0 s / s := by
  exact (div_le_div_iff_of_pos_right hs).2 hpert
 exact hinv.trans (by simpa only [perturbation, zero_add, mul_one] using hmul)
theorem qD_minus_three_eq
  {H : Section13HatLayers} {D d Δ : ℝ}
  (hH : Section13HatContract H 2) :
  qD H .minus D d Δ 3 =
   (1 + (3 : ℝ) ^ d / log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
 have hinit := hH.initial_minus 2 (by norm_num) (by norm_num)
 simp only [qD, Section13HatLayers.kappaHat]
 norm_num [Real.rpow_one]
 have hT : H.T .minus 2 = 1 / 2 := by
  rw [weightedHat] at hinit
  norm_num [Real.rpow_two] at hinit ⊢
  linarith
 rw [hT]
 have hc : (1 + (3 : ℝ) ^ d / log D) ^ (2 : ℕ) * 2 * (1 / 2) =
   (1 + (3 : ℝ) ^ d / log D) ^ (2 : ℕ) := by ring
 exact Or.inl hc
theorem qD_opposite_three_eq_of_odd
  {H : Section13HatLayers} {N : ℕ} {D d Δ : ℝ}
  (hH : Section13HatContract H 2) (hN : Odd N) :
  qD H (ErrorSign.ofDepth N).opposite D d Δ 3 =
   (1 + (3 : ℝ) ^ d / log D) ^ (2 : ℕ) * ((3 : ℝ) / 2) ^ Δ := by
 rw [ErrorSign.ofDepth_of_odd hN]
 exact qD_minus_three_eq hH
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def sourceSigma (D d : ℝ) : ℝ :=
 (log D) ^ (1 / d) * log (log (27 * D))
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Set Filter Topology MeasureTheory intervalIntegral
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
def Section13HatExponentialDecay (H : Section13HatLayers) : Prop :=
 ∀ sign, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in atTop, |H.T sign s| ≤ C * exp (-s)
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Set Filter Topology MeasureTheory intervalIntegral
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
structure Section13HatSourceContract (H : Section13HatLayers) : Prop
  extends Section13HatContract H 2 where
 t5 : Section13HatExponentialDecay H
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
theorem exists_sourceSigma_three_threshold (d : ℝ) (hd : 0 < d) :
  ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D → 3 ≤ sourceSigma D d := by
 let D0 : ℝ := exp (exp 3)
 have hD0 : 1 < D0 := Real.one_lt_exp_iff.mpr (Real.exp_pos 3)
 refine ⟨D0, hD0, ?_⟩
 intro D hD
 have hDpos : 0 < D := (Real.exp_pos (exp 3)).trans_le hD
 have hx : exp 3 ≤ log D :=
  (Real.le_log_iff_exp_le hDpos).2 hD
 have hxone : 1 ≤ log D := by
  have : 1 ≤ exp 3 := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3))
  linarith
 have hpow : 1 ≤ (log D) ^ (1 / d) := by
  simpa only [Real.one_rpow] using
   Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hxone
    (by positivity : 0 ≤ 1 / d)
 have hlog27D : log (27 * D) = log 27 + log D := by
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
 have hinner : exp 3 ≤ log (27 * D) := by
  rw [hlog27D]
  have hlog27 : 0 ≤ log (27 : ℝ) := (Real.log_pos (by norm_num)).le
  linarith
 have hll : 3 ≤ log (log (27 * D)) := by
  rw [← Real.log_exp 3]
  exact Real.log_le_log (Real.exp_pos 3) hinner
 unfold sourceSigma
 nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hll)]
theorem exists_two_le_rpow_inv_sourceSigma_threshold
  (d : ℝ) (hd : 1 < d) :
  ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
   2 ≤ D ^ (1 / sourceSigma D d) := by
 let a : ℝ := (1 - 1 / d) / 2
 have hd0 : 0 < d := zero_lt_one.trans hd
 have ha : 0 < a := by
  dsimp [a]
  have hrecip := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
  have : 1 / d < 1 := by norm_num at hrecip ⊢; exact hrecip
  linarith
 let C : ℝ := max 1 (2 * log 2 / a)
 have hC1 : 1 ≤ C := le_max_left _ _
 have hCpos : 0 < C := zero_lt_one.trans_le hC1
 let X : ℝ := max 2 (max (log 27) (C ^ (1 / a)))
 have hX2 : 2 ≤ X := le_max_left _ _
 have hXpos : 0 < X := by linarith
 refine ⟨exp X, Real.one_lt_exp_iff.mpr hXpos, ?_⟩
 intro D hD
 have hDpos : 0 < D := (Real.exp_pos X).trans_le hD
 have hxX : X ≤ log D := (Real.le_log_iff_exp_le hDpos).2 hD
 let x : ℝ := log D
 have hx2 : 2 ≤ x := hX2.trans hxX
 have hxpos : 0 < x := by linarith
 have hlog27x : log 27 ≤ x := by
  exact ((le_max_left (log 27) (C ^ (1 / a))).trans
   (le_max_right 2 _)).trans hxX
 have hlog27D : log (27 * D) = log 27 + x := by
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
 have hinner_le : log (27 * D) ≤ 2 * x := by
  rw [hlog27D]
  linarith
 have hinner_pos : 0 < log (27 * D) := by
  rw [hlog27D]
  have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  positivity
 have hll_le : log (log (27 * D)) ≤ 2 * log x := by
  have h := Real.strictMonoOn_log.monotoneOn hinner_pos
   (show 0 < 2 * x by positivity) hinner_le
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hxpos)] at h
  have hlog2 : log 2 ≤ log x :=
   Real.strictMonoOn_log.monotoneOn (by norm_num) hxpos hx2
  linarith
 have hlogx : log x ≤ x ^ a / a := Real.log_le_rpow_div hxpos.le ha
 have hll_bound : log (log (27 * D)) ≤ (2 / a) * x ^ a := by
  calc
   _ ≤ 2 * log x := hll_le
   _ ≤ 2 * (x ^ a / a) := mul_le_mul_of_nonneg_left hlogx (by norm_num)
   _ = (2 / a) * x ^ a := by ring
 have hCroot : C ^ (1 / a) ≤ x := by
  exact ((le_max_right (log 27) (C ^ (1 / a))).trans
   (le_max_right 2 _)).trans hxX
 have hCa : C ≤ x ^ a := by
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hCpos.le _) hCroot ha.le
  have hp : (C ^ (1 / a)) ^ a = C := by
   rw [← Real.rpow_mul hCpos.le]
   have : (1 / a) * a = 1 := by field_simp
   rw [this, Real.rpow_one]
  rwa [hp] at hr
 have htargeta : 2 * log 2 / a ≤ x ^ a :=
  (le_max_right (1 : ℝ) _).trans hCa
 have hllpos : 0 < log (log (27 * D)) := by
  apply Real.log_pos
  rw [hlog27D]
  have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  linarith
 have hsigpos : 0 < sourceSigma D d := by
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos hxpos _) hllpos
 have hexponents : 1 / d + a + a = 1 := by
  dsimp [a]
  ring
 have hlog2sigma : log 2 * sourceSigma D d ≤ x := by
  unfold sourceSigma
  have hnonneg : 0 ≤ log 2 * x ^ (1 / d) := by positivity
  calc
   log 2 * (x ^ (1 / d) * log (log (27 * D))) ≤
     log 2 * (x ^ (1 / d) * ((2 / a) * x ^ a)) := by
      gcongr
   _ = (2 * log 2 / a) * (x ^ (1 / d) * x ^ a) := by ring
   _ ≤ x ^ a * (x ^ (1 / d) * x ^ a) := by gcongr
   _ = x := by
    rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    have he : a + (1 / d + a) = 1 := by linarith [hexponents]
    rw [he, Real.rpow_one]
 have hquot : log 2 ≤ log D / sourceSigma D d := by
  rw [le_div_iff₀ hsigpos]
  simpa [x, mul_comm] using hlog2sigma
 rw [Real.rpow_def_of_pos hDpos]
 rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
 exact Real.exp_le_exp.mpr (by simpa [div_eq_mul_inv] using hquot)
theorem exists_sourceSigma_geometry_threshold (d : ℝ) (hd : 1 < d) :
  ∃ D0 : ℝ, 1 < D0 ∧ ∀ D : ℝ, D0 ≤ D →
   3 ≤ sourceSigma D d ∧
   D ^ (1 / sourceSigma D d) ≤ D ^ (1 / 3 : ℝ) ∧
   2 ≤ D ^ (1 / sourceSigma D d) := by
 obtain ⟨D3, hD3, hthree⟩ := exists_sourceSigma_three_threshold d (zero_lt_one.trans hd)
 obtain ⟨D2, hD2, htwo⟩ := exists_two_le_rpow_inv_sourceSigma_threshold d hd
 let D0 := max D3 D2
 refine ⟨D0, hD3.trans_le (le_max_left _ _), ?_⟩
 intro D hD
 have h3D : D3 ≤ D := (le_max_left _ _).trans hD
 have h2D : D2 ≤ D := (le_max_right _ _).trans hD
 have hDone : 1 ≤ D := (le_of_lt hD3).trans h3D
 exact ⟨hthree D h3D, sourceSigma_rpow_le_cubeRoot hDone (hthree D h3D), htwo D h2D⟩
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseIIPositiveDeltaIntegralPart
  (H : Section13HatLayers) (N : ℕ)
  (D y d Δ σ C K s : ℝ) : ℝ :=
 (3 / s) * (1 + K / log y) *
  (C * exp (sqrt K) * (log D) ^ (-Δ) *
   ((1 / 3) * (∫ t in (3 : ℝ)..σ,
    qD H (ErrorSign.ofDepth N).opposite D d Δ t)))
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseIIPositiveDeltaIntegralPart_source_exact_relative
  (H : Section13HatLayers) {N : ℕ} {D d Δ σ C K s : ℝ}
  (hD : 1 < D) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
  (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
  (hiii : (∫ t in (3 : ℝ)..σ,
    qD H (ErrorSign.ofDepth N).opposite D d Δ t) ≤
   (1 - 1 / σ) ^ (1 - Δ) *
    lambda H (ErrorSign.ofDepth N) D d 0 3)
  (hcubic : lambda H (ErrorSign.ofDepth N) D d 0 3 ≤
   perturbation D d 0 3 *
    lambda H (ErrorSign.ofDepth N) D d 0 s) :
  caseIIPositiveDeltaIntegralPart H N D (D ^ (1 / (3 : ℝ)))
    d Δ σ C K s ≤
   C * exp (sqrt K) * errorEnvelope H N D d s *
    (log D) ^ (-Δ) *
    ((1 + 3 * K / log D) *
     (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3) := by
 let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
 let R : ℝ := perturbation D d 0 3
 let E : ℝ := errorEnvelope H N D d s
 let L : ℝ := (log D) ^ (-Δ)
 let P : ℝ := C * exp (sqrt K)
 let I : ℝ := ∫ t in (3 : ℝ)..σ,
  qD H (ErrorSign.ofDepth N).opposite D d Δ t
 have hlog : 0 < log D := Real.log_pos hD
 have hlogy : log (D ^ (1 / (3 : ℝ))) = (1 / 3 : ℝ) * log D := by
  rw [Real.log_rpow (zero_lt_one.trans hD)]
 have hratio : 1 + K / log (D ^ (1 / (3 : ℝ))) =
   1 + 3 * K / log D := by
  rw [hlogy]
  field_simp [ne_of_gt hlog]
 have hlambda : lambda H (ErrorSign.ofDepth N) D d 0 s = s * E := by
  dsimp [E]
  unfold lambda errorEnvelope
  norm_num [Real.rpow_add hs]
  ring
 have hI : (1 / s) * I ≤ (c * R) * E := by
  have hchain : I ≤ c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s) := by
   calc
    I ≤ c * lambda H (ErrorSign.ofDepth N) D d 0 3 := by
     simpa [I, c] using hiii
    _ ≤ c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s) :=
     mul_le_mul_of_nonneg_left (by simpa [R] using hcubic)
      (by simpa [c] using hcut)
  have hscaled := mul_le_mul_of_nonneg_left hchain (one_div_nonneg.mpr hs.le)
  calc
   (1 / s) * I ≤ (1 / s) *
     (c * (R * lambda H (ErrorSign.ofDepth N) D d 0 s)) := hscaled
   _ = (c * R) * E := by
    rw [hlambda]
    field_simp [ne_of_gt hs]
 have hP : 0 ≤ P := by dsimp [P]; positivity
 have hL : 0 ≤ L := by dsimp [L]; exact Real.rpow_nonneg hlog.le _
 have hr : 0 ≤ 1 + 3 * K / log D := by positivity
 have hscale : 0 ≤ (1 + 3 * K / log D) * P * L := by positivity
 have hscaled := mul_le_mul_of_nonneg_left hI hscale
 rw [caseIIPositiveDeltaIntegralPart, hratio]
 change (3 / s) * (1 + 3 * K / log D) *
   (P * L * ((1 / 3) * I)) ≤
  P * E * L * ((1 + 3 * K / log D) * c * R)
 calc
  _ = ((1 + 3 * K / log D) * P * L) * ((1 / s) * I) := by ring
  _ ≤ ((1 + 3 * K / log D) * P * L) * ((c * R) * E) := hscaled
  _ = _ := by ring
lemma perturbation_three_le_one_add_seven_ratio
  {D d : ℝ} (hlog : 0 < log D) (_hd : 0 ≤ d)
  (hsmall : 3 ^ d ≤ log D) :
  perturbation D d 0 3 ≤ 1 + 7 * (3 ^ d / log D) := by
 let x : ℝ := 3 ^ d / log D
 have hx0 : 0 ≤ x := div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
 have hx1 : x ≤ 1 := (div_le_one hlog).2 hsmall
 have hx2 : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx1)]
 have hx3 : x ^ 3 ≤ x := by
  calc
   x ^ 3 = x ^ 2 * x := by ring
   _ ≤ x * x := mul_le_mul_of_nonneg_right hx2 hx0
   _ ≤ x := by nlinarith
 rw [perturbation]
 norm_num [Real.rpow_natCast]
 dsimp [x] at *
 nlinarith
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseIIRoundedIntegralPart_source_relative
  (H : Section13HatLayers) {N : ℕ} {D yr d Δ σ C K s : ℝ}
  (hyr : yr = D ^ (1 / (3 : ℝ)))
  (hD : 1 < D) (hs : 0 < s) (hC : 0 ≤ C) (hK : 0 ≤ K)
  (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
  (hiii : (∫ t in (3 : ℝ)..σ,
    qD H (ErrorSign.ofDepth N).opposite D d Δ t) ≤
   (1 - 1 / σ) ^ (1 - Δ) *
    lambda H (ErrorSign.ofDepth N) D d 0 3)
  (hcubic : lambda H (ErrorSign.ofDepth N) D d 0 3 ≤
   perturbation D d 0 3 *
    lambda H (ErrorSign.ofDepth N) D d 0 s) :
  caseIIPositiveDeltaIntegralPart H N D yr d Δ σ C K s ≤
   C * exp (sqrt K) * errorEnvelope H N D d s *
    (log D) ^ (-Δ) *
    ((1 + 3 * K / log D) *
     (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3) := by
 rw [hyr]
 exact caseIIPositiveDeltaIntegralPart_source_exact_relative
  H hD hs hC hK hcut hiii hcubic
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseIIRoundedTransportErr
  (S : BoundingSieve) (H : Section13HatLayers) (N : ℕ)
  (D yr zr d Δ σ C K B0 s : ℝ) : ℝ :=
 B0 + suzukiVProduct S zr *
  ((3 / s) * (K / log yr) * finiteSourceLayer 1 2 N 3 +
   (3 / s) * (1 + K / log yr) *
    caseIIEndpointSigma11 K N D σ +
   (3 / s) * (1 + K / log yr) *
    caseIIEndpointQD H N D d Δ σ C K)
theorem caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
  (S : BoundingSieve)
  {K s endpointErr : ℝ} {N D y z : ℕ}
  (hN : Odd N)
  (hD : exp 1 ≤ (D : ℝ))
  (hs : 0 < s) (hs3 : s ≤ 3) (hK : 0 ≤ K)
  (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
  (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
  (hlocal : HasDimensionOneLocalProductBound S K)
  (hendpoint :
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
    suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
     ((3 / s) * finiteSourceLayer 1 2 N 3) + endpointErr) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
   suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s + endpointErr +
    suzukiVProduct S (z : ℝ) * (9 * K / (s * log (D : ℝ))) := by
 have hDone : 1 < (D : ℝ) :=
  (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
 have hVz : suzukiVProduct S (z : ℝ) =
   suzukiVProduct S ((D : ℝ) ^ (1 / s)) :=
  suzukiVProduct_natCeil_eq S hzceil
 have hDnat : 0 < D := by omega
 have hzr0 : 0 < (D : ℝ) ^ (1 / s) :=
  natCast_rpow_one_div_pos hDnat s
 have hVOneRound :
   suzukiVOne S (D : ℝ) 2 (z : ℝ) =
    suzukiVOne S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) := by
  have hNorm :
    suzukiVOneNormalized S (D : ℝ) 2 (z : ℝ) =
     suzukiVOneNormalized S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) := by
   unfold suzukiVOneNormalized suzukiLemmaEightSixPrimeSum
   apply Finset.sum_congr
   ·
    ext p
    simp only [mem_filter]
    rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hzr0 hzceil]
   ·
    intro p hp
    have hsuffix :
      (∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)),
       (1 - S.nu q)⁻¹) =
       ∏ q ∈ S.prodPrimes.primeFactors.filter
        (fun q : ℕ => p ≤ q ∧
         (q : ℝ) < (D : ℝ) ^ (1 / s)),
        (1 - S.nu q)⁻¹ := by
     congr 1
     ext q
     simp only [mem_filter]
     rw [Nat.cast_lt, nat_lt_natCeil_iff_lt_real hzr0 hzceil]
    rw [hsuffix]
  unfold suzukiVOne
  rw [hVz, hNorm]
 have hbase0 : suzukiSourceV S 1 D z ≤
   suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
    (finiteSourceLayer 1 2 1 s +
     K * 3 ^ 2 / (s * log (D : ℝ))) := by
  rw [suzukiSourceV_one_eq_suzukiVOne_two, hVOneRound]
  convert suzukiVOne_le_V_mul_fOne_add_localError
   (S := S) (D := (D : ℝ)) (β := (2 : ℝ))
   (z := (D : ℝ) ^ (1 / s)) (s := s) (K := K)
   hDone (by norm_num) hs (by norm_num at hs3 ⊢; exact hs3)
   rfl hzr2 hK hlocal using 1; ring
 have hbase : suzukiSourceV S 1 D z ≤
   suzukiVProduct S (z : ℝ) *
    (finiteSourceLayer 1 2 1 s + 9 * K / (s * log (D : ℝ))) := by
  rw [hVz]
  convert hbase0 using 1; ring
 have hendpoint' :
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
    suzukiVProduct S (z : ℝ) *
     (((2 : ℝ) + 1) / s * finiteSourceLayer 1 2 N ((2 : ℝ) + 1)) +
     endpointErr := by
  rw [hVz]
  convert hendpoint using 1; norm_num
 have hbase' : suzukiSourceV S 1 D z ≤
   suzukiVProduct S (z : ℝ) *
    (finiteSourceLayer 1 2 1 s +
     K * ((2 : ℝ) + 1) ^ 2 / (s * log (D : ℝ))) := by
  convert hbase using 1; ring
 have hraw := caseII_source_finite_assembly
  (S := S) (β := (2 : ℝ)) (s := s) (K := K)
  (Vz := suzukiVProduct S (z : ℝ)) (endpointErr := endpointErr)
  hN hs (by norm_num at hs3 ⊢; exact hs3)
  hyz hyLower hyUpper hendpoint' hbase'
 convert hraw using 1; ring
end
end
section
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
theorem sourceSigma_gt_one_of_large
  {D d : ℝ} (hd : 0 < d) (hD : exp (exp 1) ≤ D) :
  1 < sourceSigma D d := by
 have hDpos : 0 < D := (Real.exp_pos (exp 1)).trans_le hD
 have hlogExp : exp 1 ≤ log D :=
  (Real.le_log_iff_exp_le hDpos).2 hD
 have hexp1 : 1 < exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
 have hlog1 : 1 ≤ log D := (le_of_lt hexp1).trans hlogExp
 have hlog27D : log (27 * D) = log 27 + log D := by
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
 have hlog27pos : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
 have hinnerpos : 0 < log (27 * D) := by
  rw [hlog27D]
  positivity
 have hinnerexp : exp 1 < log (27 * D) := by
  rw [hlog27D]
  linarith
 have hll1 : 1 < log (log (27 * D)) :=
  (Real.lt_log_iff_exp_lt hinnerpos).2 hinnerexp
 have hfirst1 : 1 ≤ (log D) ^ (1 / d) :=
  Real.one_le_rpow hlog1 (one_div_nonneg.mpr hd.le)
 have hfirstpos : 0 < (log D) ^ (1 / d) := by positivity
 rw [sourceSigma]
 calc
  1 ≤ (log D) ^ (1 / d) := hfirst1
  _ < (log D) ^ (1 / d) * log (log (27 * D)) := by
   simpa only [mul_one] using mul_lt_mul_of_pos_left hll1 hfirstpos
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
structure SourceRoundedGeometryPacket
  (S : BoundingSieve) (D y z : ℕ) (d s : ℝ) : Prop where
 h3σ : 3 ≤ sourceSigma (D : ℝ) d
 hD : exp 1 ≤ (D : ℝ)
 hDlarge : 2 * log 2 ≤ log (D : ℝ)
 hwy : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤
  (D : ℝ) ^ (1 / (3 : ℝ))
 hy2 : 2 ≤ (y : ℝ)
 hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ))
 hw2 : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
 hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D
 hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
 hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s)
 hyz : y ≤ z
 hyLower : (y - 1) ^ 3 < D
 hyUpper : D ≤ y ^ 3
 hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2
 hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊
 hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)
 h3dlog : (3 : ℝ) ^ d ≤ log (D : ℝ)
theorem exists_sourceSigma_doubleRounded_geometry_threshold
  (d : ℝ) (hd : 1 < d) :
  ∃ D0 : ℝ, 1 < D0 ∧
   ∀ (S : BoundingSieve) (D : ℕ), D0 ≤ (D : ℝ) →
   ∀ s : ℝ, 1 < s → s ≤ 3 →
    SourceRoundedGeometryPacket S D
     ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
     ⌈(D : ℝ) ^ (1 / s)⌉₊ d s := by
 obtain ⟨Dσ, hDσ, hσ⟩ := exists_sourceSigma_geometry_threshold d hd
 let Elog : ℝ := exp (2 * log 2)
 let Ed : ℝ := exp ((3 : ℝ) ^ d)
 let Dsize : ℝ := max 8 (max (exp 1) (max Elog Ed))
 let D0 : ℝ := max Dσ Dsize
 have hD0 : 1 < D0 := hDσ.trans_le (le_max_left Dσ Dsize)
 refine ⟨D0, hD0, ?_⟩
 intro S D hDD0 s hs1 hs3
 have hDσD : Dσ ≤ (D : ℝ) :=
  (le_max_left Dσ Dsize).trans hDD0
 have hDsizeD : Dsize ≤ (D : ℝ) :=
  (le_max_right Dσ Dsize).trans hDD0
 change max 8 (max (exp 1) (max Elog Ed)) ≤ (D : ℝ) at hDsizeD
 simp only [max_le_iff] at hDsizeD
 rcases hDsizeD with ⟨hD8R, hExpOne, hElog, hEd⟩
 have hD8 : 8 ≤ D := by exact_mod_cast hD8R
 have hDpos : 0 < D := by omega
 have hDrealpos : 0 < (D : ℝ) := by exact_mod_cast hDpos
 have hDlarge : 2 * log 2 ≤ log (D : ℝ) := by
  apply (Real.le_log_iff_exp_le hDrealpos).2
  simpa [Elog] using hElog
 have h3dlog : (3 : ℝ) ^ d ≤ log (D : ℝ) := by
  apply (Real.le_log_iff_exp_le hDrealpos).2
  simpa [Ed] using hEd
 obtain ⟨h3σ, hwy, hw2⟩ := hσ (D : ℝ) hDσD
 let y : ℕ := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
 let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
 have hs : 0 < s := zero_lt_one.trans hs1
 have hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊ := rfl
 have hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊ := rfl
 obtain ⟨hyLower, hyUpper⟩ := natCeil_cuberoot_cubeBracket D hDpos
 have hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D :=
  supported_cube_lt_of_eq_natCeil_cuberoot S hDpos hyceil
 have hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s) :=
  rpow_one_div_mono_of_le (by exact_mod_cast (show 1 ≤ D by omega)) hs hs3
 have hyz : y ≤ z :=
  caseII_hyz_of_natCeil_powerCutoffs (show 1 ≤ D by omega) hs hs3 hyceil hzceil
 obtain ⟨_, _, hy2, hyDhalf⟩ :=
  SwitchingPrinciple.SuzukiLemma144KappaOne.nat_cubic_cutoff_real_geometry
   hD8 hyLower hyUpper
 have hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)) := by
  have h8root : (8 : ℝ) ^ (1 / (3 : ℝ)) = 2 := by
   calc
    (8 : ℝ) ^ (1 / (3 : ℝ)) = (((2 : ℝ) ^ (3 : ℕ)) ^ (1 / (3 : ℝ))) := by
     norm_num
    _ = 2 := by
     rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
     norm_num
  rw [← h8root]
  exact Real.rpow_le_rpow (by norm_num) hD8R (by norm_num)
 have hzr2 : 2 ≤ (D : ℝ) ^ (1 / s) := hyr2.trans hyrzr
 exact {
  h3σ := h3σ
  hD := hExpOne
  hDlarge := hDlarge
  hwy := hwy
  hy2 := hy2
  hyr2 := hyr2
  hw2 := hw2
  hycube := hycube
  hyceil := hyceil
  hyrzr := hyrzr
  hyz := hyz
  hyLower := hyLower
  hyUpper := hyUpper
  hyDhalf := hyDhalf
  hzceil := hzceil
  hzr2 := hzr2
  h3dlog := h3dlog }
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
open SwitchingPrinciple.SuzukiLemma144KappaOne.BridgeAssembly
open SwitchingPrinciple.SuzukiLemma144KappaOne.CutoffCorrectedRatio
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
class _root_.H2SieveMovingCutoffGeometry : Prop where
 bound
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
      lambda H sign D d 0 s)
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
include hCutoffGeometry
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
      lambda H sign D d 0 s) := hCutoffGeometry.bound hH hd1 hΔ0 hΔ1
end
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
end
section
open scoped Classical
open Set
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
theorem claim14_13_pointwise_of_log_coordinates
  (H : Section13HatLayers) {N : ℕ} (hN : 1 ≤ N)
  {D d Δ s x ℓ : ℝ}
  (hℓ : 0 < ℓ) (hs : 1 < s) (hd : 1 < d) (_hΔ : 0 < Δ)
  (hlogD : log D = ℓ * s)
  (hlogx : log x = ℓ * (s - 1))
  (hT : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1)) :
  Claim14_13PointwisePremise H N D d Δ s x := by
 have hs0 : 0 < s := zero_lt_one.trans hs
 have ht : 0 < s - 1 := sub_pos.mpr hs
 have hd0 : 0 ≤ d - 1 := by linarith
 have hlogD0 : 0 < log D := by rw [hlogD]; positivity
 have hlogx0 : 0 < log x := by rw [hlogx]; positivity
 have htpow : (s - 1) ^ (d - 1) ≤ s ^ (d - 1) :=
  Real.rpow_le_rpow ht.le (by linarith) hd0
 have ht_d : (s - 1) ^ d = (s - 1) ^ (d - 1) * (s - 1) := by
  simpa only [sub_add_cancel] using Real.rpow_add_one ht.ne' (d - 1)
 have hs_d : s ^ d = s ^ (d - 1) * s := by
  simpa only [sub_add_cancel] using Real.rpow_add_one hs0.ne' (d - 1)
 have hquot :
   (s - 1) ^ d / log x ≤ s ^ d / log D := by
  rw [div_le_div_iff₀ hlogx0 hlogD0, ht_d, hs_d, hlogD, hlogx]
  have hcommon : 0 ≤ (s - 1) * ℓ * s := by positivity
  nlinarith [mul_le_mul_of_nonneg_right htpow hcommon]
 have hbase :
   1 + (s - 1) ^ d / log x ≤ 1 + s ^ d / log D := by
  linarith
 have hbase0 : 0 ≤ 1 + (s - 1) ^ d / log x := by
  have : 0 ≤ (s - 1) ^ d / log x :=
   div_nonneg (Real.rpow_nonneg ht.le _) hlogx0.le
  linarith
 have hbasePow :
   (1 + (s - 1) ^ d / log x) ^ (s - 1) ≤
    (1 + s ^ d / log D) ^ (s - 1) :=
  Real.rpow_le_rpow hbase0 hbase ht.le
 have hcore :
   (1 + (s - 1) ^ d / log x) ^ (s - 1) *
     ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) ≤
    (1 + s ^ d / log D) ^ (s - 1) *
     ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) :=
  mul_le_mul_of_nonneg_right hbasePow (mul_nonneg ht.le hT)
 have hlog_relation :
   log x = log D * ((s - 1) / s) := by
  rw [hlogD, hlogx]
  field_simp
 have hratio0 : 0 ≤ (s - 1) / s := (div_pos ht hs0).le
 have hfactor :
   (log x) ^ (-Δ) =
    (log D) ^ (-Δ) * (s / (s - 1)) ^ Δ := by
  rw [hlog_relation, Real.mul_rpow hlogD0.le hratio0]
  congr 1
  rw [Real.rpow_neg hratio0, Real.div_rpow ht.le hs0.le,
   Real.div_rpow hs0.le ht.le]
  have htΔ : 0 < (s - 1) ^ Δ := Real.rpow_pos_of_pos ht _
  have hsΔ : 0 < s ^ Δ := Real.rpow_pos_of_pos hs0 _
  field_simp
 have hrest :
   0 ≤ (log D) ^ (-Δ) * (s / (s - 1)) ^ Δ :=
  mul_nonneg (Real.rpow_nonneg hlogD0.le _) (Real.rpow_nonneg (div_pos hs0 ht).le _)
 unfold Claim14_13PointwisePremise
 rw [equation14_13_source_normalization H hN, hfactor]
 unfold qD Section13HatLayers.kappaHat
 norm_num [Real.rpow_one]
 simpa only [mul_assoc, mul_comm, mul_left_comm] using
  mul_le_mul_of_nonneg_right hcore hrest
theorem claim14_13_pointwise_carrier
  (H : Section13HatLayers) {N D p : ℕ} {d Δ : ℝ}
  (hN : 1 ≤ N) (hp : 2 ≤ p) (hDp : 2 * p ≤ D)
  (hd : 1 < d) (hΔ : 0 < Δ)
  (hT : 0 ≤ H.T (ErrorSign.ofDepth (N - 1))
   (log (D : ℝ) / log (p : ℝ) - 1)) :
  Claim14_13PointwisePremise H N (D : ℝ) d Δ
   (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
 have hrange := carrier_logRatio_range hp hDp
 have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
 have hD0 : (0 : ℝ) < (D : ℝ) := by
  exact_mod_cast (show 0 < D by omega)
 have hlogp : 0 < log (p : ℝ) := Real.log_pos (by
  exact_mod_cast (show 1 < p by omega))
 have hlogDcoord :
   log (D : ℝ) = log (p : ℝ) *
    (log (D : ℝ) / log (p : ℝ)) := by
  field_simp
 have hlogxcoord :
   log ((D : ℝ) / (p : ℝ)) = log (p : ℝ) *
    (log (D : ℝ) / log (p : ℝ) - 1) := by
  rw [Real.log_div hD0.ne' hp0.ne']
  field_simp
 have hTopp : 0 ≤ H.T (ErrorSign.ofDepth N).opposite
   (log (D : ℝ) / log (p : ℝ) - 1) := by
  rw [← ErrorSign.ofDepth_pred_eq_opposite hN]
  exact hT
 exact claim14_13_pointwise_of_log_coordinates H hN hlogp hrange.1 hd hΔ
  hlogDcoord hlogxcoord hTopp
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open Finset
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
theorem roundedBaseOne_cube_carrier_iff (D p : ℕ) :
  D ≤ p ^ 3 ↔ (D : ℝ) ^ (1 / 3 : ℝ) ≤ (p : ℝ) := by
 exact cube_carrier_bridge D p
theorem roundedBaseOne_V_mul_localRatio_eq_sourceEuler
  (S : BoundingSieve) {p : ℕ} {x : ℝ} (hpx : (p : ℝ) < x) :
  suzukiVProduct S x * suzukiLocalRatio S (p : ℝ) x =
   sourceDiscreteEuler S p := by
 exact suzukiVProduct_mul_localRatio_eq_sourceDiscreteEuler S hpx
theorem roundedBaseOne_sourceV_one_eq_realVOne
  (S : BoundingSieve) {D z : ℕ} {x : ℝ} (hz : z = ⌈x⌉₊) :
  suzukiSourceV S 1 D z = suzukiVOne S (D : ℝ) 2 x := by
 classical
 rw [suzukiSourceV_one, suzukiVOne, suzukiVOneNormalized, suzukiYOne,
  suzukiLemmaEightSixPrimeSum, Finset.mul_sum]
 norm_num
 apply Finset.sum_congr
 ·
  ext p
  simp only [suzukiSupportedBelow, Finset.mem_filter, hz, Nat.lt_ceil,
   roundedBaseOne_cube_carrier_iff, and_assoc, and_comm]
 ·
  intro p hp
  have hpx : (p : ℝ) < x := (Finset.mem_filter.mp hp).2.2
  symm
  have hratio :
    (∏ q ∈ S.prodPrimes.primeFactors.filter (fun q : ℕ =>
     p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q))⁻¹ =
     suzukiLocalRatio S (p : ℝ) x := by
   unfold suzukiLocalRatio
   rw [← Finset.prod_inv_distrib]
   congr 2
   ext q
   simp
  rw [hratio]
  calc
   suzukiVProduct S x * (S.nu p * suzukiLocalRatio S (p : ℝ) x) =
     S.nu p * (suzukiVProduct S x * suzukiLocalRatio S (p : ℝ) x) := by ring
   _ = S.nu p * sourceDiscreteEuler S p := by
    rw [roundedBaseOne_V_mul_localRatio_eq_sourceEuler S hpx]
theorem suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
  {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
  (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hD : 1 < (D : ℝ)) (hs : 0 < s) (hs3 : s ≤ 3)
  (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
  (hK : 0 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
   (finiteSourceLayer 1 2 1 s + 9 * K / (s * log (D : ℝ))) := by
 have hbase :
   suzukiVOne S (D : ℝ) 2 ((D : ℝ) ^ (1 / s)) ≤
    suzukiVProduct S ((D : ℝ) ^ (1 / s)) *
     (finiteSourceLayer 1 2 1 s + K * (2 + 1) ^ 2 /
      (s * log (D : ℝ))) := by
  exact suzukiVOne_le_V_mul_fOne_add_localError
   (S := S) (D := (D : ℝ)) (β := (2 : ℝ))
   (z := (D : ℝ) ^ (1 / s)) (s := s) (K := K)
   hD (by norm_num) hs (by norm_num at hs3 ⊢; exact hs3)
   rfl hroot2 hK hlocal
 rw [roundedBaseOne_sourceV_one_eq_realVOne S hz]
 have hV : suzukiVProduct S (z : ℝ) = suzukiVProduct S ((D : ℝ) ^ (1/s)) :=
  roundedBaseOne_V_natCeil_eq_real S hz
 rw [hV]
 convert hbase using 1; ring
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
structure Lemma144StrictFactor where
 ρ : ℝ
 nonneg : 0 ≤ ρ
 lt_one : ρ < 1
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
noncomputable def sigma12ContractionMultiplier (σ Δ : ℝ) : ℝ :=
 (1 - 1 / σ) ^ (1 - Δ)
noncomputable def sigma12InheritedBudget
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D z : ℕ) (C K d Δ s : ℝ) : ℝ :=
 C * exp (sqrt K) * suzukiVProduct S (z : ℝ) *
  (log (D : ℝ)) ^ (-Δ) * errorEnvelope H N (D : ℝ) d s
noncomputable def sigma12EndpointRemainder
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
 C * exp (sqrt K) * suzukiVProduct S (z : ℝ) *
  (log (D : ℝ)) ^ (-Δ) *
   ((6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s /
     log ((D : ℝ) ^ (1 / σ))) * (s / s))
theorem exists_sigma12_sameC_strictFactor
  {σ Δ : ℝ} (hσ : 1 < σ) (hΔ : Δ < 1) :
  ∃ q : Lemma144StrictFactor,
   q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
   sigma12ContractionMultiplier σ Δ < q.ρ := by
 have hσ0 : 0 < σ := zero_lt_one.trans hσ
 have hbasepos : 0 < 1 - 1 / σ := sub_pos.mpr ((div_lt_one hσ0).2 hσ)
 have hbaselt : 1 - 1 / σ < 1 := by
  have : 0 < 1 / σ := one_div_pos.mpr hσ0
  linarith
 have hexp : 0 < 1 - Δ := sub_pos.mpr hΔ
 have ha0 : 0 ≤ sigma12ContractionMultiplier σ Δ := by
  exact Real.rpow_nonneg hbasepos.le _
 have ha1 : sigma12ContractionMultiplier σ Δ < 1 := by
  exact Real.rpow_lt_one hbasepos.le hbaselt hexp
 let q : Lemma144StrictFactor :=
  {
   ρ := (1 + sigma12ContractionMultiplier σ Δ) / 2
   nonneg := by linarith
   lt_one := by linarith }
 refine ⟨q, rfl, ?_⟩
 dsimp [q]
 linarith
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseISourceOrderCoefficient (A D d : ℝ) : ℝ :=
 A / (log (log D) * sourceSigma D d)
theorem caseI_midpoint_gap_lower
  {Δ σ : ℝ} (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (hσ : 1 < σ) :
  ∃ q : Lemma144StrictFactor,
   q.ρ = (1 + sigma12ContractionMultiplier σ Δ) / 2 ∧
   (1 - Δ) / (2 * σ) ≤ 1 - q.ρ := by
 obtain ⟨q, hq, _⟩ := exists_sigma12_sameC_strictFactor hσ hΔ1
 refine ⟨q, hq, ?_⟩
 have hgap := caseI_rpow_contraction_gap hΔ0 hΔ1 hσ
 rw [hq]
 unfold sigma12ContractionMultiplier
 calc
  (1 - Δ) / (2 * σ) = ((1 - Δ) / σ) / 2 := by ring
  _ ≤ (1 - (1 - 1 / σ) ^ (1 - Δ)) / 2 :=
   div_le_div_of_nonneg_right hgap (by norm_num)
  _ = 1 - (1 + (1 - 1 / σ) ^ (1 - Δ)) / 2 := by ring
theorem eventually_caseISourceOrderCoefficient_le_sameC_gap
  {A d Δ : ℝ} (_hA : 0 ≤ A) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd : 7 / (1 - Δ) < d) :
  ∀ᶠ D : ℝ in atTop,
   ∃ q : Lemma144StrictFactor,
    q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
    caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
 have hβ : 0 < 1 - Δ := sub_pos.mpr hΔ1
 have hd0 : 0 < d := by
  have : 0 < 7 / (1 - Δ) := by positivity
  linarith
 have hloglog : Tendsto (fun D : ℝ => log (log D)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
 let L : ℝ := max 1 (2 * A / (1 - Δ))
 filter_upwards [eventually_ge_atTop (exp (exp 1)),
   hloglog.eventually_ge_atTop L] with D hD hll
 have hDpos : 0 < D := (Real.exp_pos (exp 1)).trans_le hD
 have hlogDlower : exp 1 ≤ log D :=
  (Real.le_log_iff_exp_le hDpos).2 hD
 have hlogD1 : 1 ≤ log D :=
  (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hlogDlower
 have hlog27D : log (27 * D) = log 27 + log D := by
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hDpos)]
 have hinner : exp 1 < log (27 * D) := by
  rw [hlog27D]
  have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  linarith
 have hinnerpos : 0 < log (27 * D) := (Real.exp_pos 1).trans hinner
 have hll27 : 1 < log (log (27 * D)) := by
  exact (Real.lt_log_iff_exp_lt hinnerpos).2 hinner
 have hfirst : 1 ≤ (log D) ^ (1 / d) :=
  Real.one_le_rpow hlogD1 (one_div_nonneg.mpr hd0.le)
 have hσ : 1 < sourceSigma D d := by
  rw [sourceSigma]
  have hfirst0 : 0 < (log D) ^ (1 / d) := by positivity
  calc
   1 ≤ (log D) ^ (1 / d) := hfirst
   _ < (log D) ^ (1 / d) * log (log (27 * D)) := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hll27 hfirst0
 obtain ⟨q, hq, hqgap⟩ := caseI_midpoint_gap_lower hΔ0 hΔ1 hσ
 refine ⟨q, hq, ?_⟩
 have hll1 : 1 ≤ log (log D) := (le_max_left 1 _).trans hll
 have hllpos : 0 < log (log D) := zero_lt_one.trans_le hll1
 have hσpos : 0 < sourceSigma D d := zero_lt_one.trans hσ
 have hL : 2 * A / (1 - Δ) ≤ log (log D) :=
  (le_max_right 1 _).trans hll
 have hAover : A / log (log D) ≤ (1 - Δ) / 2 := by
  rw [div_le_iff₀ hllpos]
  have := mul_le_mul_of_nonneg_right hL (show 0 ≤ (1 - Δ) / 2 by positivity)
  field_simp [ne_of_gt hβ] at this ⊢
  nlinarith
 unfold caseISourceOrderCoefficient
 have hdivide := div_le_div_of_nonneg_right hAover hσpos.le
 calc
  A / (log (log D) * sourceSigma D d) =
    (A / log (log D)) / sourceSigma D d := by ring
  _ ≤ ((1 - Δ) / 2) / sourceSigma D d := hdivide
  _ = (1 - Δ) / (2 * sourceSigma D d) := by ring
  _ ≤ 1 - q.ρ := hqgap
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseISigmaZeroDirectRemainder
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D : ℕ) (C145 K d Δ : ℝ) : ℝ :=
 C145 * claim14_5Scale S H N (D : ℝ) d Δ
  (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)
theorem caseISigmaZeroDirectRemainder_le_sourceOrder
  (S : BoundingSieve) (H : Section13HatLayers)
  {N D z : ℕ} {C C145 K d Δ : ℝ}
  (hD : 1 < (D : ℝ))
  (hll : 0 < log (log (D : ℝ)))
  (hlllog : log (log (D : ℝ)) ≤ log (D : ℝ))
  (hzD : (z : ℝ) ≤ (D : ℝ))
  (hσ : 0 < sourceSigma (D : ℝ) d)
  (hC : 0 < C) (hC145 : 0 ≤ C145)
  (hE : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) :
  caseISigmaZeroDirectRemainder S H N D C145 K d Δ ≤
   caseISourceOrderCoefficient (C145 / C) (D : ℝ) d *
    sigma12InheritedBudget S H N D z C K d Δ
     (sourceSigma (D : ℝ) d) := by
 have hlog : 0 < log (D : ℝ) := Real.log_pos hD
 have hV : suzukiVProduct S (D : ℝ) ≤ suzukiVProduct S (z : ℝ) :=
  suzukiVProduct_mono_antitone S hzD
 have hexp : 0 ≤ exp (sqrt K) := (Real.exp_pos _).le
 have hL : 0 ≤ (log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
 have hVz : 0 ≤ suzukiVProduct S (z : ℝ) := (sieveDepthVolume_pos S _).le
 unfold caseISigmaZeroDirectRemainder claim14_5Scale
  caseISourceOrderCoefficient sigma12InheritedBudget
 have hfront :
   C145 * suzukiVProduct S (D : ℝ) * exp (sqrt K) *
     errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
     (log (D : ℝ)) ^ (-Δ) ≤
    C145 * suzukiVProduct S (z : ℝ) * exp (sqrt K) *
     errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
     (log (D : ℝ)) ^ (-Δ) := by gcongr
 have hden :
   1 / (log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
    1 / (log (log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
  apply one_div_le_one_div_of_le
  ·
   positivity
  ·
   exact mul_le_mul_of_nonneg_right hlllog hσ.le
 calc
  C145 * (suzukiVProduct S (D : ℝ) *
    (exp (sqrt K) /
     (log (D : ℝ) * sourceSigma (D : ℝ) d)) *
    errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
    (log (D : ℝ)) ^ (-Δ)) =
   (C145 * suzukiVProduct S (D : ℝ) * exp (sqrt K) *
    errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
    (log (D : ℝ)) ^ (-Δ)) *
    (1 / (log (D : ℝ) * sourceSigma (D : ℝ) d)) := by ring
  _ ≤ (C145 * suzukiVProduct S (z : ℝ) * exp (sqrt K) *
    errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
    (log (D : ℝ)) ^ (-Δ)) *
    (1 / (log (D : ℝ) * sourceSigma (D : ℝ) d)) := by
     gcongr
  _ ≤ (C145 * suzukiVProduct S (z : ℝ) * exp (sqrt K) *
    errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) *
    (log (D : ℝ)) ^ (-Δ)) *
    (1 / (log (log (D : ℝ)) * sourceSigma (D : ℝ) d)) := by
     apply mul_le_mul_of_nonneg_left hden
     exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC145 hVz) hexp) hE) hL
  _ = (C145 / C /
     (log (log (D : ℝ)) * sourceSigma (D : ℝ) d)) *
    (C * exp (sqrt K) * suzukiVProduct S (z : ℝ) *
     (log (D : ℝ)) ^ (-Δ) *
     errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d)) := by
     field_simp [ne_of_gt hC]
end
end
section
open scoped Classical
open Finset MeasureTheory Set Filter Topology
open Asymptotics
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem sourceSigma_pos_of_nat_two_le
  {q : ℕ} {d : ℝ} (hq : 2 ≤ q) :
  0 < sourceSigma (q : ℝ) d := by
 have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
 have hlogq : 0 < log (q : ℝ) := Real.log_pos hq1
 have harg : 0 < 27 * (q : ℝ) := by positivity
 have hexp : exp 1 < 27 * (q : ℝ) := by
  refine Real.exp_one_lt_d9.trans ?_
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  nlinarith
 have honeLog : 1 < log (27 * (q : ℝ)) :=
  (Real.lt_log_iff_exp_lt harg).2 hexp
 unfold sourceSigma
 exact mul_pos (Real.rpow_pos_of_pos hlogq _) (Real.log_pos honeLog)
end
end
section
open scoped Classical
section
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def ActualClaim145BoundAt
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D : ℕ) (d Δ K s C145 : ℝ) : Prop :=
 suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
  C145 * claim14_5Scale S H N (D : ℝ) d Δ
   (sourceSigma (D : ℝ) d) K s
def Claim145CaseABoundedKClosed
  (S : BoundingSieve) (H : Section13HatLayers)
  (d Δ C1 Θ K0 CA : ℝ) : Prop :=
 ∀ (K : ℝ) (N D : ℕ) (s : ℝ),
  2 ≤ K → K ≤ K0 → HasDimensionOneLocalProductBound S K →
  2 ≤ D → 2 ≤ s → log (D : ℝ) ≤ C1 * K ^ Θ →
  ActualClaim145BoundAt S H N D d Δ K s CA
def Claim145CaseBClosed
  (S : BoundingSieve) (H : Section13HatLayers)
  (d Δ Θ C1min CB : ℝ) : Prop :=
 ∀ (C1 K : ℝ) (N D : ℕ) (s : ℝ),
  C1min ≤ C1 → 2 ≤ K → HasDimensionOneLocalProductBound S K →
  2 ≤ D → 2 ≤ s → C1 * K ^ Θ < log (D : ℝ) →
  sourceSigma (D : ℝ) d ≤ s →
  ActualClaim145BoundAt S H N D d Δ K s CB
end
end
section
open scoped Classical
open Filter Finset Topology
open Asymptotics Real
section
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
class _root_.H2SieveLargeCoordinateBound : Prop where
 bound
  (H : Section13HatLayers)
  {d Δ Θ : ℝ}
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
  (hH : Section13HatSourceContract H) :
  ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
   ∀ S : BoundingSieve,
    Claim145CaseBClosed S H d Δ Θ C1min CB
section
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
include hHighCoordinate
theorem claim145_caseB_uniform_in_S
  (H : Section13HatLayers)
  {d Δ Θ : ℝ}
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
  (hH : Section13HatSourceContract H) :
  ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
   ∀ S : BoundingSieve,
    Claim145CaseBClosed S H d Δ Θ C1min CB := hHighCoordinate.bound H hΔ0 hΔ1 hd hTheta hH
end
end
end
section
section
structure Claim145SourceParameterPacket (Δ₀ Δ d Θ : ℝ) : Prop where
 delta0_le_one : Δ₀ ≤ 1
 delta_nonneg : 0 ≤ Δ
 d_pos : 0 < d
 theta_pos : 0 < Θ
 equation14_3 : 2 / d < 1 / Θ
 equation14_4 : 2 / Θ + 3 / d < Δ₀ - Δ
structure SuzukiClaim145SourceParameters (d Δ Θ : ℝ) : Prop where
 hDelta_pos : 0 < Δ
 hDelta_lt : Δ < 1
 h14_1 : 7 / (1 - Δ) < d
 hTheta_pos : 0 < Θ
 h14_3 : 2 / d < 1 / Θ
 h14_4 : 2 / Θ + 3 / d < 1 - Δ
namespace SuzukiClaim145SourceParameters
variable {d Δ Θ : ℝ}
theorem d_pos (h : SuzukiClaim145SourceParameters d Δ Θ) : 0 < d := by
 have hden : 0 < 1 - Δ := sub_pos.mpr h.hDelta_lt
 exact (div_pos (by norm_num) hden).trans h.h14_1
theorem two_lt_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 2 < Θ := by
 have hthree : 0 < 3 / d := div_pos (by norm_num) h.d_pos
 have hfrac : 2 / Θ < 1 := by linarith [h.h14_4, h.hDelta_pos]
 simpa only [one_mul] using (div_lt_iff₀ h.hTheta_pos).mp hfrac
theorem one_le_theta (h : SuzukiClaim145SourceParameters d Δ Θ) : 1 ≤ Θ :=
 h.two_lt_theta.le.trans' (by norm_num)
theorem toGeneric (h : SuzukiClaim145SourceParameters d Δ Θ) :
  Claim145SourceParameterPacket 1 Δ d Θ where
 delta0_le_one := le_rfl
 delta_nonneg := h.hDelta_pos.le
 d_pos := h.d_pos
 theta_pos := h.hTheta_pos
 equation14_3 := h.h14_3
 equation14_4 := by simpa using h.h14_4
end SuzukiClaim145SourceParameters
end
end
section
section
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
class _root_.H2SieveEndpointRangeBound : Prop where
 bound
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
      (log (D : ℝ) ≤ C1 * K ^ Θ ∨
       sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145
section
variable [hEndpoint : H2SieveEndpointRangeBound]
include hEndpoint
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
      (log (D : ℝ) ≤ C1 * K ^ Θ ∨
       sourceSigma (D : ℝ) d ≤ s) →
      ActualClaim145BoundAt S H N D d Δ K s C145 := hEndpoint.bound H hparam hΔ0 hΔ1 hd hH
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseI1423RemainderUnit (B D σ : ℝ) : ℝ :=
 B / (log (log D) * σ)
noncomputable def caseI1423Sigma11Endpoint
  (S : BoundingSieve) (N D z : ℕ) (K s σ : ℝ) : ℝ :=
 suzukiVProduct S (z : ℝ) *
  (6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) (s - 1) /
   log ((D : ℝ) ^ (1 / σ)))
noncomputable def caseI1423Sigma12Endpoint
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D z : ℕ) (C K d Δ s σ : ℝ) : ℝ :=
 C * exp (sqrt K) * suzukiVProduct S (z : ℝ) *
  (log (D : ℝ)) ^ (-Δ) *
   (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
    (D : ℝ) d Δ s / log ((D : ℝ) ^ (1 / σ)))
end
end
section
open Filter Topology Asymptotics
section
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source
  {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
  ∃ C1min : ℝ, 1 ≤ C1min ∧
   ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
    C1 * K ^ Θ < log D →
    K ^ 2 * sourceSigma D d ^ 3 *
      log (exp 1 * sourceSigma D d) *
      log (log D) /
      (log D) ^ (1 - Δ) ≤ 1 := by
 let η : ℝ := 1 - Δ - (2 / Θ + 3 / d)
 have hη : 0 < η := by
  dsimp [η]
  linarith [hsrc.h14_4]
 let δ : ℝ := η / 2
 have hδ : 0 < δ := by dsimp [δ]; linarith
 have hd : 0 < d := hsrc.d_pos
 have hΘ : 0 < Θ := hsrc.hTheta_pos
 have hinvd : 1 / d ≤ 1 := by
  have hd7 : 7 < d := by
   have hβ : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
   have hβlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
   have hquot : 7 < 7 / (1 - Δ) := by
    apply (lt_div_iff₀ hβ).2
    nlinarith
   exact hquot.trans hsrc.h14_1
  have hd1 : 1 < d := by linarith
  have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd1
  norm_num at h ⊢
  exact h.le
 have hdom0 := (isLittleO_log_rpow_rpow_atTop (5 : ℝ) hδ).bound
  (show (0 : ℝ) < 1 / 32 by norm_num)
 obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
 let C1min : ℝ := max (max (exp 1) (max (log 27) 2)) Xlog
 have hC1min : 1 ≤ C1min := by
  exact (Real.one_le_exp (by norm_num)).trans
   ((le_max_left (exp 1) (max (log 27) 2)).trans
    (le_max_left _ _))
 refine ⟨C1min, hC1min, ?_⟩
 intro C1 K D hC1 hK hD2 hlarge
 let x : ℝ := log D
 let q : ℝ := log x
 let ell : ℝ := log (log (27 * D))
 have hK0 : 0 < K := by linarith
 have hK1 : 1 ≤ K := by linarith
 have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
 have hxC1 : C1 < x := by
  calc
   C1 ≤ C1 * K ^ Θ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
     (zero_le_one.trans (hC1min.trans hC1))
   _ < x := by simpa [x] using hlarge
 have hxMin : C1min < x := hC1.trans_lt hxC1
 have hxe : exp 1 < x :=
  ((le_max_left (exp 1) (max (log 27) 2)).trans
   (le_max_left _ _)).trans_lt hxMin
 have hx27 : log 27 ≤ x :=
  ((le_max_left (log 27) 2).trans
   ((le_max_right (exp 1) _).trans (le_max_left _ _))).trans hxMin.le
 have hx2 : 2 ≤ x :=
  ((le_max_right (log 27) 2).trans
   ((le_max_right (exp 1) _).trans (le_max_left _ _))).trans hxMin.le
 have hx : 0 < x := (Real.exp_pos 1).trans hxe
 have hx1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hxe.le
 have hq1 : 1 ≤ q := by
  dsimp [q]
  simpa only [Real.log_exp] using
   Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1) hx hxe.le
 have hq : 0 < q := zero_lt_one.trans_le hq1
 have hD1 : 1 < D := by linarith
 have hD0 : 0 < D := zero_lt_one.trans hD1
 have hlog27D : log (27 * D) = log 27 + x := by
  dsimp [x]
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
 have hinnerPos : 0 < log (27 * D) := by
  rw [hlog27D]
  positivity
 have hell : 0 < ell := by
  dsimp [ell]
  apply Real.log_pos
  rw [hlog27D]
  have h27 : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  linarith
 have hinnerLower : x ≤ log (27 * D) := by
  rw [hlog27D]
  exact le_add_of_nonneg_left (Real.log_nonneg (by norm_num))
 have hellLower : q ≤ ell := by
  dsimp [q, ell]
  exact Real.strictMonoOn_log.monotoneOn hx hinnerPos hinnerLower
 have hell1 : 1 ≤ ell := hq1.trans hellLower
 have hinnerUpper : log (27 * D) ≤ 2 * x := by
  rw [hlog27D]
  linarith
 have hellUpper : ell ≤ 2 * q := by
  have h := Real.log_le_log hinnerPos hinnerUpper
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx)] at h
  have hlog2le : log 2 ≤ q := by
   dsimp [q]
   exact Real.strictMonoOn_log.monotoneOn (by norm_num) hx hx2
  dsimp [ell, q] at h ⊢
  linarith
 have hsigma : 0 < sourceSigma D d := by
  dsimp [sourceSigma, x, ell]
  positivity
 have hsigma1 : 1 ≤ sourceSigma D d := by
  dsimp [sourceSigma, x, ell]
  have hxp : 1 ≤ x ^ (1 / d) := Real.one_le_rpow hx1 (by positivity)
  have hxp0 : 0 ≤ x ^ (1 / d) := Real.rpow_nonneg hx.le _
  nlinarith [mul_le_mul hxp hell1 zero_le_one hxp0]
 have hlogScalar0 : 0 ≤ log (exp 1 * sourceSigma D d) := by
  apply Real.log_nonneg
  have hexp1 : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  nlinarith [mul_le_mul hexp1 hsigma1 zero_le_one (Real.exp_pos 1).le]
 have hlogScalar : log (exp 1 * sourceSigma D d) ≤ 3 * q := by
  have hlogell : log ell ≤ ell - 1 := Real.log_le_sub_one_of_pos hell
  have hexpand : log (exp 1 * sourceSigma D d) =
    1 + (1 / d) * q + log ell := by
   rw [Real.log_mul (Real.exp_ne_zero 1) hsigma.ne', Real.log_exp]
   dsimp [sourceSigma]
   rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' hell.ne',
    Real.log_rpow hx]
   rw [show log x = q by rfl]
   ring
  rw [hexpand]
  have hterm : (1 / d) * q ≤ q := mul_le_of_le_one_left hq.le hinvd
  linarith
 have hellcube : ell ^ 3 ≤ 8 * q ^ 3 := by
  calc
   ell ^ 3 ≤ (2 * q) ^ 3 := by gcongr
   _ = 8 * q ^ 3 := by ring
 have hpacket : ell ^ 3 * log (exp 1 * sourceSigma D d) * q ≤
   32 * q ^ 5 := by
  calc
   ell ^ 3 * log (exp 1 * sourceSigma D d) * q ≤
     (8 * q ^ 3) * (3 * q) * q := by gcongr
   _ ≤ 32 * q ^ 5 := by nlinarith [sq_nonneg (q ^ 2)]
 have hKΘ : K ^ Θ < x := by
  calc
   K ^ Θ ≤ C1 * K ^ Θ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
     (hC1min.trans hC1) (Real.rpow_nonneg hK0.le _)
   _ < x := by simpa [x] using hlarge
 have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKΘ.le
   (show 0 ≤ 2 / Θ by positivity)
  calc
   K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
    rw [← Real.rpow_mul hK0.le]
    have : Θ * (2 / Θ) = 2 := by field_simp
    rw [this, Real.rpow_two]
   _ ≤ x ^ (2 / Θ) := hp
 have hlogpow : 32 * q ^ 5 ≤ x ^ δ := by
  have hXlogMin : Xlog ≤ C1min := le_max_right _ _
  have h := hXlog x (hXlogMin.trans hxMin.le)
  change |log x ^ (5 : ℝ)| ≤ (1 / 32) * |x ^ δ| at h
  rw [abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
   abs_of_nonneg (Real.rpow_nonneg hx.le _)] at h
  norm_num [Real.rpow_natCast] at h
  nlinarith
 have hxpow3 : (x ^ (1 / d)) ^ 3 = x ^ (3 / d) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num only [Nat.cast_ofNat]
  congr 1
  ring
 have hfront : x ^ (2 / Θ) * x ^ (3 / d) /
   x ^ (1 - Δ) = x ^ (-η) := by
  rw [← Real.rpow_add hx, div_eq_mul_inv, ← Real.rpow_neg hx.le,
   ← Real.rpow_add hx]
  congr 1
  dsimp [η]
  ring
 have halgebra :
   K ^ 2 * sourceSigma D d ^ 3 *
     log (exp 1 * sourceSigma D d) * q /
     x ^ (1 - Δ) =
    (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
     (ell ^ 3 * log (exp 1 * sourceSigma D d) * q) := by
  dsimp [sourceSigma, ell]
  rw [mul_pow, hxpow3]
  ring
 rw [show log (log D) = q by rfl,
  show log D = x by rfl, halgebra]
 have hright0 : 0 ≤ ell ^ 3 * log (exp 1 * sourceSigma D d) * q := by
  positivity
 have hden0 : 0 < x ^ (1 - Δ) := Real.rpow_pos_of_pos hx _
 calc
  (K ^ 2 * x ^ (3 / d) / x ^ (1 - Δ)) *
    (ell ^ 3 * log (exp 1 * sourceSigma D d) * q) ≤
   (x ^ (2 / Θ) * x ^ (3 / d) / x ^ (1 - Δ)) *
    (ell ^ 3 * log (exp 1 * sourceSigma D d) * q) := by
     gcongr
  _ = x ^ (-η) *
    (ell ^ 3 * log (exp 1 * sourceSigma D d) * q) := by rw [hfront]
  _ ≤ x ^ (-η) * (32 * q ^ 5) := by gcongr
  _ ≤ x ^ (-η) * x ^ δ := by gcongr
  _ = x ^ (-δ) := by
   rw [← Real.rpow_add hx]
   congr 1
   dsimp [δ]
   linarith
  _ ≤ x ^ (0 : ℝ) :=
   Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  _ = 1 := by simp
end
end
section
open scoped Classical
open Finset
section
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem suzukiSigmaZero_eq_actualT_sourceSigma_strict
  (S : BoundingSieve) {N D z : ℕ} {d : ℝ}
  (hN : 2 ≤ N)
  (hz : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ))
  (hOddCarrier : Odd N → ∀ p < ⌈(D : ℝ) ^
   (1 / sourceSigma (D : ℝ) d)⌉₊, p ^ 3 < D) :
  suzukiSigmaZero S N D z
    ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
   suzukiActualT S N D
    ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊ := by
 classical
 let a : ℝ := (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
 let za : ℕ := ⌈a⌉₊
 have hcarrier :
   (suzukiSupportedBelow S z).filter (fun p : ℕ => (p : ℝ) < a) =
    suzukiSupportedBelow S za := by
  ext p
  simp only [suzukiSupportedBelow, Finset.mem_filter, za, Nat.lt_ceil]
  constructor
  ·
   rintro ⟨⟨hpP, _⟩, hpa⟩
   exact ⟨hpP, hpa⟩
  ·
   rintro ⟨hpP, hpa⟩
   have hpzR : (p : ℝ) < (z : ℝ) := hpa.trans_le (by simpa [a] using hz)
   have hpz : p < z := by exact_mod_cast hpzR
   exact ⟨⟨hpP, hpz⟩, hpa⟩
 have hrec := suzukiActualT_caseI_recurrence_strict
  (S := S) (N := N) (D := D) (z := za) hN (by
   intro hodd p hp
   exact hOddCarrier hodd p (by simpa [za, a] using hp))
 unfold suzukiSigmaZero
 change (∑ p ∈ (suzukiSupportedBelow S z).filter
   (fun p : ℕ => (p : ℝ) < a),
   S.nu p * suzukiActualT S (N - 1) (D ⌈/⌉ p) p) = _
 rw [hcarrier]
 exact hrec.symm
section
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
include hHighCoordinate
theorem claim145_caseB_sigmaZero_uniform_strict_in_S
  (H : Section13HatLayers)
  {d Δ Θ : ℝ}
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
  (hH : Section13HatSourceContract H) :
  ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
   ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
    C1min ≤ C1 → CB ≤ C → 2 ≤ K →
    HasDimensionOneLocalProductBound S K → 2 ≤ D →
    C1 * K ^ Θ < log (D : ℝ) → 2 ≤ N →
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
    suzukiSigmaZero S N D z
      ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
     (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
 obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
  claim145_caseB_uniform_in_S H hΔ0 hΔ1 hd hTheta hH
 obtain ⟨D3, hD3, hsigma3⟩ :=
  exists_sourceSigma_three_threshold d (by
   have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
   have hfrac : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
   linarith)
 let C1min : ℝ := max C1B (log D3)
 have hC1min : 0 < C1min := hC1B.trans_le (le_max_left _ _)
 refine ⟨C1min, CB, hC1min, hCB, ?_⟩
 intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz
 have hC1B' : C1B ≤ C1 := (le_max_left _ _).trans hC1
 have hlogD3 : log D3 ≤ log (D : ℝ) := by
  calc
   log D3 ≤ C1min := le_max_right _ _
   _ ≤ C1 := hC1
   _ ≤ C1 * K ^ Θ := by
    have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
    have hKpow : 1 ≤ K ^ Θ :=
     Real.one_le_rpow (by linarith) (by linarith)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hKpow hC10
   _ ≤ log (D : ℝ) := hlarge.le
 have hD3D : D3 ≤ (D : ℝ) := by
  have hexp := Real.exp_le_exp.mpr hlogD3
  rw [Real.exp_log (by linarith : 0 < D3),
   Real.exp_log (by positivity : 0 < (D : ℝ))] at hexp
  exact hexp
 have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := hsigma3 _ hD3D
 have hendpoint : ActualClaim145BoundAt S H N D d Δ K
   (sourceSigma (D : ℝ) d) CB :=
  hcaseB S C1 K N D (sourceSigma (D : ℝ) d)
   hC1B' hK hlocal hD (by linarith [hσ3]) hlarge le_rfl
 have hDpos : 0 < D := by omega
 have hEq := suzukiSigmaZero_eq_actualT_sourceSigma_strict
  (S := S) (N := N) (D := D) (z := z) (d := d) hN hz (by
   intro _ p hp
   exact cube_lt_of_lt_natCeil_rpow hDpos hσ3 rfl hp)
 rw [hEq]
 unfold ActualClaim145BoundAt at hendpoint
 have hCpos : 0 < C := hCB.trans_le hCBC
 calc
  suzukiActualT S N D ⌈(D : ℝ) ^
     (1 / sourceSigma (D : ℝ) d)⌉₊ ≤
    CB * claim14_5Scale S H N (D : ℝ) d Δ
     (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := hendpoint
  _ = (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
     (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
   field_simp [ne_of_gt hCpos]
theorem claim145_caseB_sigmaZero_uniform_even_in_S
  (H : Section13HatLayers)
  {d Δ Θ : ℝ}
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd : 7 / (1 - Δ) < d) (hTheta : 1 ≤ Θ)
  (hH : Section13HatSourceContract H) :
  ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
   ∀ S : BoundingSieve, ∀ (C1 C K : ℝ) (N D z : ℕ),
    C1min ≤ C1 → CB ≤ C → 2 ≤ K →
    HasDimensionOneLocalProductBound S K → 2 ≤ D →
    C1 * K ^ Θ < log (D : ℝ) → Even N → 2 ≤ N →
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) →
    suzukiSigmaZero S N D z
      ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) ≤
     (CB / C) * (C * claim14_5Scale S H N (D : ℝ) d Δ
      (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d)) := by
 obtain ⟨C1min, CB, hC1min, hCB, hstrict⟩ :=
  claim145_caseB_sigmaZero_uniform_strict_in_S H hΔ0 hΔ1 hd hTheta hH
 refine ⟨C1min, CB, hC1min, hCB, ?_⟩
 intro S C1 C K N D z hC1 hCBC hK hlocal hD hlarge _hEven hN hz
 exact hstrict S C1 C K N D z hC1 hCBC hK hlocal hD hlarge hN hz
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
lemma qDClamp_conditions_of_claim14_6_ii_closed
  {H : Section13HatLayers} {β D d Δ τ σ : ℝ}
  (hH : Section13HatContract H β) (sign : ErrorSign)
  (hD : 1 < D) (hτ : H.betaHat + sign.epsilon ≤ τ) (_hτσ : τ ≤ σ)
  (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
  Continuous (qDClamp H sign.opposite D d Δ τ) ∧
   (∀ t ∈ Icc τ σ, 0 ≤ qDClamp H sign.opposite D d Δ τ t) ∧
   AntitoneOn (fun t => qDClamp H sign.opposite D d Δ τ t * t) (Icc τ σ) := by
 have heps : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
 have hτ1 : 1 < τ := by
  rw [hH.betaHat_eq] at hτ
  linarith [hH.beta_gt_one]
 have hqcont : ContinuousOn (qD H sign.opposite D d Δ) (Ioi 1) := by
  unfold qD
  have hlog : 0 < log D := Real.log_pos hD
  have htpos : ∀ t ∈ Ioi (1 : ℝ), 0 < t := fun t ht => zero_lt_one.trans ht
  have htmpos : ∀ t ∈ Ioi (1 : ℝ), 0 < t - 1 := fun t ht => sub_pos.mpr ht
  have htpow : ContinuousOn (fun t : ℝ => t ^ d) (Ioi 1) :=
   continuousOn_id.rpow continuousOn_const
    (fun t ht => Or.inl (ne_of_gt (htpos t ht)))
  have hbase : ContinuousOn (fun t : ℝ => 1 + t ^ d / log D) (Ioi 1) :=
   continuousOn_const.add (htpow.div_const _)
  have hbasePos : ∀ t ∈ Ioi (1 : ℝ), 0 < 1 + t ^ d / log D := by
   intro t ht
   have : 0 ≤ t ^ d / log D :=
    div_nonneg (Real.rpow_nonneg (htpos t ht).le _) hlog.le
   linarith
  have houter : ContinuousOn
    (fun t : ℝ => (1 + t ^ d / log D) ^ (t - 1)) (Ioi 1) :=
   hbase.rpow (continuousOn_id.sub continuousOn_const)
    (fun t ht => Or.inl (ne_of_gt (hbasePos t ht)))
  have hshift : ContinuousOn
    (fun t : ℝ => (t - 1) ^ (H.kappaHat - 1 + 1)) (Ioi 1) :=
   (continuousOn_id.sub continuousOn_const).rpow continuousOn_const
    (fun t ht => Or.inl (ne_of_gt (htmpos t ht)))
  have hratio : ContinuousOn (fun t : ℝ => t / (t - 1)) (Ioi 1) :=
   continuousOn_id.div (continuousOn_id.sub continuousOn_const)
    (fun t ht => ne_of_gt (htmpos t ht))
  have hratioPow : ContinuousOn (fun t : ℝ => (t / (t - 1)) ^ Δ) (Ioi 1) :=
   hratio.rpow continuousOn_const (fun t ht =>
    Or.inl (ne_of_gt (div_pos (htpos t ht) (htmpos t ht))))
  have hTshift : ContinuousOn (fun t : ℝ => H.T sign.opposite (t - 1)) (Ioi 1) :=
   (hH.continuous sign.opposite).comp
    (continuousOn_id.sub continuousOn_const) (by
     intro t ht
     exact show 0 < t - 1 from sub_pos.mpr (show 1 < t from ht))
  exact ((houter.mul hshift).mul hTshift).mul hratioPow
 have hcont : Continuous (qDClamp H sign.opposite D d Δ τ) := by
  apply hqcont.comp_continuous (continuous_const.max continuous_id)
  intro t
  exact hτ1.trans_le (le_max_left τ t)
 refine ⟨hcont, ?_, ?_⟩
 ·
  intro t ht
  rw [qDClamp_eq_of_le H sign.opposite D d Δ ht.1]
  exact (qD_pos H sign.opposite hD (hτ1.trans_le ht.1)
   (hH.positive sign.opposite (t - 1)
    (sub_pos.mpr (hτ1.trans_le ht.1)))).le
 ·
  let f : ℝ → ℝ := fun t => qDClamp H sign.opposite D d Δ τ t * t
  have hfcont : Continuous f := hcont.mul continuous_id
  intro x hx y hy hxy
  change f y ≤ f x
  by_cases hxy' : x = y
  ·
   simp [hxy']
  have hxylt : x < y := lt_of_le_of_ne hxy hxy'
  by_cases hxopen : H.betaHat + sign.epsilon < x
  ·
   dsimp [f]
   rw [qDClamp_eq_of_le H sign.opposite D d Δ hx.1,
    qDClamp_eq_of_le H sign.opposite D d Δ hy.1]
   exact hii sign ⟨hxopen, hx.2⟩
    ⟨hxopen.trans hxylt, hy.2⟩ hxy
  ·
   have hxeq : x = H.betaHat + sign.epsilon :=
    le_antisymm (le_of_not_gt hxopen) (hτ.trans hx.1)
   have hsub : Ioc x y ⊆ {u | f y ≤ f u} := by
    intro u hu
    change qDClamp H sign.opposite D d Δ τ y * y ≤
     qDClamp H sign.opposite D d Δ τ u * u
    rw [qDClamp_eq_of_le H sign.opposite D d Δ hy.1,
     qDClamp_eq_of_le H sign.opposite D d Δ (hx.1.trans hu.1.le)]
    exact hii sign
     ⟨by simpa [hxeq] using hu.1, hu.2.trans hy.2⟩
     ⟨by simpa [hxeq] using hxylt, hy.2⟩ hu.2
   have hclosed : IsClosed {u | f y ≤ f u} :=
    isClosed_le continuous_const hfcont
   apply (closure_minimal hsub hclosed)
   rw [closure_Ioc (ne_of_lt hxylt)]
   exact ⟨le_rfl, hxy⟩
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem lemma8_7_qD_of_claim14_6_ii_closed
  {S : BoundingSieve} {H : Section13HatLayers}
  {β D z v w s τ σ K d Δ : ℝ} (sign : ErrorSign)
  (hH : Section13HatContract H β)
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hτ : H.betaHat + sign.epsilon ≤ τ) (hτσ : τ ≤ σ)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
  (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
  suzukiLemmaEightSevenPrimeSum S D w v z
    (qD H sign.opposite D d Δ) ≤
   (1 / s) * (∫ t in τ..σ, qD H sign.opposite D d Δ t) +
    (6 * K ^ 2 * qD H sign.opposite D d Δ τ / log w) * (τ / s) := by
 let Q := qDClamp H sign.opposite D d Δ τ
 obtain ⟨hcont, hnonneg, hanti⟩ :=
  qDClamp_conditions_of_claim14_6_ii_closed hH sign hD hτ hτσ hii
 have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
  hz hv hw hcont hnonneg hanti hK hlocal
 have hτpos : 0 < τ := by
  have heps : 0 ≤ sign.epsilon := by cases sign <;> simp [ErrorSign.epsilon]
  rw [hH.betaHat_eq] at hτ
  linarith [hH.beta_gt_one]
 have hcoord : ∀ x ∈ Icc w v, log D / log x ∈ Icc τ σ := by
  intro x hx
  exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD hτpos hτσ hv hw hx
 have hprime : suzukiLemmaEightSevenPrimeSum S D w v z Q =
   suzukiLemmaEightSevenPrimeSum S D w v z (qD H sign.opposite D d Δ) := by
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
  rw [show Q (log D / log p) =
    qD H sign.opposite D d Δ (log D / log p) by
   exact qDClamp_eq_of_le H sign.opposite D d Δ ht.1]
 have hint : (∫ t in τ..σ, Q t) =
   ∫ t in τ..σ, qD H sign.opposite D d Δ t := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hτσ]
  intro t ht
  exact qDClamp_eq_of_le H sign.opposite D d Δ ht.1
 rw [hprime, hint, qDClamp_eq_of_le H sign.opposite D d Δ le_rfl] at h87
 exact h87
theorem sigma12_middle_le_qD_lemma8_7_closed
  {S : BoundingSieve} {H : Section13HatLayers}
  {β D z v w s τ σ K d Δ : ℝ} (sign : ErrorSign) (R : ℝ → ℝ)
  (hmajorant : ∀ p ∈ S.prodPrimes.primeFactors,
   w ≤ (p : ℝ) → (p : ℝ) < v →
   R (log D / log p) ≤
    qD H sign.opposite D d Δ (log D / log p))
  (hH : Section13HatContract H β)
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / s)) (hv : v = D ^ (1 / τ))
  (hw : w = D ^ (1 / σ))
  (hτ : H.betaHat + sign.epsilon ≤ τ) (hτσ : τ ≤ σ)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
  (hii : Claim14_6_MonotoneQPremise H D d Δ σ) :
  suzukiLemmaEightSevenPrimeSum S D w v z R ≤
   (1 / s) * (∫ t in τ..σ, qD H sign.opposite D d Δ t) +
    (6 * K ^ 2 * qD H sign.opposite D d Δ τ / log w) *
     (τ / s) := by
 exact (suzukiLemmaEightSevenPrimeSum_mono_on_middle
  S D w v z R (qD H sign.opposite D d Δ) hmajorant).trans
   (lemma8_7_qD_of_claim14_6_ii_closed (S := S) (H := H) (sign := sign)
    hH hD hz2 hv2 hw2 hwv hvz hz hv hw hτ hτσ hK hlocal hii)
end
end SwitchingPrinciple.SuzukiLemma144KappaOne
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
  {S : BoundingSieve} {H : Section13HatLayers}
  {β C K d Δ w v s τ σ : ℝ} {N D znat : ℕ}
  (hH : Section13HatContract H β)
  (hD : 1 < (D : ℝ))
  (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ (D : ℝ) ^ (1 / s))
  (hz : znat = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hv : v = (D : ℝ) ^ (1 / τ))
  (hw : w = (D : ℝ) ^ (1 / σ))
  (hτ : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
  (hτσ : τ ≤ σ) (hK : 2 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K)
  (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
  (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
  (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
   w ≤ (p : ℝ) → (p : ℝ) < v → 2 ≤ p ∧ 2 * p ≤ D)
  (hT : ∀ p ∈ S.prodPrimes.primeFactors,
   w ≤ (p : ℝ) → (p : ℝ) < v →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
  (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
   w ≤ (p : ℝ) → (p : ℝ) < v →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
  sigmaTwelve S.prodPrimes.primeFactors S.nu
    (fun p => suzukiVProduct S (p : ℝ))
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S (znat : ℝ)) C K Δ N D σ τ ≤
   C * exp (sqrt K) * suzukiVProduct S (znat : ℝ) *
    ((log (D : ℝ)) ^ (-Δ) *
     ((1 / s) * (∫ t in τ..σ,
       qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
      (6 * K ^ 2 *
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
       log w) * (τ / s))) := by
 classical
 let x : ℝ := (D : ℝ) ^ (1 / s)
 let Q : ℝ → ℝ := qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ
 have hDnat : 0 < D := by exact_mod_cast (show (0 : ℝ) < D by linarith)
 have hx : 0 < x := natCast_rpow_one_div_pos hDnat s
 have hV : suzukiVProduct S (znat : ℝ) = suzukiVProduct S x :=
  suzukiVProduct_natCeil_eq_power S hx (by simpa [x] using hz)
 have hcarrier : sigmaOneCarrier S.prodPrimes.primeFactors D σ τ =
   S.prodPrimes.primeFactors.filter
    (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < v) := by
  ext p
  simp only [sigmaOneCarrier, Finset.mem_filter]
  rw [hw, hv]
 have hsum :
   (∑ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ τ,
    S.nu p * suzukiVProduct S (p : ℝ) / suzukiVProduct S (znat : ℝ) *
     errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
      (inheritedCoordinate D p) *
     log ((D ⌈/⌉ p : ℕ) : ℝ) ^ (-Δ)) ≤
    (log (D : ℝ)) ^ (-Δ) *
     suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v x Q := by
  rw [hcarrier]
  unfold suzukiLemmaEightSevenPrimeSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
  have hpdiv : p ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hp'.1).2.1
  have hnu : 0 ≤ S.nu p := (S.nu_pos_of_prime p hpprime hpdiv).le
  have hpv : (p : ℝ) < v := hp'.2.2
  have hpx : (p : ℝ) < x := hpv.trans_le (by simpa [x] using hvz)
  have hsuffix : 0 ≤ ∏ q ∈ S.prodPrimes.primeFactors.filter
    (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q)⁻¹ := by
   apply Finset.prod_nonneg
   intro q hq
   have hq' := Finset.mem_filter.mp hq
   have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
   have hqdiv : q ∣ S.prodPrimes := (Nat.mem_primeFactors.mp hq'.1).2.1
   exact inv_nonneg.mpr
    (sub_nonneg.mpr (S.nu_lt_one_of_prime q hqprime hqdiv).le)
  have herr := naturalCeil_inherited_error_le_claim14_13 H
   (hCeil p hp'.1 hp'.2.1 hp'.2.2).1
   (hCeil p hp'.1 hp'.2.1 hp'.2.2).2 hΔ
   (hT p hp'.1 hp'.2.1 hp'.2.2)
   (h1413 p hp'.1 hp'.2.1 hp'.2.2)
  rw [show S.nu p * suzukiVProduct S (p : ℝ) /
    suzukiVProduct S (znat : ℝ) =
    S.nu p * (suzukiVProduct S (p : ℝ) /
     suzukiVProduct S (znat : ℝ)) by ring]
  have hRatio : suzukiVProduct S (p : ℝ) / suzukiVProduct S x =
    ∏ q ∈ S.prodPrimes.primeFactors.filter
     (fun q : ℕ => p ≤ q ∧ (q : ℝ) < x), (1 - S.nu q)⁻¹ :=
   suzukiVProduct_div_eq_suffix S hpx
  rw [hV, hRatio]
  dsimp [Q]
  have hmul := mul_le_mul_of_nonneg_left herr (mul_nonneg hnu hsuffix)
  nlinarith
 have houter : 0 ≤ C * exp (sqrt K) * suzukiVProduct S (znat : ℝ) :=
  mul_nonneg (mul_nonneg hC (Real.exp_nonneg _)) (sieveDepthVolume_pos S _).le
 unfold sigmaTwelve
 apply (mul_le_mul_of_nonneg_left hsum houter).trans
 apply mul_le_mul_of_nonneg_left _ houter
 apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
 exact sigma12_middle_le_qD_lemma8_7_closed (S := S) (H := H)
  (ErrorSign.ofDepth N) Q (fun p hp hpw hpv => le_rfl)
  hH hD (by simpa [x] using hv2.trans hvz) hv2 hw2 hwv
  (by simpa [x] using hvz)
  (by simp [x]) hv hw hτ hτσ hK hlocal hii
end
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
  {S : BoundingSieve} {H : Section13HatLayers}
  {β C K d Δ s τ σ : ℝ} {N D z : ℕ}
  (hH : Section13HatContract H β)
  (hsdom : s ∈ KappaOneModel.parityDomain β N)
  (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
  (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
  (hD : 1 < (D : ℝ)) (_hz2 : 2 ≤ (z : ℝ))
  (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
  (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
  (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
  (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
  (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
  (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hτerr : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ τ)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
  (hii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
  (hC : 0 ≤ C) (hΔ : 0 ≤ Δ)
  (hCeil : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / τ) → 2 ≤ p ∧ 2 * p ≤ D)
  (hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / τ) →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
  (h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / τ) →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
  sigmaEleven (suzukiSupportedBelow S z) S.nu
    (fun p => suzukiVProduct S p) (suzukiVProduct S z)
    β N D σ τ +
   sigmaTwelve S.prodPrimes.primeFactors S.nu
    (fun p => suzukiVProduct S p)
    (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
    (suzukiVProduct S z) C K Δ N D σ τ ≤
   suzukiVProduct S z *
    (finiteSourceLayer 1 β N s +
     (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
      log ((D : ℝ) ^ (1 / σ))) * (τ / s)) +
   C * exp (sqrt K) * suzukiVProduct S z *
    (log (D : ℝ)) ^ (-Δ) *
    ((1 / s) * (∫ t in τ..σ,
      qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
     (6 * K ^ 2 *
       qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ τ /
      log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
 classical
 let w : ℝ := (D : ℝ) ^ (1 / σ)
 let v : ℝ := (D : ℝ) ^ (1 / τ)
 let r : ℝ := (D : ℝ) ^ (1 / s)
 have hDnat : 0 < D := by
  exact_mod_cast (show (0 : ℝ) < D by linarith)
 have hr : 0 < r := by
  exact natCast_rpow_one_div_pos hDnat s
 have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S r :=
  suzukiVProduct_natCeil_eq_power S hr (by simpa [r] using hzceil)
 have hPrime : ∀ F : ℝ → ℝ,
   suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ) F =
    suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r F := by
  intro F
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  rw [suzukiSuffixCarrier_natCeil_eq_power S p hr
   (by simpa [r] using hzceil)]
 have h11 := sigma11_middle_le_finiteSourceLayer_add_endpoint
  (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
  (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
  hH.beta_gt_one hsdom hτdom hsτ hτσ hD hroot2 hv2 hw2 hwv hvroot
  rfl rfl rfl hK hlocal
 have h11scaled := mul_le_mul_of_nonneg_left h11
  (sieveDepthVolume_pos S r).le
 have h11final :
   sigmaEleven (suzukiSupportedBelow S z) S.nu
     (fun p => suzukiVProduct S p) (suzukiVProduct S z)
     β N D σ τ ≤
    suzukiVProduct S z *
     (finiteSourceLayer 1 β N s +
      (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
       log w) * (τ / s)) := by
  have hrz : r ≤ (z : ℝ) :=
   (Nat.le_ceil r).trans_eq (congrArg Nat.cast hzceil).symm
  rw [sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum S β σ τ w v N D z rfl rfl
   (hvroot.trans hrz)]
  rw [hPrime, hVz]
  exact h11scaled
 have h12final :=
  sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
   (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
   (w := w) (v := v) (s := s) (τ := τ) (σ := σ)
   (N := N) (D := D) (znat := z)
   hH hD hv2 hw2 hwv hvroot hzceil rfl rfl hτerr hτσ hK hlocal hii
   hC hΔ (by simpa [w, v] using hCeil) (by simpa [w, v] using hT)
   (by simpa [w, v] using h1413)
 simpa only [w, mul_assoc] using add_le_add h11final h12final
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
open SwitchingPrinciple.SuzukiLemma144KappaOne.Section13QhatMajorantClosure
theorem exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
  {Amax d Δ Θ : ℝ}
  (hAmax : 0 ≤ Amax) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd : 7 / (1 - Δ) < d) (hΘ : 0 < Θ) :
  ∃ C1min : ℝ, 1 ≤ C1min ∧
   ∀ (C1 K D A : ℝ), C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
    0 ≤ A → A ≤ Amax → C1 * K ^ Θ < log D →
    ∃ q : Lemma144StrictFactor,
     q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma D d) Δ) / 2 ∧
     caseISourceOrderCoefficient A D d ≤ 1 - q.ρ := by
 have hev := eventually_caseISourceOrderCoefficient_le_sameC_gap
  hAmax hΔ0 hΔ1 hd
 obtain ⟨Dpre, hpre⟩ := eventually_atTop.1 hev
 let Dcut : ℝ := max Dpre (exp (exp 1))
 let C1min : ℝ := max 1 (log Dcut)
 have hDcut0 : 0 < Dcut :=
  (Real.exp_pos (exp 1)).trans_le (le_max_right _ _)
 have hC1min1 : 1 ≤ C1min := le_max_left _ _
 refine ⟨C1min, hC1min1, ?_⟩
 intro C1 K D A hC1 hK hD2 hA hAAmax hlarge
 have hK0 : 0 < K := by linarith
 have hKpow1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hΘ.le
 have hC11 : 1 ≤ C1 := hC1min1.trans hC1
 have hbudget : C1min ≤ C1 * K ^ Θ := by
  calc
   C1min ≤ C1 := hC1
   _ = C1 * 1 := by ring
   _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow1 (by linarith)
 have hlogcut : log Dcut < log D :=
  (le_max_right 1 (log Dcut)).trans_lt (hbudget.trans_lt hlarge)
 have hD0 : 0 < D := by linarith
 have hcutD : Dcut < D := by
  have he := Real.exp_lt_exp.mpr hlogcut
  rw [Real.exp_log hDcut0, Real.exp_log hD0] at he
  exact he
 obtain ⟨q, hq, hcoefMax⟩ :=
  hpre D ((le_max_left Dpre (exp (exp 1))).trans hcutD.le)
 have hlogD_exp : exp 1 < log D := by
  have hcutExp : exp (exp 1) ≤ Dcut := le_max_right _ _
  have hExpD : exp (exp 1) < D := hcutExp.trans_lt hcutD
  exact (Real.lt_log_iff_exp_lt hD0).2 hExpD
 have hll : 0 < log (log D) :=
  Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans hlogD_exp)
 have hd0 : 0 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr hΔ1
  have : 0 < 7 / (1 - Δ) := div_pos (by norm_num) hden
  linarith
 have hlog27 : 1 < log (27 * D) := by
  apply (Real.lt_log_iff_exp_lt (by positivity : 0 < 27 * D)).2
  nlinarith [Real.exp_one_lt_d9]
 have hsigma : 0 < sourceSigma D d := by
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _)
   (Real.log_pos hlog27)
 have hden : 0 < log (log D) * sourceSigma D d := mul_pos hll hsigma
 refine ⟨q, hq, ?_⟩
 unfold caseISourceOrderCoefficient at hcoefMax ⊢
 calc
  A / (log (log D) * sourceSigma D d) ≤
    Amax / (log (log D) * sourceSigma D d) :=
   (div_le_div_iff_of_pos_right hden).2 hAAmax
  _ ≤ 1 - q.ρ := hcoefMax
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
variable [hPrimeSum : H2SievePrimeSumBound]
include hCutoffGeometry hPrimeSum
theorem exists_sigmaTwelve_internal_contraction_binderUniform_in_S
  {H : Section13HatLayers}
  {d Δ : ℝ}
  (hH : Section13HatSourceContract H)
  (hd1 : 1 < d) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
  ∃ D₀ : ℝ, 1 < D₀ ∧
   ∀ S : BoundingSieve,
   ∀ (C K : ℝ), 2 ≤ K → HasDimensionOneLocalProductBound S K → 0 ≤ C →
   ∀ (D N : ℕ) (s : ℝ) (z : ℕ), D₀ ≤ (D : ℝ) →
   0 < s →
   2 + (ErrorSign.ofDepth N).epsilon ≤ s →
   1 < sourceSigma (D : ℝ) d →
   s ≤ sourceSigma (D : ℝ) d →
   1 < (D : ℝ) →
   2 ≤ (D : ℝ) ^ (1 / s) →
   2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) →
   (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s) →
   z = ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ s →
   (∀ p ∈ S.prodPrimes.primeFactors,
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
    (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D) →
   (∀ p ∈ S.prodPrimes.primeFactors,
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
    (p : ℝ) < (D : ℝ) ^ (1 / s) →
    0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) →
   (∀ p ∈ S.prodPrimes.primeFactors,
    (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
    (p : ℝ) < (D : ℝ) ^ (1 / s) →
    Claim14_13PointwisePremise H N (D : ℝ) d Δ
     (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ))) →
   ∃ q : Lemma144StrictFactor,
    q.ρ = (1 + sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ) / 2 ∧
    sigmaTwelve S.prodPrimes.primeFactors S.nu
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ N D
      (sourceSigma (D : ℝ) d) s ≤
     sigma12ContractionMultiplier (sourceSigma (D : ℝ) d) Δ *
       sigma12InheritedBudget S H N D z C K d Δ s +
      sigma12EndpointRemainder S H N D z C K d Δ s
       (sourceSigma (D : ℝ) d) ∧
    sigmaTwelve S.prodPrimes.primeFactors S.nu
      (fun p => suzukiVProduct S (p : ℝ))
      (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
      (suzukiVProduct S (z : ℝ)) C K Δ N D
      (sourceSigma (D : ℝ) d) s ≤
     q.ρ * sigma12InheritedBudget S H N D z C K d Δ s +
      sigma12EndpointRemainder S H N D z C K d Δ s
       (sourceSigma (D : ℝ) d) := by
 obtain ⟨D₀, hD₀, h146⟩ :=
  eventually_claim14_6_full_internal_at_sourceSigma hH hd1 hΔ0 hΔ1
 refine ⟨D₀, hD₀, ?_⟩
 intro S C K hK hlocal hC D N s z hDlarge hs0 hsLower hσ1 hsσ hD hv2 hw2 hwv hz
  hthreshold hCeil hT h1413
 obtain ⟨_hi, hii, hiii⟩ := h146 (D : ℝ) hDlarge
 let σ : ℝ := sourceSigma (D : ℝ) d
 let a : ℝ := sigma12ContractionMultiplier σ Δ
 let A : ℝ := C * exp (sqrt K) * suzukiVProduct S (z : ℝ) *
  (log (D : ℝ)) ^ (-Δ)
 let B : ℝ := errorEnvelope H N (D : ℝ) d s
 let R : ℝ := (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
   (D : ℝ) d Δ s / log ((D : ℝ) ^ (1 / σ))) * (s / s)
 have h12 := sigmaTwelve_suzukiVProduct_le_qD_lemma8_7_natCeil_closed
  (S := S) (H := H) (β := (2 : ℝ)) (C := C) (K := K) (d := d) (Δ := Δ)
  (w := (D : ℝ) ^ (1 / σ)) (v := (D : ℝ) ^ (1 / s))
  (s := s) (τ := s) (σ := σ) (N := N) (D := D) (znat := z)
  hH.toSection13HatContract hD hv2 hw2 hwv le_rfl hz rfl rfl
  hthreshold hsσ hK hlocal (by simpa [σ] using hii) hC hΔ0.le
  (by simpa [σ] using hCeil) (by simpa [σ] using hT) (by simpa [σ] using h1413)
 have hint := hiii (ErrorSign.ofDepth N) s hsLower hsσ
 have hintScaled :
   (1 / s) * (∫ t in s..σ,
    qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤ a * B := by
  have hmul := mul_le_mul_of_nonneg_left hint.le (one_div_nonneg.mpr hs0.le)
  calc
   (1 / s) * (∫ t in s..σ,
     qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
     (1 / s) * (a * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by
      simpa [σ, a, sigma12ContractionMultiplier] using hmul
   _ = a * ((1 / s) * lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s) := by ring
   _ = a * B := by rw [one_div_mul_lambda_eq_errorEnvelope H hs0]
 have hA : 0 ≤ A := by
  dsimp [A]
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg hC (Real.exp_nonneg _)) (sieveDepthVolume_pos S (z : ℝ)).le)
   (Real.rpow_nonneg (Real.log_nonneg hD.le) _)
 have hraw :
   sigmaTwelve S.prodPrimes.primeFactors S.nu
     (fun p => suzukiVProduct S (p : ℝ))
     (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
     (suzukiVProduct S (z : ℝ)) C K Δ N D σ s ≤
    a * (A * B) + A * R := by
  apply h12.trans
  rw [show C * exp (sqrt K) * suzukiVProduct S (z : ℝ) *
    ((log (D : ℝ)) ^ (-Δ) *
     ((1 / s) * (∫ t in s..σ,
      qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
       (D : ℝ) d Δ s / log ((D : ℝ) ^ (1 / σ))) * (s / s))) =
    A * ((1 / s) * (∫ t in s..σ,
     qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) by
      dsimp [A, R]; ring]
  have hinside :
    (1 / s) * (∫ t in s..σ,
     qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R ≤
     a * B + R := add_le_add hintScaled (le_refl R)
  calc
   A * ((1 / s) * (∫ t in s..σ,
     qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) + R) ≤
     A * (a * B + R) := mul_le_mul_of_nonneg_left hinside hA
   _ = a * (A * B) + A * R := by ring
 obtain ⟨q, hq, haq⟩ := exists_sigma12_sameC_strictFactor hσ1 hΔ1
 have hB : 0 ≤ B := by
  apply errorEnvelope_nonneg H N hD hs0.le
  exact (hH.positive (ErrorSign.ofDepth N) s hs0).le
 have hbudget : 0 ≤ A * B := mul_nonneg hA hB
 refine ⟨q, by simpa [σ] using hq, ?_, ?_⟩
 ·
  simpa [σ, a, A, B, R, sigma12InheritedBudget,
   sigma12EndpointRemainder, mul_assoc] using hraw
 ·
  have hρ : a ≤ q.ρ := haq.le
  have hslack : a * (A * B) + A * R ≤ q.ρ * (A * B) + A * R := by
   exact add_le_add (mul_le_mul_of_nonneg_right hρ hbudget) le_rfl
  have hfinal := hraw.trans hslack
  simpa [σ, a, A, B, R, sigma12InheritedBudget,
   sigma12EndpointRemainder, mul_assoc] using hfinal
end
end
end
section
open scoped Classical
section
theorem exists_sourceLargeLog_fixedThreshold_of_source
  {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
  (D0 : ℝ) (hD0 : 0 < D0) :
  ∃ C1min : ℝ, 1 ≤ C1min ∧
   ∀ (C1 K D : ℝ), C1min ≤ C1 → 2 ≤ K → 0 < D →
    C1 * K ^ Θ < log D → D0 < D :=
 exists_sourceLargeLog_fixedThreshold hsrc.hTheta_pos D0 hD0
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Section13FiniteLayerHatUniform (H : Section13HatLayers) : Prop :=
 ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
  1 ≤ M →
  x ∈ KappaOneModel.parityDomain 2 M →
  x * finiteSourceLayer 1 2 M x ≤
   C * x ^ 2 * H.T (ErrorSign.ofDepth M) x
theorem finiteSourceLayer_le_uniform_mul_hat
  {H : Section13HatLayers}
  (hbridge : Section13FiniteLayerHatUniform H) :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ) (x : ℝ),
   1 ≤ M →
   0 < x →
   x ∈ KappaOneModel.parityDomain 2 M →
   finiteSourceLayer 1 2 M x ≤
    C * (x * H.T (ErrorSign.ofDepth M) x) := by
 obtain ⟨C, hC, hmajor⟩ := hbridge
 refine ⟨C, hC, ?_⟩
 intro M x hM hx hxdom
 apply le_of_mul_le_mul_left _ hx
 calc
  x * finiteSourceLayer 1 2 M x ≤
    C * x ^ 2 * H.T (ErrorSign.ofDepth M) x := hmajor M x hM hxdom
  _ = x * (C * (x * H.T (ErrorSign.ofDepth M) x)) := by ring
theorem finiteSourceLayer_pred_le_uniform_oppositeHat
  {H : Section13HatLayers}
  (hbridge : Section13FiniteLayerHatUniform H) :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) (s : ℝ),
   2 ≤ N →
   2 ≤ s →
   s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
   finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
    C * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
 obtain ⟨C, hC, hmajor⟩ := finiteSourceLayer_le_uniform_mul_hat hbridge
 refine ⟨C, hC, ?_⟩
 intro N s hN hs hsdom
 have hpred : 1 ≤ N - 1 := by omega
 have hx : 0 < s - 1 := by linarith
 have h := hmajor (N - 1) (s - 1) hpred hx hsdom
 rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ N)] at h
 exact h
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SuzukiFiniteContinuousLayers
private def finiteSourceRecursionIndices (N : ℕ) : Finset ℕ :=
 (Finset.Icc 2 N).filter (fun n => n % 2 = N % 2)
private lemma finiteSourceRecursionIntegrand_eq
  (β : ℝ) (N : ℕ) (t : ℝ) :
  (∑ n ∈ finiteSourceRecursionIndices N,
   suzukiLayer 1 β (n - 1) (t - 1)) =
   finiteSourceLayer 1 β (N - 1) (t - 1) := by
 classical
 unfold finiteSourceRecursionIndices finiteSourceLayer
 rw [← Finset.sum_filter]
 symm
 apply Finset.sum_bij (fun m _ => m + 1)
 ·
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  constructor <;> omega
 ·
  intro a ha b hb hab
  omega
 ·
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨n - 1, by omega, by omega⟩
 ·
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm
  congr 1
private lemma shifted_predecessor_continuousOn
  {n : ℕ} (hn : 2 ≤ n) {x B : ℝ}
  (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
  ContinuousOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Icc x B) := by
 have hc : ContinuousOn (suzukiLayer 1 2 (n - 1))
   (KappaOneModel.closedDomain 2 (n - 1)) := by
  apply (KappaOneModel.regular (by norm_num : (1 : ℝ) < 2) (n - 1)).continuous.congr
  intro s hs
  exact (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) s).symm
 apply hc.comp (continuous_id.sub continuous_const).continuousOn
 intro t ht
 rcases ht with ⟨hxt, htB⟩
 unfold KappaOneModel.closedDomain KappaOneModel.eps
 simp only [Set.mem_Ici]
 have hmod : (n - 1) % 2 = 1 - n % 2 := by omega
 rw [hmod]
 have hnmod : n % 2 ≤ 1 := by omega
 have hsumNat : n % 2 + (1 - n % 2) = 1 := by omega
 have hsum : ((n % 2 : ℕ) : ℝ) + ((1 - n % 2 : ℕ) : ℝ) = 1 := by
  exact_mod_cast hsumNat
 change 2 - ((1 - n % 2 : ℕ) : ℝ) ≤ t - 1
 linarith
private lemma shifted_predecessor_zero
  {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 2 + (n : ℝ) ≤ t) :
  suzukiLayer 1 2 (n - 1) (t - 1) = 0 := by
 apply suzukiLayer_eq_zero_of_le
 have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num
 rw [hcast]
 linarith
private lemma suzukiLayerNumerator_eq_sourceRecursion_of_two_le
  (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
  suzukiLayerNumerator 1 β n s =
   ∫ t in recursionLower β s n..(β + n),
    suzukiLayer 1 β (n - 1) (t - 1) := by
 exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
  β s hn
private lemma suzukiLayer_finite_tail
  {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
  (hx : 2 + ((n % 2 : ℕ) : ℝ) ≤ x) :
  IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
   x * suzukiLayer 1 2 n x =
    ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
 let B : ℝ := 2 + (n : ℝ)
 have hcompact := compact_tail_integral
  (shifted_predecessor_continuousOn hn (B := B) hx)
  (fun t ht => shifted_predecessor_zero hn ht)
 refine ⟨hcompact.1, ?_⟩
 have hxpos : 0 < x := by
  have : (0 : ℝ) ≤ ((n % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith
 have hlower : recursionLower 2 x n = min x B := by
  unfold recursionLower B sourceEpsilon
  have hepsNat : n % 2 ≤ 1 :=
   Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num : 0 < 2))
  have heps : ((n % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hepsNat
  have hmax : max x (2 + (n % 2 : ℕ)) = x := by
   apply max_eq_left
   linarith
  rw [hmax]
 rw [suzukiLayer_eq_inv_rpow_mul_numerator,
  show x ^ (1 : ℝ) = x by norm_num,
  ← mul_assoc, mul_inv_cancel₀ hxpos.ne', one_mul]
 rw [suzukiLayerNumerator_eq_sourceRecursion_of_two_le 2 x hn, hlower]
 exact hcompact.2.symm
private lemma finiteSourceLayer_eq_recursion_sum
  {N : ℕ} {x : ℝ}
  (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
  finiteSourceLayer 1 2 N x =
   ∑ n ∈ finiteSourceRecursionIndices N, suzukiLayer 1 2 n x := by
 classical
 unfold finiteSourceLayer finiteSourceRecursionIndices
 symm
 conv_rhs => rw [← Finset.sum_filter]
 apply Finset.sum_subset
 ·
  intro n hn
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
  exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
 ·
  intro n hn hnsmall
  simp only [Finset.mem_filter, Finset.mem_Icc] at hn
  have hn1 : n = 1 := by
   have : ¬ 2 ≤ n := by
    intro h2
    apply hnsmall
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨h2, hn.1.2⟩, hn.2⟩
   omega
  subst n
  apply suzukiLayer_eq_zero_of_le
  have hNodd : N % 2 = 1 := by omega
  rw [hNodd] at hx
  norm_num at hx
  norm_num
  linarith
theorem Lemma132FiniteTailIdentity_exactRecursionThreshold :
  ∀ (N : ℕ) (x : ℝ), 2 ≤ N →
   2 + ((N % 2 : ℕ) : ℝ) ≤ x →
   IntegrableOn (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) ∧
   x * finiteSourceLayer 1 2 N x =
    ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
 intro N x _hN hx
 let S := finiteSourceRecursionIndices N
 have hterm : ∀ n ∈ S,
   IntegrableOn (fun t => suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) ∧
    x * suzukiLayer 1 2 n x =
     ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
  intro n hn
  have hmem := Finset.mem_filter.mp hn
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hmem.1).1
  have hnpar : n % 2 = N % 2 := hmem.2
  apply suzukiLayer_finite_tail hn2
  rw [hnpar]
  exact hx
 have hsumInt : IntegrableOn
   (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) (Ioi x) :=
  integrable_finsetSum S (fun n hn => (hterm n hn).1)
 have hfun : (fun t => ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1)) =
   (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) := by
  funext t
  exact finiteSourceRecursionIntegrand_eq 2 N t
 have htargetInt : IntegrableOn
   (fun t => finiteSourceLayer 1 2 (N - 1) (t - 1)) (Ioi x) := by
  rwa [← hfun]
 refine ⟨htargetInt, ?_⟩
 rw [finiteSourceLayer_eq_recursion_sum hx, Finset.mul_sum]
 calc
  (∑ n ∈ S, x * suzukiLayer 1 2 n x) =
    ∑ n ∈ S, ∫ t in Ioi x, suzukiLayer 1 2 (n - 1) (t - 1) := by
     apply Finset.sum_congr rfl
     intro n hn
     exact (hterm n hn).2
  _ = ∫ t in Ioi x, ∑ n ∈ S, suzukiLayer 1 2 (n - 1) (t - 1) := by
     symm
     exact integral_finsetSum S (fun n hn => (hterm n hn).1)
  _ = ∫ t in Ioi x, finiteSourceLayer 1 2 (N - 1) (t - 1) := by
     apply integral_congr_ae
     filter_upwards [] with t
     exact finiteSourceRecursionIntegrand_eq 2 N t
end
end
section
open scoped Classical
open Set Filter Topology MeasureTheory intervalIntegral
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def lemma132HatTailSlack (H : Section13HatLayers) : ℝ :=
 ∫ t in Ioi (3 : ℝ), H.T .minus (t - 1)
theorem integral_Ioi_hatTailIntegrand_plus_three
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) ∧
   (∫ t in Ioi (3 : ℝ), hatTailIntegrand H .plus t) =
    weightedHat H .plus 3 := by
 let f : ℝ → ℝ := weightedHat H .plus
 let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .plus t
 have hTcont : ContinuousAt (H.T .plus) 3 :=
  (hH.continuous .plus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
 have hcont : ContinuousWithinAt f (Ici (3 : ℝ)) 3 := by
  exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
 have hderiv : ∀ x ∈ Ioi (3 : ℝ), HasDerivAt f (f' x) x := by
  intro x hx
  simpa [f, f', hatTailIntegrand, neg_mul] using
   hH.dde .plus x (by
    have hx' : 3 < x := hx
    norm_num [ErrorSign.epsilon]
    exact hx')
 have hnonpos : ∀ x ∈ Ioi (3 : ℝ), f' x ≤ 0 := by
  intro x hx
  have hx' : 3 < x := hx
  dsimp only [f', hatTailIntegrand]
  exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
   (hH.positive .minus (x - 1) (by linarith [hx'])).le)
 have hi : IntegrableOn f' (Ioi (3 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
   (by simpa only [f] using hH.weighted_tendsto_zero .plus)
 have htail : IntegrableOn (hatTailIntegrand H .plus) (Ioi (3 : ℝ)) := by
  have hineg := hi.neg
  change IntegrableOn (fun t => -f' t) (Ioi (3 : ℝ)) at hineg
  exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
 refine ⟨htail, ?_⟩
 have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
  (by simpa only [f] using hH.weighted_tendsto_zero .plus)
 simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
theorem integrableOn_lemma132HatTailSlack
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  IntegrableOn (fun t => H.T .minus (t - 1)) (Ioi (3 : ℝ)) := by
 have htail := (integral_Ioi_hatTailIntegrand_plus_three hH).1
 apply htail.mono'
 ·
  apply ContinuousOn.aestronglyMeasurable
  ·
   apply (hH.continuous .minus).comp
    (continuousOn_id.sub continuousOn_const)
   intro t ht
   have ht' : 3 < t := ht
   change 0 < t - 1
   linarith [ht']
  ·
   exact measurableSet_Ioi
 ·
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 3 < t := ht
  have hpos : 0 < H.T .minus (t - 1) :=
   hH.positive .minus (t - 1) (by linarith [ht'])
  rw [Real.norm_eq_abs, abs_of_pos hpos]
  dsimp only [hatTailIntegrand, ErrorSign.opposite]
  nlinarith [ht']
theorem lemma132HatTailSlack_pos
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  0 < lemma132HatTailSlack H := by
 let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
 have hu := integrableOn_lemma132HatTailSlack hH
 have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (3 : ℝ))] u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 3 < t := ht
  exact (hH.positive .minus (t - 1) (by linarith [ht'])).le
 rw [lemma132HatTailSlack]
 apply (integral_pos_iff_support_of_nonneg_ae hnonneg hu).2
 have hsubset : Ioc (3 : ℝ) 4 ⊆ Function.support u := by
  intro t ht
  exact ne_of_gt (hH.positive .minus (t - 1) (by linarith [ht.1]))
 calc
  0 < (volume.restrict (Ioi (3 : ℝ))) (Ioc 3 4) := by
   rw [Measure.restrict_apply measurableSet_Ioc]
   simp only [Ioc_inter_Ioi, max_eq_left (by norm_num : (3 : ℝ) ≤ 3)]
   rw [Real.volume_Ioc]
   norm_num
  _ ≤ (volume.restrict (Ioi (3 : ℝ))) (Function.support u) :=
   measure_mono hsubset
theorem lemma132_weightedHat_plus_three_endpoint_slack
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  IntegrableOn (fun t => (t - 1) * H.T .minus (t - 1)) (Ioi (3 : ℝ)) ∧
   (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) =
    weightedHat H .plus 3 - lemma132HatTailSlack H ∧
   weightedHat H .plus 3 - lemma132HatTailSlack H =
    1 - lemma132HatTailSlack H := by
 let u : ℝ → ℝ := fun t => H.T .minus (t - 1)
 let v : ℝ → ℝ := fun t => (t - 1) * H.T .minus (t - 1)
 have htail := integral_Ioi_hatTailIntegrand_plus_three hH
 have hu : IntegrableOn u (Ioi (3 : ℝ)) := integrableOn_lemma132HatTailSlack hH
 have hv : IntegrableOn v (Ioi (3 : ℝ)) := by
  have hd := htail.1.sub hu
  exact hd.congr (ae_of_all _ fun t => by
   dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
   ring)
 refine ⟨hv, ?_, ?_⟩
 ·
  have hadd := MeasureTheory.integral_add hv hu
  have hpoint : (fun t => v t + u t) = hatTailIntegrand H .plus := by
   funext t
   dsimp [v, u, hatTailIntegrand, ErrorSign.opposite]
   ring
  rw [hpoint] at hadd
  rw [lemma132HatTailSlack]
  dsimp only [v, u] at hadd ⊢
  linarith [htail.2]
 ·
  have hinit := hH.initial_plus 3 (by norm_num) (by norm_num)
  have hval : weightedHat H .plus 3 = 1 := by
   norm_num at hinit ⊢
   exact hinit
  rw [hval]
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SuzukiFiniteContinuousLayers
private lemma suzukiLayerNumerator_eq_sourceRecursion_of_two_le_m2
  (β s : ℝ) {n : ℕ} (hn : 2 ≤ n) :
  suzukiLayerNumerator 1 β n s =
   ∫ t in recursionLower β s n..(β + n),
    suzukiLayer 1 β (n - 1) (t - 1) := by
 exact SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
  β s hn
private lemma weighted_suzukiLayer_odd_lowStrip
  {n : ℕ} (hn : 3 ≤ n) (hodd : n % 2 = 1)
  {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
  x * suzukiLayer 1 2 n x = 3 * suzukiLayer 1 2 n 3 := by
 have hlowerx : recursionLower 2 x n = 3 := by
  unfold recursionLower sourceEpsilon
  rw [hodd]
  norm_num
  rw [max_eq_right hx3]
  apply min_eq_left
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
 have hlower3 : recursionLower 2 3 n = 3 := by
  unfold recursionLower sourceEpsilon
  rw [hodd]
  norm_num
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith
 have hnum : suzukiLayerNumerator 1 2 n x =
   suzukiLayerNumerator 1 2 n 3 := by
  rw [suzukiLayerNumerator_eq_sourceRecursion_of_two_le_m2 2 x (by omega),
   suzukiLayerNumerator_eq_sourceRecursion_of_two_le_m2 2 3 (by omega),
   hlowerx, hlower3]
 rw [suzukiLayer_eq_inv_rpow_mul_numerator,
  suzukiLayer_eq_inv_rpow_mul_numerator,
  show x ^ (1 : ℝ) = x by norm_num,
  show (3 : ℝ) ^ (1 : ℝ) = 3 by norm_num,
  ← mul_assoc, mul_inv_cancel₀ hx0.ne', one_mul,
  ← mul_assoc]
 norm_num [hnum]
private lemma weighted_suzukiLayer_one_lowStrip
  {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
  x * suzukiLayer 1 2 1 x = 3 - x := by
 rw [suzukiLayer_one]
 norm_num [baseLower, min_eq_left hx3, dPowDensity]
 field_simp
theorem finiteSourceLayer_odd_lowStrip_exact
  (N : ℕ) (x : ℝ) (hN : 3 ≤ N) (hodd : N % 2 = 1)
  (hx1 : 1 < x) (hx3 : x ≤ 3) :
  x * finiteSourceLayer 1 2 N x =
   (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := by
 classical
 have hx0 : 0 < x := by linarith
 have hbase := weighted_suzukiLayer_one_lowStrip hx0 hx3
 let S : Finset ℕ := Finset.Icc 1 N
 have hmem : 1 ∈ S := by
  simp [S]
  omega
 have hpoint : ∀ n ∈ S,
   x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
    (if n = 1 then 3 - x else 0) +
     3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
  intro n hn
  by_cases hn1 : n = 1
  ·
   subst n
   have hz : suzukiLayer 1 2 1 3 = 0 := by
    apply suzukiLayer_eq_zero_of_le
    norm_num
   simp only [Nat.one_mod, hodd, if_true, hz, mul_zero, add_zero]
   exact hbase
  ·
   by_cases hnpar : n % 2 = N % 2
   ·
    have hnodd : n % 2 = 1 := by omega
    have hnIcc : n ∈ Finset.Icc 1 N := hn
    have hn3 : 3 ≤ n := by
     have hn_ge_one : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
     omega
    simp only [hn1, if_false, zero_add, hnpar, if_true]
    exact weighted_suzukiLayer_odd_lowStrip hn3 hnodd hx0 hx3
   ·
    simp [hn1, hnpar]
 have hfirst : (∑ n ∈ S, if n = 1 then (3 - x) else 0) = 3 - x := by
  simp [hmem]
 unfold finiteSourceLayer
 change x * (∑ n ∈ S,
   if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0) =
  (3 - x) + 3 * (∑ n ∈ S,
   if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)
 rw [Finset.mul_sum]
 calc
  (∑ n ∈ S,
    x * (if n % 2 = N % 2 then suzukiLayer 1 2 n x else 0)) =
    ∑ n ∈ S, ((if n = 1 then 3 - x else 0) +
     3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0)) := by
   apply Finset.sum_congr rfl
   exact hpoint
  _ = (∑ n ∈ S, if n = 1 then 3 - x else 0) +
    ∑ n ∈ S, 3 * (if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
   rw [Finset.sum_add_distrib]
  _ = (3 - x) + 3 * (∑ n ∈ S,
    if n % 2 = N % 2 then suzukiLayer 1 2 n 3 else 0) := by
   rw [hfirst, Finset.mul_sum]
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma finiteSourceLayer_one_eq_suzukiLayer_one (x : ℝ) :
  finiteSourceLayer 1 2 1 x = suzukiLayer 1 2 1 x := by
 simp [finiteSourceLayer]
private lemma weighted_finiteSourceLayer_one_of_le_three
  {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 3) :
  x * finiteSourceLayer 1 2 1 x = 3 - x := by
 rw [finiteSourceLayer_one_eq_suzukiLayer_one]
 rw [suzukiLayer_one]
 norm_num [baseLower, min_eq_left hx3, dPowDensity]
 field_simp
theorem lemma132_base_one_direct_two
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 1 →
   x * finiteSourceLayer 1 2 1 x ≤
    2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by
 intro x hxdom
 have hx1 : 1 < x := by
  norm_num [KappaOneModel.parityDomain] at hxdom ⊢
  exact hxdom
 have hx0 : 0 < x := by linarith
 by_cases hx3 : x ≤ 3
 ·
  have hfinite := weighted_finiteSourceLayer_one_of_le_three hx0 hx3
  have hhat : x ^ 2 * H.T (ErrorSign.ofDepth 1) x = 1 := by
   have hi := hH.initial_plus x hx0 (by norm_num; exact hx3)
   norm_num [weightedHat] at hi ⊢
   exact hi
  rw [hfinite]
  calc
   3 - x ≤ 2 * 1 := by linarith
   _ = 2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
    congrArg (fun z : ℝ => 2 * z) hhat.symm
   _ = 2 * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
 ·
  have h3x : 3 ≤ x := le_of_not_ge hx3
  have hzero : finiteSourceLayer 1 2 1 x = 0 :=
   finiteSourceLayer_eq_zero_of_le 2 1 (by norm_num; exact h3x)
  rw [hzero, mul_zero]
  have hT0 : 0 ≤ H.T (ErrorSign.ofDepth 1) x :=
   (hH.positive _ x hx0).le
  positivity
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
private lemma pred_parityDomain_of_exact_threshold
  (N : ℕ) {x t : ℝ}
  (hN : 2 ≤ N) (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) (ht : t ∈ Ioi x) :
  t - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) := by
 change x < t at ht
 have hflip : (N - 1) % 2 = 1 - N % 2 := by omega
 have hmod : N % 2 = 0 ∨ N % 2 = 1 := by omega
 rcases hmod with hmod | hmod
 ·
  rw [hmod] at hx
  norm_num at hx
  unfold KappaOneModel.parityDomain
  rw [hflip, hmod]
  norm_num
  linarith
 ·
  rw [hmod] at hx
  norm_num at hx
  unfold KappaOneModel.parityDomain
  rw [hflip, hmod]
  norm_num
  linarith
private lemma integral_Ioi_hatTailIntegrand_minus_two
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) ∧
   (∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t) =
    weightedHat H .minus 2 := by
 let f : ℝ → ℝ := weightedHat H .minus
 let f' : ℝ → ℝ := fun t => -hatTailIntegrand H .minus t
 have hTcont : ContinuousAt (H.T .minus) 2 :=
  (hH.continuous .minus).continuousAt (isOpen_Ioi.mem_nhds (by norm_num))
 have hcont : ContinuousWithinAt f (Ici (2 : ℝ)) 2 := by
  exact ((continuousAt_id.pow 2).mul hTcont).continuousWithinAt
 have hderiv : ∀ x ∈ Ioi (2 : ℝ), HasDerivAt f (f' x) x := by
  intro x hx
  simpa [f, f', hatTailIntegrand, neg_mul] using
   hH.dde .minus x (by
    have hx' : 2 < x := hx
    norm_num [ErrorSign.epsilon]
    exact hx')
 have hnonpos : ∀ x ∈ Ioi (2 : ℝ), f' x ≤ 0 := by
  intro x hx
  have hx' : 2 < x := hx
  dsimp only [f', hatTailIntegrand]
  exact neg_nonpos.mpr (mul_nonneg (by linarith [hx'] : 0 ≤ x)
   (hH.positive .plus (x - 1) (by linarith [hx'])).le)
 have hi : IntegrableOn f' (Ioi (2 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonpos hcont hderiv hnonpos
   (by simpa only [f] using hH.weighted_tendsto_zero .minus)
 have htail : IntegrableOn (hatTailIntegrand H .minus) (Ioi (2 : ℝ)) := by
  have hineg := hi.neg
  change IntegrableOn (fun t => -f' t) (Ioi (2 : ℝ)) at hineg
  exact hineg.congr (ae_of_all _ fun t => by simp [f', hatTailIntegrand])
 refine ⟨htail, ?_⟩
 have h := integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv hnonpos
  (by simpa only [f] using hH.weighted_tendsto_zero .minus)
 simpa only [f', MeasureTheory.integral_neg, zero_sub, neg_inj] using h
private lemma shiftedHatTail_le_weightedHat
  {H : Section13HatLayers} (hH : Section13HatSourceContract H)
  (N : ℕ) (x : ℝ) (_hN : 2 ≤ N)
  (hx : 2 + ((N % 2 : ℕ) : ℝ) ≤ x) :
  IntegrableOn
    (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
    (Ioi x) ∧
   (∫ t in Ioi x,
     (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
    weightedHat H (ErrorSign.ofDepth N) x := by
 have hx2 : 2 ≤ x := by
  have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith
 have hshift_meas : AEStronglyMeasurable
   (fun t => (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1))
   (volume.restrict (Ioi x)) := by
  apply ContinuousOn.aestronglyMeasurable
  ·
   apply (continuousOn_id.sub continuousOn_const).mul
   apply (hH.continuous (ErrorSign.ofDepth N).opposite).comp
    (continuousOn_id.sub continuousOn_const)
   intro t ht
   change x < t at ht
   change 0 < t - 1
   linarith
  ·
   exact measurableSet_Ioi
 have norm_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
   ‖(t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)‖ ≤
    hatTailIntegrand H (ErrorSign.ofDepth N) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hxt : x < t := ht
  have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
   (hH.positive _ _ (by linarith)).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hT0)]
  dsimp only [hatTailIntegrand]
  exact mul_le_mul_of_nonneg_right (by linarith) hT0
 have point_bound : ∀ᵐ t ∂(volume.restrict (Ioi x)),
   (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1) ≤
    hatTailIntegrand H (ErrorSign.ofDepth N) t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have hxt : x < t := ht
  have hT0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (t - 1) :=
   (hH.positive _ _ (by linarith)).le
  dsimp only [hatTailIntegrand]
  exact mul_le_mul_of_nonneg_right (by linarith) hT0
 rcases Nat.even_or_odd N with hEven | hOdd
 ·
  have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hEven
  by_cases hxeq : x = 2
  ·
   subst x
   rw [hsign]
   rcases integral_Ioi_hatTailIntegrand_minus_two hH with ⟨hHatInt, hHatEq⟩
   have hShiftInt : IntegrableOn
     (fun t => (t - 1) * H.T .plus (t - 1)) (Ioi (2 : ℝ)) := by
    apply hHatInt.mono'
    ·
     simpa [hsign, ErrorSign.opposite] using hshift_meas
    ·
     simpa [hsign, ErrorSign.opposite] using norm_bound
   refine ⟨hShiftInt, ?_⟩
   calc
    (∫ t in Ioi (2 : ℝ), (t - 1) * H.T .plus (t - 1)) ≤
      ∫ t in Ioi (2 : ℝ), hatTailIntegrand H .minus t :=
     MeasureTheory.integral_mono_ae hShiftInt hHatInt (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hT0 : 0 ≤ H.T .plus (t - 1) :=
       (hH.positive _ _ (by linarith [show (2 : ℝ) < t from ht])).le
      dsimp only [hatTailIntegrand, ErrorSign.opposite]
      exact mul_le_mul_of_nonneg_right
       (by linarith [show (2 : ℝ) < t from ht]) hT0)
    _ = weightedHat H .minus 2 := hHatEq
  ·
   have hxgt : 2 < x := lt_of_le_of_ne hx2 (Ne.symm hxeq)
   have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
    rw [hsign]
    norm_num [ErrorSign.epsilon]
    exact hxgt
   have hHatInt := integrableOn_hatTailIntegrand_Ioi
    hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
   have hShiftInt := hHatInt.mono' hshift_meas norm_bound
   refine ⟨hShiftInt, ?_⟩
   calc
    (∫ t in Ioi x,
      (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
      ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
     MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
    _ = weightedHat H (ErrorSign.ofDepth N) x :=
     integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
 ·
  have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
  have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hOdd
  rw [hmod] at hx
  norm_num at hx
  by_cases hx3 : x = 3
  ·
   subst x
   rw [hsign]
   rcases lemma132_weightedHat_plus_three_endpoint_slack hH with ⟨hInt, hEq, _⟩
   refine ⟨by simpa only [ErrorSign.opposite] using hInt, ?_⟩
   change (∫ t in Ioi (3 : ℝ), (t - 1) * H.T .minus (t - 1)) ≤
    weightedHat H .plus 3
   rw [hEq]
   exact sub_le_self _ (lemma132HatTailSlack_pos hH).le
  ·
   have hxgt : 3 < x := lt_of_le_of_ne hx (Ne.symm hx3)
   have htailCond : 2 + (ErrorSign.ofDepth N).epsilon < x := by
    rw [hsign]
    norm_num [ErrorSign.epsilon]
    exact hxgt
   have hHatInt := integrableOn_hatTailIntegrand_Ioi
    hH.toSection13HatContract (ErrorSign.ofDepth N) htailCond
   have hShiftInt := hHatInt.mono' hshift_meas norm_bound
   refine ⟨hShiftInt, ?_⟩
   calc
    (∫ t in Ioi x,
      (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) ≤
      ∫ t in Ioi x, hatTailIntegrand H (ErrorSign.ofDepth N) t :=
     MeasureTheory.integral_mono_ae hShiftInt hHatInt point_bound
    _ = weightedHat H (ErrorSign.ofDepth N) x :=
     integral_Ioi_hatTailIntegrand hH.toSection13HatContract _ htailCond
theorem lemma132_finiteLayerHatUniform_slack
  {H : Section13HatLayers}
  (hH : Section13HatSourceContract H) :
  Section13FiniteLayerHatUniform H := by
 let δ : ℝ := lemma132HatTailSlack H
 let C : ℝ := max 2 (2 / δ)
 have hδ : 0 < δ := lemma132HatTailSlack_pos hH
 have hC2 : 2 ≤ C := le_max_left _ _
 have hC1 : 1 ≤ C := by linarith
 have hC0 : 0 ≤ C := by linarith
 have hCδ : 2 ≤ C * δ := by
  calc
   2 = (2 / δ) * δ := by field_simp
   _ ≤ C * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
 refine ⟨C, hC1, ?_⟩
 intro N
 induction N using Nat.strong_induction_on with
 | h N ih =>
   intro x hN hxdom
   by_cases hN1 : N = 1
   ·
    subst N
    have hbase := lemma132_base_one_direct_two hH x hxdom
    have hx1 : 1 < x := by
     change 2 - 1 < x at hxdom
     norm_num at hxdom
     exact hxdom
    have hweight0 : 0 ≤ x ^ 2 * H.T (ErrorSign.ofDepth 1) x :=
     mul_nonneg (sq_nonneg x) (hH.positive _ x (by linarith)).le
    calc
     x * finiteSourceLayer 1 2 1 x ≤
       2 * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) := by
        simpa only [mul_assoc] using hbase
     _ ≤ C * (x ^ 2 * H.T (ErrorSign.ofDepth 1) x) :=
      mul_le_mul_of_nonneg_right hC2 hweight0
     _ = C * x ^ 2 * H.T (ErrorSign.ofDepth 1) x := by ring
   ·
    have hN2 : 2 ≤ N := by omega
    have hpred : 1 ≤ N - 1 := by omega
    have hsignPred : ErrorSign.ofDepth (N - 1) =
      (ErrorSign.ofDepth N).opposite :=
     ErrorSign.ofDepth_pred_eq_opposite (by omega)
    have predecessor_bound (y : ℝ)
      (hy : 2 + ((N % 2 : ℕ) : ℝ) ≤ y) :
      ∀ t ∈ Ioi y,
       finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
        C * ((t - 1) *
         H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
     intro t ht
     have htdom := pred_parityDomain_of_exact_threshold N hN2 hy ht
     have hIH := ih (N - 1) (by omega) (t - 1) hpred htdom
     rw [hsignPred] at hIH
     have ht1 : 0 < t - 1 := by
      have hmod0 : (0 : ℝ) ≤ ((N % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      change y < t at ht
      linarith
     apply le_of_mul_le_mul_left _ ht1
     calc
      (t - 1) * finiteSourceLayer 1 2 (N - 1) (t - 1) ≤
        C * (t - 1) ^ 2 *
         H.T (ErrorSign.ofDepth N).opposite (t - 1) := hIH
      _ = (t - 1) *
        (C * ((t - 1) *
         H.T (ErrorSign.ofDepth N).opposite (t - 1))) := by ring
    have high_bound : ∀ y : ℝ,
      2 + ((N % 2 : ℕ) : ℝ) ≤ y →
      y * finiteSourceLayer 1 2 N y ≤
       C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
     intro y hy
     rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N y hN2 hy with
      ⟨hFinInt, hFinTail⟩
     rcases shiftedHatTail_le_weightedHat hH N y hN2 hy with
      ⟨hShiftInt, hShiftTail⟩
     have hpoint := predecessor_bound y hy
     have hIntegral :
       (∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
        ∫ t in Ioi y,
         C * ((t - 1) *
          H.T (ErrorSign.ofDepth N).opposite (t - 1)) := by
      apply MeasureTheory.integral_mono_ae hFinInt (hShiftInt.const_mul C)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact hpoint t ht
     rw [MeasureTheory.integral_const_mul] at hIntegral
     calc
      y * finiteSourceLayer 1 2 N y =
        ∫ t in Ioi y, finiteSourceLayer 1 2 (N - 1) (t - 1) := hFinTail
      _ ≤ C * (∫ t in Ioi y,
         (t - 1) * H.T (ErrorSign.ofDepth N).opposite (t - 1)) := hIntegral
      _ ≤ C * weightedHat H (ErrorSign.ofDepth N) y := by
       exact mul_le_mul_of_nonneg_left hShiftTail hC0
      _ = C * y ^ 2 * H.T (ErrorSign.ofDepth N) y := by
       rw [weightedHat]
       ring
    rcases Nat.even_or_odd N with hEven | hOdd
    ·
     have hmod : N % 2 = 0 := Nat.even_iff.mp hEven
     apply high_bound x
     unfold KappaOneModel.parityDomain at hxdom
     rw [hmod] at hxdom ⊢
     norm_num at hxdom ⊢
     exact hxdom
    ·
     have hmod : N % 2 = 1 := Nat.odd_iff.mp hOdd
     by_cases hx3 : x ≤ 3
     ·
      have hx1 : 1 < x := by
       unfold KappaOneModel.parityDomain at hxdom
       rw [hmod] at hxdom
       norm_num at hxdom
       exact hxdom
      have hsource := finiteSourceLayer_odd_lowStrip_exact
       N x (by omega) hmod hx1 hx3
      rcases Lemma132FiniteTailIdentity_exactRecursionThreshold N 3 hN2
        (by rw [hmod]; norm_num) with ⟨hFinInt3, hFinTail3⟩
      rcases lemma132_weightedHat_plus_three_endpoint_slack hH with
       ⟨hShiftInt3, hShiftEq3, hWeightEq3⟩
      have hpoint3 := predecessor_bound 3 (by rw [hmod]; norm_num)
      have hIntegral3 :
        (∫ t in Ioi (3 : ℝ), finiteSourceLayer 1 2 (N - 1) (t - 1)) ≤
         ∫ t in Ioi (3 : ℝ),
          C * ((t - 1) * H.T .minus (t - 1)) := by
       apply MeasureTheory.integral_mono_ae hFinInt3
        (hShiftInt3.const_mul C)
       filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
       simpa [ErrorSign.ofDepth_of_odd hOdd, ErrorSign.opposite] using hpoint3 t ht
      rw [MeasureTheory.integral_const_mul, hShiftEq3, hWeightEq3] at hIntegral3
      have hAtThreeSlack :
        3 * finiteSourceLayer 1 2 N 3 ≤ C * (1 - δ) := by
       rw [hFinTail3]
       simpa [δ] using hIntegral3
      have hsign : ErrorSign.ofDepth N = .plus :=
       ErrorSign.ofDepth_of_odd hOdd
      have hhatx := hH.initial_plus x (by linarith) (by norm_num; exact hx3)
      have hweightedx : x ^ 2 * H.T .plus x = 1 := by
       norm_num [weightedHat] at hhatx ⊢
       exact hhatx
      calc
       x * finiteSourceLayer 1 2 N x =
         (3 - x) + 3 * finiteSourceLayer 1 2 N 3 := hsource
       _ ≤ (3 - x) + C * (1 - δ) := add_le_add (le_refl _) hAtThreeSlack
       _ ≤ 2 + C * (1 - δ) := by linarith
       _ ≤ C := by nlinarith
       _ = C * (x ^ 2 * H.T .plus x) := by rw [hweightedx, mul_one]
       _ = C * x ^ 2 * H.T (ErrorSign.ofDepth N) x := by rw [hsign]; ring
     ·
      apply high_bound x
      rw [hmod]
      norm_num
      exact le_of_not_ge hx3
end
end
section
open scoped Classical
open Set Filter Topology MeasureTheory intervalIntegral
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
open BridgeAssembly
open Section10CanonicalXi
noncomputable def proposition131iiiReverseRatio
  (H : Section13HatLayers) (sign : ErrorSign) (s : ℝ) : ℝ :=
 H.T sign.opposite (s - 1) / H.T sign s
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Set Filter Topology MeasureTheory intervalIntegral
namespace SwitchingPrinciple.SuzukiLemma144KappaOne
class _root_.H2SieveReverseRatioBound : Prop where
 bound
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
   2 ≤ s → s ≤ σ →
   proposition131iiiReverseRatio H sign s ≤
    C * (σ * log (exp 1 * σ))
section
variable [hRatio : H2SieveReverseRatioBound]
include hRatio
theorem proposition131iii_uniform_reverse_adjacent_ratio_of_source
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (sign : ErrorSign) (s σ : ℝ),
   2 ≤ s → s ≤ σ →
   proposition131iiiReverseRatio H sign s ≤
    C * (σ * log (exp 1 * σ)) := hRatio.bound hH
end
end SwitchingPrinciple.SuzukiLemma144KappaOne
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseISigma12QDFixedFactor
  (H : Section13HatLayers) (N : ℕ) (Δ s : ℝ) : ℝ :=
 (s / (s - 1)) ^ Δ *
  (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
   H.T (ErrorSign.ofDepth N) s)
theorem caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
  {H : Section13HatLayers} (hH : Section13HatContract H 2)
  (N : ℕ) {D d Δ s : ℝ} (hD : 1 < D) (hs : 2 ≤ s) :
  qD H (ErrorSign.ofDepth N).opposite D d Δ s ≤
   caseISigma12QDFixedFactor H N Δ s * errorEnvelope H N D d s := by
 let sign := ErrorSign.ofDepth N
 have hs0 : 0 < s := by linarith
 have hsm0 : 0 < s - 1 := by linarith
 have hlog : 0 < log D := Real.log_pos hD
 have hbase : 1 ≤ 1 + s ^ d / log D := by
  have hz : 0 ≤ s ^ d / log D :=
   div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
  linarith
 have hbase0 : 0 ≤ 1 + s ^ d / log D := zero_le_one.trans hbase
 have hpow :
   (1 + s ^ d / log D) ^ (s - 1) ≤
    (1 + s ^ d / log D) ^ s := by
  exact Real.rpow_le_rpow_of_exponent_le hbase (by linarith)
 have hTcur : 0 < H.T sign s := hH.positive sign s hs0
 have hTcur_ne : H.T (ErrorSign.ofDepth N) s ≠ 0 := by
  simpa [sign] using hTcur.ne'
 have hTdelay : 0 ≤ H.T sign.opposite (s - 1) :=
  (hH.positive sign.opposite (s - 1) hsm0).le
 have hratio : 0 ≤ (s / (s - 1)) ^ Δ :=
  Real.rpow_nonneg (div_nonneg hs0.le hsm0.le) _
 have hcore :
   (1 + s ^ d / log D) ^ (s - 1) * (s - 1) ≤
    (1 + s ^ d / log D) ^ s * s := by
  calc
   (1 + s ^ d / log D) ^ (s - 1) * (s - 1) ≤
     (1 + s ^ d / log D) ^ s * (s - 1) :=
    mul_le_mul_of_nonneg_right hpow hsm0.le
   _ ≤ (1 + s ^ d / log D) ^ s * s :=
    mul_le_mul_of_nonneg_left (by linarith)
     (Real.rpow_nonneg hbase0 s)
 unfold qD errorEnvelope Section13HatLayers.kappaHat
 dsimp [caseISigma12QDFixedFactor, sign]
 norm_num [Real.rpow_one]
 have hscaled := mul_le_mul_of_nonneg_right hcore (mul_nonneg hTdelay hratio)
 calc
  (1 + s ^ d / log D) ^ (s - 1) * (s - 1) *
     H.T (ErrorSign.ofDepth N).opposite (s - 1) *
     (s / (s - 1)) ^ Δ =
    ((1 + s ^ d / log D) ^ (s - 1) * (s - 1)) *
     (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
      (s / (s - 1)) ^ Δ) := by ring
  _ ≤ ((1 + s ^ d / log D) ^ s * s) *
     (H.T (ErrorSign.ofDepth N).opposite (s - 1) *
      (s / (s - 1)) ^ Δ) := hscaled
  _ = ((s / (s - 1)) ^ Δ *
     (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
      H.T (ErrorSign.ofDepth N) s)) *
     ((1 + s ^ d / log D) ^ s * s *
      H.T (ErrorSign.ofDepth N) s) := by
   have hcancel :
     (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
       H.T (ErrorSign.ofDepth N) s) *
      H.T (ErrorSign.ofDepth N) s =
     H.T (ErrorSign.ofDepth N).opposite (s - 1) :=
    div_mul_cancel₀ _ hTcur_ne
   rw [show ((s / (s - 1)) ^ Δ *
       (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
        H.T (ErrorSign.ofDepth N) s)) *
      ((1 + s ^ d / log D) ^ s * s *
       H.T (ErrorSign.ofDepth N) s) =
     ((1 + s ^ d / log D) ^ s * s * (s / (s - 1)) ^ Δ) *
      ((H.T (ErrorSign.ofDepth N).opposite (s - 1) /
        H.T (ErrorSign.ofDepth N) s) *
       H.T (ErrorSign.ofDepth N) s) by ring, hcancel]
   ring
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SuzukiFiniteContinuousLayers SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseI1423_endpoint_sigma11_bound
  (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
  (N D : ℕ) (s : ℝ)
  (hC : 0 < C) (hD : 0 < (D : ℝ))
  (hlog : 0 < log (D : ℝ))
  (hll : 0 < log (log (D : ℝ)))
  (hσ0 : 0 < sourceSigma (D : ℝ) d)
  (hL : 0 ≤ L) (hR : 0 ≤ R)
  (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
  (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
   L * R * (sourceSigma (D : ℝ) d *
    log (exp 1 * sourceSigma (D : ℝ) d)) *
     errorEnvelope H N (D : ℝ) d s)
  (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
   log (exp 1 * sourceSigma (D : ℝ) d) *
    log (log (D : ℝ)) ≤ (log (D : ℝ)) ^ (1 - Δ))
  (hpowe : (log (D : ℝ)) ^ (-Δ) * log (D : ℝ) =
   (log (D : ℝ)) ^ (1 - Δ)) :
  caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
    (sourceSigma (D : ℝ) d) ≤
   (6 * L * R / (C * exp √K)) *
    caseI1423RemainderUnit
     (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
     (D : ℝ) (sourceSigma (D : ℝ) d) := by
 unfold caseI1423Sigma11Endpoint caseI1423RemainderUnit sigma12InheritedBudget
 have hCutoffLog : log ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
   log (D : ℝ) / sourceSigma (D : ℝ) d :=
  log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) hD
 rw [hCutoffLog]
 have hnorm : K ^ 2 * sourceSigma (D : ℝ) d ^ 2 *
   log (exp 1 * sourceSigma (D : ℝ) d) / log (D : ℝ) ≤
   (log (D : ℝ)) ^ (-Δ) /
    (log (log (D : ℝ)) * sourceSigma (D : ℝ) d) := by
  exact h2Sieve_endpoint_sigma11_normalization _ _ _ _ _ _ hlog hll hσ0
   hscalarMul hpowe
 exact endpoint_sigma11_core _ _ _ _ _ _ _ _ _ _ _ _ _
  hlog hσ0 hC (Real.exp_pos _) hll
  (sieveDepthVolume_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)).le
  hL hR hE0 htransport hnorm
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
open SuzukiLemma144Equation1410
theorem sigmaEleven_eq_lemmaEightSevenPrimeSum
  (S : BoundingSieve) (β σ τ w v : ℝ) (N D z : ℕ)
  (hw : w = (D : ℝ) ^ (1 / σ))
  (hv : v = (D : ℝ) ^ (1 / τ))
  (hvz : v ≤ (z : ℝ)) :
  sigmaEleven (suzukiSupportedBelow S z) S.nu
    (fun p => suzukiVProduct S p) (suzukiVProduct S z)
    β N D σ τ =
   suzukiVProduct S z *
    suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v (z : ℝ)
     (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
 exact SuzukiLemma144Equation1410.sigmaEleven_eq_suzukiLemmaEightSevenPrimeSum
  S β σ τ w v N D z hw hv hvz
theorem sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
  (S : BoundingSieve) (β σ τ w v r : ℝ) (N D z : ℕ)
  (hw : w = (D : ℝ) ^ (1 / σ))
  (hv : v = (D : ℝ) ^ (1 / τ))
  (hvr : v ≤ r) (hz : z = ⌈r⌉₊) :
  sigmaEleven (suzukiSupportedBelow S z) S.nu
    (fun p => suzukiVProduct S p) (suzukiVProduct S z)
    β N D σ τ =
   suzukiVProduct S z *
    suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
     (fun t => finiteSourceLayer 1 β (N - 1) (t - 1)) := by
 have hrz : r ≤ (z : ℝ) :=
  (Nat.le_ceil r).trans_eq (congrArg Nat.cast hz).symm
 rw [sigmaEleven_eq_lemmaEightSevenPrimeSum S β σ τ w v N D z hw hv
  (hvr.trans hrz)]
 apply congrArg (fun x : ℝ => suzukiVProduct S z * x)
 classical
 unfold suzukiLemmaEightSevenPrimeSum
 apply Finset.sum_congr rfl
 intro p hp
 have hcarrier :
   S.prodPrimes.primeFactors.filter
     (fun q : ℕ => p ≤ q ∧ (q : ℝ) < (z : ℝ)) =
    S.prodPrimes.primeFactors.filter
     (fun q : ℕ => p ≤ q ∧ (q : ℝ) < r) := by
  ext q
  simp only [Finset.mem_filter]
  rw [Nat.cast_lt, hz, Nat.lt_ceil]
 rw [hcarrier]
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
  {S : BoundingSieve} {β s τ σ K : ℝ} {N D z : ℕ}
  (hβ : 1 < β)
  (hsdom : s ∈ KappaOneModel.parityDomain β N)
  (hτdom : τ - 1 ∈ KappaOneModel.parityDomain β (N - 1))
  (hsτ : s ≤ τ) (hτσ : τ ≤ σ)
  (hD : 1 < (D : ℝ))
  (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
  (hv2 : 2 ≤ (D : ℝ) ^ (1 / τ))
  (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
  (hwv : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / τ))
  (hvroot : (D : ℝ) ^ (1 / τ) ≤ (D : ℝ) ^ (1 / s))
  (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  sigmaEleven (suzukiSupportedBelow S z) S.nu
    (fun p => suzukiVProduct S p) (suzukiVProduct S z)
    β N D σ τ ≤
   suzukiVProduct S z * finiteSourceLayer 1 β N s +
    suzukiVProduct S z *
     ((6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) (τ - 1) /
      log ((D : ℝ) ^ (1 / σ))) * (τ / s)) := by
 let w : ℝ := (D : ℝ) ^ (1 / σ)
 let v : ℝ := (D : ℝ) ^ (1 / τ)
 let r : ℝ := (D : ℝ) ^ (1 / s)
 have h87 := sigma11_finiteSourceLayer_lemma8_7
  (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
  (s := s) (τ := τ) (σ := σ) (K := K) (β := β) (N := N)
  hβ hτdom hτσ hD hroot2 hv2 hw2 hwv hvroot rfl rfl rfl hK hlocal
 have hmain := Sigma11FiniteLayerMajorization hβ hsdom hτdom hsτ hτσ
 have hprime := h87.trans (add_le_add hmain le_rfl)
 have hscale := mul_le_mul_of_nonneg_left hprime (sieveDepthVolume_pos S z).le
 rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
  S β σ τ w v r N D z rfl rfl hvroot (by simpa [r] using hz)]
 simpa only [w, mul_add, mul_assoc] using hscale
end
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
noncomputable def lemma144RealTau (D : ℕ) (s : ℝ) : ℝ :=
 max s ((1 - log 2 / log (D : ℝ))⁻¹)
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
theorem lemma144_realTau_eq_s_of_caseI
  {D : ℕ} {s : ℝ} (hD : 4 ≤ D) (hs : 2 ≤ s) :
  lemma144RealTau D s = s := by
 unfold lemma144RealTau
 exact max_eq_left ((lemma144_correctedBranch_le_two hD).trans hs)
theorem lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
  (S : BoundingSieve) {N D z : ℕ} {s : ℝ}
  (hD : 4 ≤ D) (hs : 2 ≤ s)
  (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊) :
  suzukiSigmaTwo S N D z
   ((D : ℝ) ^ (1 / lemma144RealTau D s)) = 0 := by
 classical
 have htau : lemma144RealTau D s = s :=
  lemma144_realTau_eq_s_of_caseI hD hs
 unfold suzukiSigmaTwo
 apply Finset.sum_eq_zero
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 have hpz : p < z := (Finset.mem_filter.mp hp'.1).2
 have hproot : (p : ℝ) < (D : ℝ) ^ (1 / s) :=
  (lemma144_nat_lt_z_iff_lt_root hD hz).1 hpz
 have hrootp : (D : ℝ) ^ (1 / s) ≤ (p : ℝ) := by
  simpa [htau] using hp'.2
 exact False.elim ((not_le_of_gt hproot) hrootp)
end
end
section
open scoped Classical
open Finset Set
namespace SwitchingPrinciple
namespace SuzukiLemma144Equation1410
open SuzukiFiniteContinuousLayers
open SuzukiFiniteContinuousLayers.KappaOneModel
def CarrierQuotientThresholdGeometry
  (support : Finset ℕ) (D Dmin : ℕ) (σ τ : ℝ) : Prop :=
 ∀ p ∈ sigmaOneCarrier support D σ τ, Dmin * p ≤ D
theorem recursiveCoordinate_power_identity
  {D p : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ D ⌈/⌉ p) :
  (((D ⌈/⌉ p : ℕ) : ℝ) ^ (1 / recursiveCoordinate D p) = (p : ℝ)) := by
 have hpR : (0 : ℝ) < (p : ℝ) := by positivity
 have hqR : (0 : ℝ) < ((D ⌈/⌉ p : ℕ) : ℝ) := by positivity
 have hlogp : log (p : ℝ) ≠ 0 :=
  ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < p by omega)))
 have hlogq : log ((D ⌈/⌉ p : ℕ) : ℝ) ≠ 0 :=
  ne_of_gt (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)))
 rw [Real.rpow_def_of_pos hqR, recursiveCoordinate]
 field_simp [hlogp, hlogq]
 rw [Real.exp_log hpR]
theorem parityDomain_mono {β : ℝ} {n : ℕ} {x y : ℝ}
  (hx : x ∈ KappaOneModel.parityDomain β n) (hxy : x ≤ y) :
  y ∈ KappaOneModel.parityDomain β n := by
 exact MathlibNt.SieveTheory.SwitchingPrinciple.parityDomain_upperClosed hx hxy
end SuzukiLemma144Equation1410
end SwitchingPrinciple
end
section
open scoped Classical
open Filter Finset Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
structure CaseIPreThresholdGeometryPacket
  (D : ℕ) (d s : ℝ) : Prop where
 hD4 : 4 ≤ D
 hsigma : 1 < sourceSigma (D : ℝ) d
 hpowerSigma : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)
 hpowerS : 2 ≤ (D : ℝ) ^ (1 / s)
 hpowerOrder :
  (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (D : ℝ) ^ (1 / s)
theorem exists_caseI_preThreshold_geometry_packet
  (d : ℝ) (hd : 1 < d) :
  ∃ D0 : ℝ, 1 < D0 ∧
   ∀ (D _N : ℕ), D0 ≤ (D : ℝ) →
   ∀ s : ℝ, 2 ≤ s → s ≤ sourceSigma (D : ℝ) d →
    CaseIPreThresholdGeometryPacket D d s := by
 obtain ⟨Dσ, hDσ, hσ⟩ :=
  exists_sourceSigma_geometry_threshold d hd
 let D0 : ℝ := max Dσ 4
 refine ⟨D0, hDσ.trans_le (le_max_left _ _), ?_⟩
 intro D N hD s hs hsσ
 have hDσD : Dσ ≤ (D : ℝ) := (le_max_left Dσ 4).trans hD
 have hD4R : (4 : ℝ) ≤ (D : ℝ) := (le_max_right Dσ 4).trans hD
 have hD4 : 4 ≤ D := by exact_mod_cast hD4R
 obtain ⟨hσ3aux, _hroot, hpowσaux⟩ := hσ (D : ℝ) hDσD
 have hσ3 : 3 ≤ sourceSigma (D : ℝ) d := by
  simpa [sourceSigma] using hσ3aux
 have hpowσ : 2 ≤ (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) := by
  simpa [sourceSigma] using hpowσaux
 have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
 have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) hs
 have horder := rpow_one_div_mono_of_le hD1 hs0 hsσ
 exact {
  hD4 := hD4
  hsigma := (by linarith : 1 < sourceSigma (D : ℝ) d)
  hpowerSigma := hpowσ
  hpowerS := hpowσ.trans horder
  hpowerOrder := horder }
end
end
section
open Set
namespace SwitchingPrinciple
namespace SuzukiLemma144KappaOne
open SuzukiFiniteContinuousLayers
theorem errorEnvelope_eq_lambda_div_internal
  (H : Section13HatLayers) {N : ℕ} {D d s : ℝ} (hs : 0 < s) :
  errorEnvelope H N D d s =
   lambda H (ErrorSign.ofDepth N) D d 0 s / s := by
 exact errorEnvelope_eq_lambda_div H hs
theorem errorEnvelope_antitoneOn_of_claim14_6_internal
  {H : Section13HatLayers} {β D d σ : ℝ} (N : ℕ)
  (hH : Section13HatContract H β) (hD : 1 < D)
  (hi : Claim14_6_MonotoneLambdaPremise H D d σ) :
  AntitoneOn (errorEnvelope H N D d)
   (Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) := by
 exact errorEnvelope_antitoneOn_of_claim14_6 N hH hD hi
theorem errorEnvelope_endpoint_le_of_claim14_6
  {H : Section13HatLayers} {β D d σ s : ℝ} {N : ℕ}
  (hH : Section13HatContract H β) (hD : 1 < D)
  (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
  (hs : s ∈ Icc (H.betaHat + (ErrorSign.ofDepth N).epsilon) σ) :
  errorEnvelope H N D d σ ≤ errorEnvelope H N D d s := by
 have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
 exact hanti hs ⟨hs.1.trans hs.2, le_rfl⟩ hs.2
end SuzukiLemma144KappaOne
end SwitchingPrinciple
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem perturbation_div_antitoneOn_lowStrip
  {D d : ℝ} (hd : 0 ≤ d) (hD : 1 < D)
  (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * log D) :
  AntitoneOn (fun t : ℝ => perturbation D d 0 t / t) (Icc 1 3) := by
 have hlog : 0 < log D := Real.log_pos hD
 apply antitoneOn_of_deriv_nonpos (convex_Icc (1 : ℝ) 3)
 ·
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
   (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').continuousAt.continuousWithinAt
 ·
  intro t ht
  have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
  exact ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
   (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
 ·
  intro t ht
  have htI : t ∈ Icc (1 : ℝ) 3 := interior_subset ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htI.1
  have hslope := perturbationSlope_le (D := D) (d := d) (ε := 0)
   (t := t) (σ := 3) hlog hd htI.1 htI.2 (by norm_num) (by norm_num)
  have hslopeThird : perturbationSlope D d 0 t ≤ (1 / 3 : ℝ) := by
   apply hslope.trans
   rw [div_le_iff₀ hlog]
   simpa only [show (3 + 1 : ℝ) = 4 by norm_num] using hlarge
  have hthirdInv : (1 / 3 : ℝ) ≤ 1 / t := by
   rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) ht0]
   nlinarith [htI.2]
  have hP0 : 0 ≤ perturbation D d 0 t := by
   apply Real.rpow_nonneg
   have hz : 0 ≤ t ^ d / log D :=
    div_nonneg (Real.rpow_nonneg ht0.le _) hlog.le
   simpa [perturbation] using (show 0 ≤ 1 + t ^ d / log D by linarith)
  have hderiv := ((hasDerivAt_perturbation (D := D) (d := d) (ε := 0) hlog
   (by simpa using ht0)).div (hasDerivAt_id t) ht0.ne').deriv
  have hfun : (fun z => perturbation D d 0 z / z) = perturbation D d 0 / id := by
   funext z
   rfl
  have hderiv' : deriv (fun z => perturbation D d 0 z / z) t =
    (perturbation D d 0 t * perturbationSlope D d 0 t * t -
     perturbation D d 0 t * 1) / t ^ 2 := by
   rw [hfun]
   simpa [perturbationSlope] using hderiv
  rw [hderiv']
  change (perturbation D d 0 t * perturbationSlope D d 0 t * t -
   perturbation D d 0 t * 1) / t ^ 2 ≤ 0
  have hs : perturbationSlope D d 0 t ≤ 1 / t := hslopeThird.trans hthirdInv
  have hnum : perturbation D d 0 t * perturbationSlope D d 0 t * t -
    perturbation D d 0 t * 1 ≤ 0 := by
   have := mul_le_mul_of_nonneg_left hs hP0
   have hmul := mul_le_mul_of_nonneg_right this ht0.le
   calc
    perturbation D d 0 t * perturbationSlope D d 0 t * t -
      perturbation D d 0 t * 1 ≤
     perturbation D d 0 t * (1 / t) * t -
      perturbation D d 0 t * 1 := sub_le_sub_right hmul _
    _ = 0 := by field_simp [ht0.ne']; ring
  exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg t)
theorem errorEnvelope_antitoneOn_plus_lowStrip
  {H : Section13HatLayers} (hH : Section13HatContract H 2)
  {N : ℕ} {D d : ℝ} (hsign : ErrorSign.ofDepth N = .plus)
  (hd : 0 ≤ d) (hD : 1 < D)
  (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * log D) :
  AntitoneOn (errorEnvelope H N D d) (Icc 1 3) := by
 have hpert := perturbation_div_antitoneOn_lowStrip hd hD hlarge
 intro x hx y hy hxy
 have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
 have hy0 : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
 have hWx : weightedHat H (ErrorSign.ofDepth N) x = 1 := by
  rw [hsign]
  have hi := hH.initial_plus x hx0 (by norm_num at hx ⊢; exact hx.2)
  norm_num at hi ⊢
  try exact hi
 have hWy : weightedHat H (ErrorSign.ofDepth N) y = 1 := by
  rw [hsign]
  have hi := hH.initial_plus y hy0 (by norm_num at hy ⊢; exact hy.2)
  norm_num at hi ⊢
  try exact hi
 rw [errorEnvelope_eq_lambda_div_internal H hy0,
  errorEnvelope_eq_lambda_div_internal H hx0,
  lambda_eq_perturb_mul_weightedHat,
  lambda_eq_perturb_mul_weightedHat, hWy, hWx, mul_one, mul_one]
 exact hpert hx hy hxy
theorem errorEnvelope_coordinate_transport_full
  {H : Section13HatLayers} (hH : Section13HatContract H 2)
  {N : ℕ} {D d σ x y : ℝ}
  (hd : 0 ≤ d) (hD : 1 < D)
  (hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤ (1 / 3 : ℝ) * log D)
  (hi : Claim14_6_MonotoneLambdaPremise H D d σ)
  (hxdom : x ∈ KappaOneModel.parityDomain 2 N)
  (hxy : x ≤ y) (hyσ : y ≤ σ) :
  errorEnvelope H N D d y ≤ errorEnvelope H N D d x := by
 rcases Nat.even_or_odd N with hNeven | hNodd
 ·
  have hsign : ErrorSign.ofDepth N = .minus := ErrorSign.ofDepth_of_even hNeven
  have hnmod : N % 2 = 0 := Nat.even_iff.mp hNeven
  have hx2 : 2 ≤ x := by
   simpa [KappaOneModel.parityDomain, hnmod] using hxdom
  have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
  apply hanti
  ·
   constructor
   ·
    simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2
   ·
    exact hxy.trans hyσ
  ·
   constructor
   ·
    exact (by simpa [hH.betaHat_eq, hsign, ErrorSign.epsilon] using hx2.trans hxy)
   ·
    exact hyσ
  ·
   exact hxy
 ·
  have hsign : ErrorSign.ofDepth N = .plus := ErrorSign.ofDepth_of_odd hNodd
  have hnmod : N % 2 = 1 := Nat.odd_iff.mp hNodd
  have hx1 : 1 < x := by
   simp [KappaOneModel.parityDomain, hnmod] at hxdom
   norm_num at hxdom ⊢
   exact hxdom
  have hlow := errorEnvelope_antitoneOn_plus_lowStrip hH hsign hd hD hlarge
  by_cases hy3 : y ≤ 3
  ·
   exact hlow ⟨hx1.le, hxy.trans hy3⟩ ⟨hx1.le.trans hxy, hy3⟩ hxy
  ·
   have h3y : 3 < y := lt_of_not_ge hy3
   have hanti := errorEnvelope_antitoneOn_of_claim14_6_internal N hH hD hi
   by_cases h3x : 3 ≤ x
   ·
    apply hanti
    ·
     constructor
     ·
      rw [hH.betaHat_eq, hsign]
      norm_num [ErrorSign.epsilon]
      exact h3x
     ·
      exact hxy.trans hyσ
    ·
     constructor
     ·
      rw [hH.betaHat_eq, hsign]
      norm_num [ErrorSign.epsilon]
      exact h3y.le
     ·
      exact hyσ
    ·
     exact hxy
   ·
    have hx3 : x < 3 := lt_of_not_ge h3x
    have hlowPart : errorEnvelope H N D d 3 ≤ errorEnvelope H N D d x :=
     hlow ⟨hx1.le, hx3.le⟩ ⟨by norm_num, le_rfl⟩ hx3.le
    have hhighPart : errorEnvelope H N D d y ≤ errorEnvelope H N D d 3 := by
     apply hanti
     ·
      constructor
      ·
       rw [hH.betaHat_eq, hsign]
       norm_num [ErrorSign.epsilon]
      ·
       exact h3y.le.trans hyσ
     ·
      constructor
      ·
       rw [hH.betaHat_eq, hsign]
       norm_num [ErrorSign.epsilon]
       exact h3y.le
      ·
       exact hyσ
     ·
      exact h3y.le
    exact hhighPart.trans hlowPart
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def CaseIErrorEnvelopeTransport
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D : ℕ) (d σ s : ℝ) : Prop :=
 ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
  errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
   errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p)
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
include hCutoffGeometry
theorem exists_caseI_errorEnvelope_transport_quotient_cutoff_uniform_in_S
  (H : Section13HatLayers) {d Δ : ℝ}
  (hH : Section13HatSourceContract H) (hd1 : 1 < d)
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
  ∃ Dmin : ℕ, 2 ≤ Dmin ∧
   ∀ (S : BoundingSieve) (D N : ℕ) (s : ℝ),
    CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin
     (sourceSigma (D : ℝ) d) s →
    (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
     inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
    (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
      (sourceSigma (D : ℝ) d) s,
     recursiveCoordinate D p ≤
      sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) →
    CaseIErrorEnvelopeTransport S H N D d (sourceSigma (D : ℝ) d) s := by
 obtain ⟨D146, hD146, h146⟩ :=
  eventually_claim14_6_full_internal_at_sourceSigma
   hH hd1 hΔ0 hΔ1
 let C : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
 let A : ℝ := max D146 (exp (3 * C))
 obtain ⟨Dmin, hDminA⟩ := exists_nat_gt A
 have hA1 : 1 < A := hD146.trans_le (le_max_left _ _)
 have hDmin2 : 2 ≤ Dmin := by
  have : (1 : ℝ) < (Dmin : ℝ) := hA1.trans hDminA
  exact_mod_cast this
 refine ⟨Dmin, hDmin2, ?_⟩
 intro S D N s hscale hinherited hrecursiveUpper p hpCarrier
 have hpSupport : p ∈ S.prodPrimes.primeFactors :=
  (Finset.mem_filter.mp hpCarrier).1
 have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpSupport
 have hp2 : 2 ≤ p := hpPrime.two_le
 have hp0 : 0 < p := hpPrime.pos
 have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
  ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
 have hq2 : 2 ≤ D ⌈/⌉ p := hDmin2.trans hqThreshold
 have h2pD : 2 * p ≤ D :=
  (Nat.mul_le_mul_right p hDmin2).trans (hscale p hpCarrier)
 have hD146A : D146 ≤ A := le_max_left _ _
 have hD146min : D146 ≤ (Dmin : ℝ) :=
  hD146A.trans (le_of_lt hDminA)
 have hD146q : D146 ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
  exact hD146min.trans (by exact_mod_cast hqThreshold)
 have hi : Claim14_6_MonotoneLambdaPremise H
   ((D ⌈/⌉ p : ℕ) : ℝ) d
   (sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) :=
  (h146 ((D ⌈/⌉ p : ℕ) : ℝ) hD146q).1
 have hq1 : 1 < ((D ⌈/⌉ p : ℕ) : ℝ) := by exact_mod_cast (show 1 < D ⌈/⌉ p by omega)
 have hC0 : 0 ≤ C := by
  dsimp [C]
  exact mul_nonneg (by nlinarith) (Real.rpow_nonneg (by norm_num) _)
 have hExpA : exp (3 * C) ≤ A := le_max_right _ _
 have hExpq : exp (3 * C) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) :=
  hExpA.trans ((le_of_lt hDminA).trans (by exact_mod_cast hqThreshold))
 have hlogLarge : 3 * C ≤ log ((D ⌈/⌉ p : ℕ) : ℝ) :=
  (Real.le_log_iff_exp_le (by positivity)).2 hExpq
 have hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤
   (1 / 3 : ℝ) * log ((D ⌈/⌉ p : ℕ) : ℝ) := by
  dsimp [C] at hlogLarge ⊢
  nlinarith
 exact errorEnvelope_coordinate_transport_full hH.toSection13HatContract
  (zero_le_one.trans hd1.le) hq1 hlarge hi
  (hinherited p hpCarrier) (coordinate_bounds hp2 h2pD).1
  (hrecursiveUpper p hpCarrier)
end
theorem caseI_carrier_quotient_scale
  (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
  (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
  CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
 intro p hp
 have hp' := hp
 simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
 have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
 have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
  exact_mod_cast (show 1 ≤ D by nlinarith)
 have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
  rpow_one_div_mono_of_le hD1 (by norm_num) hs
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  hp'.2.2.trans_le hrootOrder
 have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
  have hiff := Real.lt_rpow_inv_iff_of_pos
   (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
   (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hiff hpRoot ⊢
  exact hiff.mp hpRoot
 have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
 by_cases hminp : Dmin ≤ p
 ·
  calc
   Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
   _ = p ^ 2 := by ring
   _ ≤ D := Nat.le_of_lt hsquare
 ·
  have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
  calc
   Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
   _ = Dmin ^ 2 := by ring
   _ ≤ D := hD
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
include hCutoffGeometry
theorem eventually_caseI_errorEnvelope_transport_uniform_in_S
  (H : Section13HatLayers) {d Δ : ℝ}
  (hH : Section13HatSourceContract H) (hd1 : 1 < d)
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) :
  ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ), 2 ≤ s →
   (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
     (sourceSigma (D : ℝ) d) s,
    inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
   (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
     (sourceSigma (D : ℝ) d) s,
    recursiveCoordinate D p ≤
     sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) →
   CaseIErrorEnvelopeTransport S H N D d (sourceSigma (D : ℝ) d) s := by
 obtain ⟨Dmin, hDmin, htransport⟩ :=
  exists_caseI_errorEnvelope_transport_quotient_cutoff_uniform_in_S
   H hH hd1 hΔ0 hΔ1
 filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hD
 intro S N s hs hinherited hrecursiveUpper
 exact htransport S D N s
  (caseI_carrier_quotient_scale S hDmin hD hs)
  hinherited hrecursiveUpper
end
end
end
section
open scoped Classical
open Filter Finset Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
private noncomputable def sourceRatio (d x : ℝ) : ℝ :=
 x ^ (1 - 1 / d) / log (log 27 + x)
private noncomputable def sourceRatioStart (d : ℝ) : ℝ :=
 exp (2 / (1 - 1 / d))
private theorem sourceRatio_hasDerivAt {d x : ℝ} (hx : 0 < x)
  (hlog : log (log 27 + x) ≠ 0) :
  HasDerivAt (sourceRatio d)
   ((((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
     log (log 27 + x) -
    x ^ (1 - 1 / d) * (log 27 + x)⁻¹) /
    log (log 27 + x) ^ 2) x := by
 unfold sourceRatio
 have hinner0 : 0 < log 27 + x := by
  have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  linarith
 have hinner : HasDerivAt (fun y : ℝ => log 27 + y) 1 x := by
  simpa using (hasDerivAt_id x).const_add (log 27)
 have hlogder : HasDerivAt (fun y : ℝ => log (log 27 + y))
   (log 27 + x)⁻¹ x := by
  simpa using hinner.log (ne_of_gt hinner0)
 exact (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx))).div hlogder hlog
private theorem sourceRatio_monotoneOn {d : ℝ} (hd : 1 < d) :
  MonotoneOn (sourceRatio d) (Set.Ici (sourceRatioStart d)) := by
 have hb : 0 < 1 - 1 / d := by
  have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
  norm_num at h ⊢
  linarith
 have hstart1 : 1 < sourceRatioStart d := by
  unfold sourceRatioStart
  exact Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hb)
 apply monotoneOn_of_deriv_nonneg (convex_Ici _)
 ·
  intro x hx
  have hx0 : 0 < x := zero_lt_one.trans (hstart1.trans_le hx)
  have hx1 : 1 < x := hstart1.trans_le hx
  have hlog : log (log 27 + x) ≠ 0 := by
   apply ne_of_gt
   apply Real.log_pos
   have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
   linarith
  exact (sourceRatio_hasDerivAt hx0 hlog).continuousAt.continuousWithinAt
 ·
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hlogne : log (log 27 + x) ≠ 0 := by
   apply ne_of_gt
   apply Real.log_pos
   have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
   have hx1 : 1 < x := hstart1.trans hx
   linarith
  exact (sourceRatio_hasDerivAt hx0 hlogne).differentiableAt.differentiableWithinAt
 ·
  intro x hx
  rw [interior_Ici] at hx
  have hx0 : 0 < x := (Real.exp_pos _).trans hx
  have hinner0 : 0 < log 27 + x := by
   have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
   positivity
  have hlogpos : 0 < log (log 27 + x) := by
   apply Real.log_pos
   have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
   have hx1 : 1 < x := hstart1.trans hx
   linarith
  have hderiv := sourceRatio_hasDerivAt (d := d) hx0 (ne_of_gt hlogpos)
  rw [hderiv.deriv]
  have hstart : sourceRatioStart d < x := hx
  have hlogx : 2 / (1 - 1 / d) < log x := by
   rw [← Real.log_exp (2 / (1 - 1 / d))]
   exact Real.strictMonoOn_log (Real.exp_pos _) hx0 hstart
  have hloginner : log x ≤ log (log 27 + x) := by
   have hlog27 : 0 ≤ log (27 : ℝ) := (Real.log_pos (by norm_num)).le
   exact Real.log_le_log hx0 (by linarith)
  have hbig : 1 ≤ (1 - 1 / d) * log (log 27 + x) := by
   have : 2 < (1 - 1 / d) * log (log 27 + x) := by
    have := lt_of_lt_of_le hlogx hloginner
    simpa [mul_comm] using (div_lt_iff₀ hb).mp this
   linarith
  have hfrac : x / (log 27 + x) ≤ 1 := by
   apply (div_le_one hinner0).2
   have : 0 ≤ log (27 : ℝ) := (Real.log_pos (by norm_num)).le
   linarith
  have hpowpos : 0 < x ^ (1 - 1 / d - 1) := Real.rpow_pos_of_pos hx0 _
  have hpow : x ^ (1 - 1 / d) = x ^ (1 - 1 / d - 1) * x := by
   rw [Real.rpow_sub_one (ne_of_gt hx0)]
   field_simp
  rw [hpow]
  have hnum : 0 ≤
    ((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
       log (log 27 + x) -
     (x ^ (1 - 1 / d - 1) * x) *
       (log 27 + x)⁻¹ := by
   rw [show ((1 - 1 / d) * x ^ (1 - 1 / d - 1)) *
       log (log 27 + x) -
     (x ^ (1 - 1 / d - 1) * x) * (log 27 + x)⁻¹ =
     x ^ (1 - 1 / d - 1) *
      ((1 - 1 / d) * log (log 27 + x) -
       x / (log 27 + x)) by ring]
   exact mul_nonneg hpowpos.le (sub_nonneg.mpr (hfrac.trans hbig))
  exact div_nonneg hnum (sq_nonneg _)
private theorem sourceSigma_log_form {X d : ℝ} (hX : 0 < X) :
  sourceSigma X d =
   (log X) ^ (1 / d) * log (log 27 + log X) := by
 unfold sourceSigma
 rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hX)]
private theorem sourceRatio_mul_sourceSigma {X d : ℝ}
  (hd : 1 < d) (hX : 1 < X)
  (hloglog : 0 < log (log 27 + log X)) :
  sourceRatio d (log X) * sourceSigma X d = log X := by
 have hlogX : 0 < log X := Real.log_pos hX
 have hden : log (log 27 + log X) ≠ 0 := ne_of_gt hloglog
 rw [sourceRatio, sourceSigma_log_form (zero_lt_one.trans hX)]
 field_simp [hden]
 have hd0 : d ≠ 0 := ne_of_gt (zero_lt_one.trans hd)
 have he : (d - 1) / d + 1 / d = 1 := by
  field_simp
  ring
 rw [← Real.rpow_add hlogX, he, Real.rpow_one]
theorem recursiveCoordinate_le_quotient_sourceSigma
  {d : ℝ} (hd : 1 < d) {D p : ℕ}
  (hD : (exp (sourceRatioStart d)) ^ 2 ≤ (D : ℝ))
  (hp : p.Prime) {s : ℝ} (hs : 2 ≤ s)
  (hlower : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ))
  (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
  recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
 have hp2 : 2 ≤ p := hp.two_le
 have hp0 : 0 < p := hp.pos
 have hpR : (0 : ℝ) < (p : ℝ) := by positivity
 have hlogp : 0 < log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < p by omega))
 have hstart0 : 0 < sourceRatioStart d := by
  unfold sourceRatioStart
  positivity
 have hD1R : (1 : ℝ) < (D : ℝ) := by
  have : 1 < (exp (sourceRatioStart d)) ^ 2 := by
   have := Real.one_lt_exp_iff.mpr hstart0
   nlinarith
  exact this.trans_le hD
 have hD0 : 0 < D := by exact_mod_cast (zero_lt_one.trans hD1R)
 have hD1 : (1 : ℝ) ≤ (D : ℝ) := hD1R.le
 have hrootOrder : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / (2 : ℝ)) :=
  rpow_one_div_mono_of_le hD1 (by norm_num) hs
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  hupper.trans_le hrootOrder
 have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
  have hiff := Real.lt_rpow_inv_iff_of_pos
   (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
   (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hiff hpRoot ⊢
  exact hiff.mp hpRoot
 have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
 let q : ℕ := D ⌈/⌉ p
 have hmul := ceilDiv_mul_bounds (D := D) (p := p) hp0
 have hpq : p < q := by
  dsimp [q]
  nlinarith [hmul.1]
 have hq2 : 2 ≤ q := by omega
 have hq0 : 0 < q := by omega
 have hqR : (0 : ℝ) < (q : ℝ) := by positivity
 have hqD : q ≤ D := by
  dsimp [q]
  apply (ceilDiv_le_iff_le_mul hp0).2
  nlinarith
 have hDqSquare : D < q ^ 2 := by
  calc
   D ≤ q * p := by simpa [q] using hmul.1
   _ < q * q := (Nat.mul_lt_mul_left hq0).2 hpq
   _ = q ^ 2 := by ring
 have hqStartR : exp (sourceRatioStart d) < (q : ℝ) := by
  have hqSquareR : (D : ℝ) < (q : ℝ) ^ 2 := by exact_mod_cast hDqSquare
  nlinarith [sq_nonneg ((q : ℝ) - exp (sourceRatioStart d))]
 have hlogqStart : sourceRatioStart d < log (q : ℝ) := by
  rw [← Real.log_exp (sourceRatioStart d)]
  exact Real.strictMonoOn_log (Real.exp_pos _) hqR hqStartR
 have hlogOrder : log (q : ℝ) ≤ log (D : ℝ) :=
  Real.log_le_log hqR (by exact_mod_cast hqD)
 have hloglogq : 0 < log (log 27 + log (q : ℝ)) := by
  apply Real.log_pos
  have hstart1 : 1 < sourceRatioStart d := by
   unfold sourceRatioStart
   exact Real.one_lt_exp_iff.mpr (by
    have hb : 0 < 1 - 1 / d := by
     have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 1) hd
     norm_num at h ⊢
     linarith
    positivity)
  have hlog27 : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  linarith
 have hloglogD : 0 < log (log 27 + log (D : ℝ)) := by
  apply hloglogq.trans_le
  apply Real.log_le_log _ (add_le_add_right hlogOrder _)
  have hlog27 : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  linarith only [hlog27, hlogqStart, hstart0]
 have hmono : sourceRatio d (log (q : ℝ)) ≤
   sourceRatio d (log (D : ℝ)) :=
  sourceRatio_monotoneOn hd hlogqStart.le
   (hlogqStart.le.trans hlogOrder) hlogOrder
 have hsigDpos : 0 < sourceSigma (D : ℝ) d := by
  rw [sourceSigma_log_form (by positivity)]
  exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos hD1R) _) hloglogD
 have hcarrierLog : log (D : ℝ) / sourceSigma (D : ℝ) d ≤
   log (p : ℝ) := by
  have h := Real.log_le_log
   (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (D : ℝ)) _) hlower
  rw [Real.log_rpow (by positivity)] at h
  simpa [div_eq_mul_inv, mul_comm] using h
 have hratioD : sourceRatio d (log (D : ℝ)) =
   log (D : ℝ) / sourceSigma (D : ℝ) d := by
  apply (eq_div_iff (ne_of_gt hsigDpos)).2
  exact sourceRatio_mul_sourceSigma hd hD1R hloglogD
 have hratioLog : sourceRatio d (log (q : ℝ)) ≤ log (p : ℝ) := by
  rw [hratioD] at hmono
  exact hmono.trans hcarrierLog
 have hsigqpos : 0 < sourceSigma (q : ℝ) d := by
  rw [sourceSigma_log_form hqR]
  exact mul_pos (Real.rpow_pos_of_pos (Real.log_pos (by
   exact_mod_cast (show 1 < q by omega)) ) _) hloglogq
 have hproduct : log (q : ℝ) ≤
   log (p : ℝ) * sourceSigma (q : ℝ) d := by
  rw [← sourceRatio_mul_sourceSigma hd (by
   exact_mod_cast (show 1 < q by omega)) hloglogq]
  exact mul_le_mul_of_nonneg_right hratioLog hsigqpos.le
 unfold recursiveCoordinate
 dsimp [q] at hproduct ⊢
 exact (div_le_iff₀ hlogp).2 (by simpa [mul_comm] using hproduct)
theorem eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform
  {d : ℝ} (hd : 1 < d) :
  ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (s : ℝ), 2 ≤ s →
   ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
     (sourceSigma (D : ℝ) d) s,
    recursiveCoordinate D p ≤
     sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
 obtain ⟨M : ℕ, hM⟩ := exists_nat_gt (exp (sourceRatioStart d))
 filter_upwards [eventually_ge_atTop (M ^ 2)] with D hD
 intro S s hs p hpCarrier
 have hp' := Finset.mem_filter.mp hpCarrier
 apply recursiveCoordinate_le_quotient_sourceSigma hd
 ·
  have hcast : (M : ℝ) ^ 2 ≤ (D : ℝ) := by exact_mod_cast hD
  have hstart0 : 0 < exp (sourceRatioStart d) := Real.exp_pos _
  nlinarith
 ·
  exact Nat.prime_of_mem_primeFactors hp'.1
 ·
  exact hs
 ·
  exact hp'.2.1
 ·
  exact hp'.2.2
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem caseI_carrier_scale
  (S : BoundingSieve) {D Dmin : ℕ} {σ s : ℝ}
  (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) (hs : 2 ≤ s) :
  CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s := by
 exact MathlibNt.SieveTheory.caseI_carrier_quotient_scale S hDmin hD hs
theorem eventually_caseI_strict_pointwise_packet_uniform_in_S
  (H : Section13HatLayers)
  {Dmin : ℕ} {d Δ : ℝ}
  (hH : Section13HatSourceContract H) (hd1 : 1 < d) (hΔ0 : 0 < Δ)
  (hDmin : 2 ≤ Dmin) :
  ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
   2 ≤ N → s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) → 2 ≤ s →
   let σ := sourceSigma (D : ℝ) d
   CaseIErrorEnvelopeTransport S H N D d σ s →
   (∀ p ∈ S.prodPrimes.primeFactors, p.Prime) ∧
   CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ s ∧
   (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
    inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) ∧
   (∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s,
    finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
     finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p)) ∧
   CaseIErrorEnvelopeTransport S H N D d σ s ∧
   (∀ p ∈ S.prodPrimes.primeFactors,
    (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
    2 ≤ p ∧ 2 * p ≤ D) ∧
   (∀ p ∈ S.prodPrimes.primeFactors,
    (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
    0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p)) ∧
   (∀ p ∈ S.prodPrimes.primeFactors,
    (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) → (p : ℝ) < (D : ℝ) ^ (1 / s) →
    Claim14_13PointwisePremise H N (D : ℝ) d Δ
     (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ))) := by
 filter_upwards [eventually_ge_atTop (Dmin ^ 2)] with D hDsq
 intro S N s hN hspred hs
 dsimp only
 intro herror
 have hscale := caseI_carrier_scale S (σ := sourceSigma (D : ℝ) d)
  hDmin hDsq hs
 have hD1 : 1 < D := by
  have : 4 ≤ Dmin ^ 2 := by nlinarith
  omega
 have hprime : ∀ p ∈ S.prodPrimes.primeFactors, p.Prime := by
  intro p hp
  exact Nat.prime_of_mem_primeFactors hp
 have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / s) → 2 ≤ p ∧ 2 * p ≤ D := by
  intro p hp hpl hpu
  have hpCarrier : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
    (sourceSigma (D : ℝ) d) s := by
   simp only [sigmaOneCarrier, Finset.mem_filter]
   exact ⟨hp, hpl, hpu⟩
  exact ⟨(hprime p hp).two_le,
   (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)⟩
 have hinherited : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
   (sourceSigma (D : ℝ) d) s,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  apply parityDomain_mono hspred
  exact (caseI_inheritedCoordinate_gt (hprime p hp'.1).two_le hD1
   (lt_of_lt_of_le (by norm_num) hs) hp'.2.2).le
 have hsource : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
   (sourceSigma (D : ℝ) d) s,
   finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  obtain ⟨hp2, h2p⟩ := hceil p hp'.1 hp'.2.1 hp'.2.2
  have hrec := parityDomain_mono (hinherited p hp) (coordinate_bounds hp2 h2p).1
  exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
   hp2 h2p (hinherited p hp) hrec
 have hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / s) →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
  intro p hp _hpl hpu
  have hx0 : 0 < inheritedCoordinate D p :=
   lt_trans (by linarith : 0 < s - 1)
    (caseI_inheritedCoordinate_gt (hprime p hp).two_le hD1 (by linarith) hpu)
  exact (hH.positive _ _ hx0).le
 have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / s) →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
  intro p hp hpl hpu
  obtain ⟨hp2, h2p⟩ := hceil p hp hpl hpu
  exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hΔ0
   (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
 exact ⟨hprime, hscale, hinherited, hsource, herror, hceil, hT, h1413⟩
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
  (S : BoundingSieve) (H : Section13HatLayers)
  {N D y : ℕ} {β σ C C1 K ΘK Δ d B0 : ℝ}
  (hH : Section13HatContract H β)
  (hN : Odd N) (hN2 : 2 ≤ N)
  (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
  (hyceil : y = ⌈(D : ℝ) ^ (1 / (β + 1))⌉₊)
  (_hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
  (hβ1σ : β + 1 ≤ σ)
  (hD : 1 < (D : ℝ))
  (hDlarge : β * log 2 ≤ (β - 1) * log (D : ℝ))
  (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (β + 1)))
  (hy2 : 2 ≤ (y : ℝ))
  (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (β + 1)))
  (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
  (hEndpoint : Claim14_5Regime β (D : ℝ) σ C1 K ΘK σ →
   (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
    S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
     suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
  (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
   0 ≤ S.nu p)
  (hC : 0 ≤ C)
  (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ (β + 1),
   0 ≤ log ((D ⌈/⌉ p : ℕ) : ℝ))
  (hSourceDomain : ∀ p ∈ sigmaOneCarrier
    (suzukiSupportedBelow S y) D σ (β + 1),
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1) ∧
   recursiveCoordinate D p ∈ KappaOneModel.parityDomain β (N - 1))
  (hErrorTransport : ∀ p ∈ sigmaOneCarrier
    (suzukiSupportedBelow S y) D σ (β + 1),
   errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (recursiveCoordinate D p) ≤
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (inheritedCoordinate D p))
  (hIH : NaturalCeilPointwiseInductionContract
   (suzukiSupportedBelow S y)
   (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   β C K Δ N D σ (β + 1))
  (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ β + 1)
  (hK : 2 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K)
  (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
  (hΔ : 0 ≤ Δ)
  (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) → 2 ≤ p ∧ 2 * p ≤ D)
  (hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
  (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (β + 1)) →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ))) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
   B0 +
    (suzukiVProduct S y *
      (finiteSourceLayer 1 β N (β + 1) +
       (6 * K ^ 2 * finiteSourceLayer 1 β (N - 1) β /
        log ((D : ℝ) ^ (1 / σ))) * ((β + 1) / (β + 1))) +
     C * exp (sqrt K) * suzukiVProduct S y *
      (log (D : ℝ)) ^ (-Δ) *
      ((1 / (β + 1)) * (∫ t in (β + 1)..σ,
        qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) +
       (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite
         (D : ℝ) d Δ (β + 1) /
        log ((D : ℝ) ^ (1 / σ))) *
         ((β + 1) / (β + 1)))) := by
 classical
 let s : ℝ := β + 1
 let r : ℝ := (D : ℝ) ^ (1 / s)
 let support := suzukiSupportedBelow S y
 let Tsrc : ℕ → ℕ → ℕ → ℝ := fun n D' p =>
  ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p
 have hτ : caseITau (D : ℝ) s = s :=
  caseITau_eq_beta_add_one_of_log_threshold hH.beta_gt_one hD hDlarge
 have hry : r ≤ (y : ℝ) :=
  (Nat.le_ceil r).trans_eq (congrArg Nat.cast hyceil).symm
 have hsdom : s ∈ KappaOneModel.parityDomain β N := by
  simp only [KappaOneModel.parityDomain, Nat.odd_iff.mp hN, if_pos, Set.mem_Ioi]
  dsimp [s]
  linarith
 have hNm1mod : (N - 1) % 2 = 0 := by
  have hmod := Nat.odd_iff.mp hN
  omega
 have hsm1dom : s - 1 ∈ KappaOneModel.parityDomain β (N - 1) := by
  simp [KappaOneModel.parityDomain, hNm1mod, s]
 have hSource : ∀ p ∈ sigmaOneCarrier support D σ s,
   finiteSourceLayer 1 β (N - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 β (N - 1) (inheritedCoordinate D p) := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpSupport, hpw, hpr⟩
  have hceil := hCeilFull p (Finset.mem_filter.mp hpSupport).1 hpw hpr
  exact finiteSourceLayer_recursive_le_inherited hH.beta_gt_one (N - 1) D p
   hceil.1 hceil.2 (hSourceDomain p hp).1 (hSourceDomain p hp).2
 have hIHsource := naturalCeilContract_to_sourceCoordinate support Tsrc
  (fun p => suzukiVProduct S p)
  (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  β C K Δ N D σ s (fun p _ => (sieveDepthVolume_pos S (p : ℝ)).le)
  hC hlog hSource hErrorTransport hIH
 have h14 := equation14_10_finset_assembly support S.nu
  (fun p => suzukiVProduct S p) Tsrc
  (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  (suzukiVProduct S y) β C K Δ N D σ s
  (ne_of_gt (sieveDepthVolume_pos S y)) hnu hIHsource
 have hMiddle :=
  sigmaEleven_add_sigmaTwelve_suzukiVProduct_le_finiteSourceLayer_add_qD_natCeil_closed
   (S := S) (H := H) (β := β) (C := C) (K := K) (d := d) (Δ := Δ)
   (s := s) (τ := s) (σ := σ) (N := N) (D := D) (z := y)
   hH hsdom hsm1dom le_rfl hβ1σ hD hy2 hroot2 hroot2 hw2
   hwy le_rfl hyceil hErrorThreshold hK hlocal hClaim14_6_ii hC hΔ
   hCeilFull hT hClaim14_13
 rw [← sigmaTwelve_supportedBelow_eq_full S
  (fun p => suzukiVProduct S p)
  (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  (suzukiVProduct S y) C K Δ N D y σ s hry] at hMiddle
 have hLow : support.filter (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
   suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊ := by
  dsimp [support]
  rw [hyceil, suzukiSupportedBelow_ceil_real, suzukiSupportedBelow_ceil_real,
   Finset.filter_filter]
  exact Finset.filter_congr fun p _ =>
   ⟨And.right, fun hp => ⟨hp.trans_le hwy, hp⟩⟩
 have hHigh : support.filter (fun p : ℕ => ¬ (p : ℝ) < (D : ℝ) ^ (1 / σ)) =
   sigmaOneCarrier support D σ s := by
  apply Finset.filter_congr
  intro p hp
  have hpr := (nat_lt_of_eq_ceil_iff hyceil).mp (Finset.mem_filter.mp hp).2
  exact ⟨fun hpw => ⟨le_of_not_gt hpw, hpr⟩, fun hpw => not_lt.mpr hpw.1⟩
 rw [suzukiSourceParitySum_recurrence_of_odd_of_supported_cube S hN hycube,
  ← Finset.sum_filter_add_sum_filter_not support
   (fun p : ℕ => (p : ℝ) < (D : ℝ) ^ (1 / σ)), hLow, hHigh]
 apply add_le_add (hEndpoint (claim14_5_sigma_endpoint_regime (by linarith)))
 change sigmaOne support S.nu Tsrc N D σ s ≤ _
 simpa [s] using h14.trans hMiddle
theorem caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
  (S : BoundingSieve) (H : Section13HatLayers)
  {N D y z : ℕ} {σ C C1 K ΘK Δ d B0 s : ℝ}
  (hH : Section13HatContract H 2)
  (hN : Odd N) (hN2 : 2 ≤ N)
  (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
  (hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
  (hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
  (h3σ : 3 ≤ σ)
  (hD : exp 1 ≤ (D : ℝ))
  (hDlarge : 2 * log 2 ≤ log (D : ℝ))
  (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
  (hy2 : 2 ≤ (y : ℝ))
  (hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
  (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
  (hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C1 K ΘK σ →
   (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
    S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
     suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
  (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   0 ≤ S.nu p)
  (hC : 0 ≤ C)
  (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   0 ≤ log ((D ⌈/⌉ p : ℕ) : ℝ))
  (hSourceDomain : ∀ p ∈ sigmaOneCarrier
    (suzukiSupportedBelow S y) D σ 3,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
   recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
  (hErrorTransport : ∀ p ∈ sigmaOneCarrier
    (suzukiSupportedBelow S y) D σ 3,
   errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (recursiveCoordinate D p) ≤
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (inheritedCoordinate D p))
  (hIH : NaturalCeilPointwiseInductionContract
   (suzukiSupportedBelow S y)
   (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ N D σ 3)
  (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ 3)
  (hK : 2 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K)
  (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
  (hΔ0 : 0 ≤ Δ)
  (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D)
  (hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
  (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ)))
  (hs : 0 < s) (hs3 : s ≤ 3)
  (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
  (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
  (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s)) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
   suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
    caseIIRoundedTransportErr S H N (D : ℝ)
     ((D : ℝ) ^ (1 / (3 : ℝ))) ((D : ℝ) ^ (1 / s))
     d Δ σ C K B0 s +
    suzukiVProduct S (z : ℝ) * (9 * K / (s * log (D : ℝ))) := by
 let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
 let zr : ℝ := (D : ℝ) ^ (1 / s)
 have hDone : 1 < (D : ℝ) :=
  (Real.one_lt_exp_iff.mpr zero_lt_one).trans_le hD
 have hF : 0 ≤ finiteSourceLayer 1 2 N 3 :=
  caseII_finiteSourceLayer_three_nonneg hN
 have hSigma11 : 0 ≤ caseIIEndpointSigma11 K N (D : ℝ) σ :=
  caseIIEndpointSigma11_nonneg hN hw2
 have hQD : 0 ≤ caseIIEndpointQD H N (D : ℝ) d Δ σ C K :=
  caseIIEndpointQD_nonneg hH hDone h3σ hw2 hC
 have hcaseIRaw :=
  caseII_endpoint_le_concrete_finiteSourceLayer_add_qD_natCeil_of_errorTransport
   (S := S) (H := H) (N := N) (D := D) (y := y)
   (β := (2 : ℝ)) (σ := σ) (C := C) (C1 := C1) (K := K)
   (ΘK := ΘK) (Δ := Δ) (d := d) (B0 := B0)
   hH hN hN2 hycube (by convert hyceil using 1; norm_num) hyDhalf
   (by norm_num at h3σ ⊢; exact h3σ) hDone
   (by norm_num at hDlarge ⊢; exact hDlarge)
   (by convert hwy using 1; norm_num) hy2
   (by convert hyr2 using 1; norm_num) hw2 hEndpoint
   (by norm_num at hnu ⊢; exact hnu) hC
   (by norm_num at hlog ⊢; exact hlog)
   (by norm_num at hSourceDomain ⊢; exact hSourceDomain)
   (by norm_num at hErrorTransport ⊢; exact hErrorTransport)
   (by norm_num at hIH ⊢; exact hIH)
   (by norm_num at hErrorThreshold ⊢; exact hErrorThreshold) hK hlocal
   hClaim14_6_ii hΔ0
   (by convert hCeilFull using 1; norm_num)
   (by convert hT using 1; norm_num)
   (by convert hClaim14_13 using 1; norm_num)
 have hVy : suzukiVProduct S (y : ℝ) = suzukiVProduct S yr := by
  exact suzukiVProduct_natCeil_eq S (by simpa [yr] using hyceil)
 have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr := by
  exact suzukiVProduct_natCeil_eq S (by simpa [zr] using hzceil)
 have hcaseI :
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
    B0 + suzukiVProduct S yr *
     (finiteSourceLayer 1 2 N 3 + caseIIEndpointSigma11 K N (D : ℝ) σ) +
     suzukiVProduct S yr * caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
  rw [← hVy]
  convert hcaseIRaw using 1;
   simp only [caseIIEndpointSigma11, caseIIEndpointQD]; ring
 have hVratio : suzukiVProduct S yr ≤
   suzukiVProduct S zr * (log zr / log yr) *
    (1 + K / log yr) := by
  have hratio := hlocal yr zr (by simpa [yr] using hyr2)
   (by simpa [yr, zr] using hyrzr)
  have hprod : suzukiVProduct S yr =
    suzukiVProduct S zr * suzukiLocalRatio S yr zr := by
   classical
   let A := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => (p : ℝ) < yr)
   let B := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => yr ≤ (p : ℝ) ∧ (p : ℝ) < zr)
   let Cset := S.prodPrimes.primeFactors.filter
    (fun p : ℕ => (p : ℝ) < zr)
   have hdisj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro p hpA hpB
    simp only [A, B, mem_filter] at hpA hpB
    linarith [hpA.2, hpB.2.1]
   have hunion : A ∪ B = Cset := by
    ext p
    simp only [A, B, Cset, Finset.mem_union, mem_filter]
    constructor
    ·
     rintro (hpA | hpB)
     ·
      exact ⟨hpA.1, hpA.2.trans_le (by simpa [yr, zr] using hyrzr)⟩
     ·
      exact ⟨hpB.1, hpB.2.2⟩
    ·
     intro hpC
     by_cases hp : (p : ℝ) < yr
     ·
      exact Or.inl ⟨hpC.1, hp⟩
     ·
      exact Or.inr ⟨hpC.1, le_of_not_gt hp, hpC.2⟩
   have hBne : (∏ p ∈ B, (1 - S.nu p)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    have hpP : p ∈ S.prodPrimes.primeFactors :=
     (mem_filter.mp hp).1
    exact ne_of_gt (sub_pos.mpr (S.nu_lt_one_of_prime p
     (Nat.prime_of_mem_primeFactors hpP)
     (Nat.mem_primeFactors.mp hpP).2.1))
   unfold suzukiVProduct suzukiLocalRatio
   change (∏ p ∈ A, (1 - S.nu p)) =
    (∏ p ∈ Cset, (1 - S.nu p)) *
     ∏ p ∈ B, (1 - S.nu p)⁻¹
   rw [← hunion, Finset.prod_union hdisj]
   rw [Finset.prod_inv_distrib]
   field_simp [hBne]
  rw [hprod]
  simpa [suzukiLocalRatio, mul_assoc] using
   (mul_le_mul_of_nonneg_left hratio (sieveDepthVolume_pos S zr).le)
 have hlogRatio : log zr / log yr = 3 / s := by
  exact caseII_log_ratio_of_power_identities
   (D := (D : ℝ)) (y := yr) (z := zr) hD hs (by simp [yr]) (by simp [zr])
 rw [hlogRatio] at hVratio
 have hmain := mul_le_mul_of_nonneg_right hVratio hF
 have h11 := mul_le_mul_of_nonneg_right hVratio hSigma11
 have hq := mul_le_mul_of_nonneg_right hVratio hQD
 have hendpoint :
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
    suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
     caseIIRoundedTransportErr S H N (D : ℝ) yr zr
      d Δ σ C K B0 s := by
  unfold caseIIRoundedTransportErr
  calc
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D y) ≤
     B0 + suzukiVProduct S yr * finiteSourceLayer 1 2 N 3 +
      suzukiVProduct S yr * caseIIEndpointSigma11 K N (D : ℝ) σ +
      suzukiVProduct S yr *
       caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
    nlinarith [hcaseI]
   _ ≤ B0 +
     (suzukiVProduct S zr * (3 / s) *
      (1 + K / log yr)) * finiteSourceLayer 1 2 N 3 +
     (suzukiVProduct S zr * (3 / s) *
      (1 + K / log yr)) * caseIIEndpointSigma11 K N (D : ℝ) σ +
     (suzukiVProduct S zr * (3 / s) *
      (1 + K / log yr)) *
       caseIIEndpointQD H N (D : ℝ) d Δ σ C K := by
    gcongr
   _ = suzukiVProduct S zr * ((3 / s) * finiteSourceLayer 1 2 N 3) +
     (B0 + suzukiVProduct S zr *
      ((3 / s) * (K / log yr) * finiteSourceLayer 1 2 N 3 +
       (3 / s) * (1 + K / log yr) *
        caseIIEndpointSigma11 K N (D : ℝ) σ +
       (3 / s) * (1 + K / log yr) *
        caseIIEndpointQD H N (D : ℝ) d Δ σ C K)) := by ring
 have hfinal := caseII_total_le_concrete_finiteSourceLayer_add_rawBase_natCeil
  S hN hD hs hs3 (by linarith) hyz hyLower hyUpper hzceil hzr2 hlocal hendpoint
 simpa [yr, zr] using hfinal
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def CaseIIErrorEnvelopeTransport
  (S : BoundingSieve) (H : Section13HatLayers) (N D : ℕ) (d : ℝ) : Prop :=
 ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
   D (sourceSigma (D : ℝ) d) 3,
  errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
    (recursiveCoordinate D p) ≤
   errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
    (inheritedCoordinate D p)
theorem caseII_cubic_carrier_quotient_scale
  (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
  (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
  CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
   D Dmin (sourceSigma (D : ℝ) d) 3 := by
 intro p hp
 have hp' := hp
 simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
 have hpPrime : p.Prime := by
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp'.1).1
 have hD1 : (1 : ℝ) ≤ (D : ℝ) := by
  exact_mod_cast (show 1 ≤ D by nlinarith)
 have hrootOrder : (D : ℝ) ^ (1 / (3 : ℝ)) ≤
   (D : ℝ) ^ (1 / (2 : ℝ)) :=
  rpow_one_div_mono_of_le hD1 (by norm_num) (by norm_num)
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  hp'.2.2.trans_le hrootOrder
 have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
  have hiff := Real.lt_rpow_inv_iff_of_pos
   (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
   (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hiff hpRoot ⊢
  exact hiff.mp hpRoot
 have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
 by_cases hminp : Dmin ≤ p
 ·
  calc
   Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
   _ = p ^ 2 := by ring
   _ ≤ D := Nat.le_of_lt hsquare
 ·
  have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
  calc
   Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
   _ = Dmin ^ 2 := by ring
   _ ≤ D := hD
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
include hCutoffGeometry
theorem eventually_caseII_errorEnvelope_transport_uniform_in_S
  (H : Section13HatLayers) {d : ℝ}
  (hH : Section13HatSourceContract H) (hd1 : 1 < d) :
  ∀ᶠ D : ℕ in atTop, ∀ (S : BoundingSieve) (N : ℕ) (s : ℝ),
   Odd N → 1 < s → s ≤ 3 →
   (∀ p ∈ sigmaOneCarrier
     (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
     D (sourceSigma (D : ℝ) d) 3,
    inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
    recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1)) →
   CaseIIErrorEnvelopeTransport S H N D d := by
 obtain ⟨D146, hD146, h146⟩ :=
  eventually_claim14_6_full_internal_at_sourceSigma
   (H := H) (d := d) (Δ := (1 / 2 : ℝ)) hH hd1 (by norm_num) (by norm_num)
 let C : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
 let A : ℝ := max D146 (exp (3 * C))
 obtain ⟨Dmin, hDminA⟩ := exists_nat_gt A
 have hA1 : 1 < A := hD146.trans_le (le_max_left _ _)
 have hDmin2 : 2 ≤ Dmin := by
  have : (1 : ℝ) < (Dmin : ℝ) := hA1.trans hDminA
  exact_mod_cast this
 filter_upwards
  [eventually_ge_atTop (Dmin ^ 2),
   eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1]
  with D hD hrecursiveUpper
 intro S N s _hN _hs1 _hs3 hdomains p hpCarrier
 have hpFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
   (sourceSigma (D : ℝ) d) 3 := by
  have hp := hpCarrier
  simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] at hp ⊢
  exact ⟨hp.1.1, hp.2.1, hp.2.2⟩
 have hpSupport : p ∈ S.prodPrimes.primeFactors :=
  (Finset.mem_filter.mp hpFull).1
 have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hpSupport
 have hp2 : 2 ≤ p := hpPrime.two_le
 have hp0 : 0 < p := hpPrime.pos
 have hscale := caseII_cubic_carrier_quotient_scale (d := d) S hDmin2 hD
 have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
  ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
 have h2pD : 2 * p ≤ D :=
  (Nat.mul_le_mul_right p hDmin2).trans (hscale p hpCarrier)
 have hD146A : D146 ≤ A := le_max_left _ _
 have hD146min : D146 ≤ (Dmin : ℝ) :=
  hD146A.trans (le_of_lt hDminA)
 have hD146q : D146 ≤ ((D ⌈/⌉ p : ℕ) : ℝ) := by
  exact hD146min.trans (by exact_mod_cast hqThreshold)
 have hi : Claim14_6_MonotoneLambdaPremise H
   ((D ⌈/⌉ p : ℕ) : ℝ) d
   (sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d) :=
  (h146 ((D ⌈/⌉ p : ℕ) : ℝ) hD146q).1
 have hq1 : 1 < ((D ⌈/⌉ p : ℕ) : ℝ) := by
  exact_mod_cast (show 1 < D ⌈/⌉ p by omega)
 have hExpA : exp (3 * C) ≤ A := le_max_right _ _
 have hExpq : exp (3 * C) ≤ ((D ⌈/⌉ p : ℕ) : ℝ) :=
  hExpA.trans ((le_of_lt hDminA).trans (by exact_mod_cast hqThreshold))
 have hlogLarge : 3 * C ≤ log ((D ⌈/⌉ p : ℕ) : ℝ) :=
  (Real.le_log_iff_exp_le (by positivity)).2 hExpq
 have hlarge : (1 + 3 * d) * (4 : ℝ) ^ d ≤
   (1 / 3 : ℝ) * log ((D ⌈/⌉ p : ℕ) : ℝ) := by
  dsimp [C] at hlogLarge ⊢
  nlinarith
 exact errorEnvelope_coordinate_transport_full hH.toSection13HatContract
  (zero_le_one.trans hd1.le) hq1 hlarge hi
  (hdomains p hpCarrier).1 (coordinate_bounds hp2 h2pD).1
  (hrecursiveUpper S 3 (by norm_num) p hpFull)
end
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem lemma14_4_base_one_natCeil
  {S : BoundingSieve} {D z : ℕ} {s K : ℝ}
  (hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hD : 1 < (D : ℝ))
  (hdom : s ∈ suzukiParityDomainOne 2 1)
  (hs3 : s ≤ 3)
  (hroot2 : 2 ≤ (D : ℝ) ^ (1 / s))
  (hK : 0 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiSourceV S 1 D z ≤ suzukiVProduct S (z : ℝ) *
    (finiteSourceLayer 1 2 1 s + 9 * K / (s * log (D : ℝ))) := by
 have hs : 0 < s := by
  simp [suzukiParityDomainOne, KappaOneModel.parityDomain] at hdom
  linarith
 exact suzukiSourceV_one_le_V_natCeil_mul_fOne_add_localError
  hz hD hs hs3 hroot2 hK hlocal
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Lemma144CaseIISameCAt
  (S : BoundingSieve) (H : Section13HatLayers)
  (N D : ℕ) (d Δ C K s : ℝ) : Prop :=
 let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
 (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = N % 2),
   suzukiSourceV S n D z) ≤
  suzukiVProduct S (z : ℝ) *
   (finiteSourceLayer 1 2 N s +
    C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
     (log (D : ℝ)) ^ (-Δ))
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseIIOddClaim145Endpoint
  (S : BoundingSieve) (d : ℝ) (N D : ℕ) : ℝ :=
 suzukiActualT S N D
  ⌈(D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)⌉₊
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem sourceParityIndices_eq_actualParityCarrier (n : ℕ) :
  sourceParityIndices n = suzukiActualParityCarrier n := by
 ext m
 simp [sourceParityIndices, suzukiActualParityCarrier]
 omega
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem finiteSourceLayer_one_eq_lowStrip {s : ℝ} (hs3 : s ≤ 3) :
  finiteSourceLayer 1 2 1 s = (3 - s) / s := by
 simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
  intervalIntegral.integral_const]
 norm_num at hs3 ⊢
 rw [min_eq_left hs3]
 rw [div_eq_mul_inv, mul_comm]
theorem section13Hat_plus_initial_lowStrip
  {H : Section13HatLayers} (hH : Section13HatContract H 2)
  {s : ℝ} (hs : 0 < s) (hs3 : s ≤ 3) :
  H.Tplus s = 1 / s ^ 2 := by
 have hi := hH.initial_plus s hs (by norm_num at hs3 ⊢; exact hs3)
 simp only [weightedHat, Section13HatLayers.T] at hi
 norm_num at hi
 apply (mul_left_cancel₀ (sq_pos_of_pos hs).ne')
 calc
  s ^ 2 * H.Tplus s = 1 := hi
  _ = s ^ 2 * (1 / s ^ 2) := by field_simp
theorem one_div_le_errorEnvelope_one_lowStrip
  {H : Section13HatLayers} (hH : Section13HatContract H 2)
  {D d s : ℝ} (hD : 1 < D) (hs : 0 < s) (hs3 : s ≤ 3) :
  1 / s ≤ errorEnvelope H 1 D d s := by
 have hlog : 0 < log D := Real.log_pos hD
 have hbase : 1 ≤ 1 + s ^ d / log D := by
  have hp : 0 ≤ s ^ d / log D :=
   div_nonneg (Real.rpow_nonneg hs.le _) hlog.le
  linarith
 have hrpow : 1 ≤ (1 + s ^ d / log D) ^ s := by
  simpa only [Real.one_rpow] using
   Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hbase hs.le
 rw [errorEnvelope_odd (by decide : Odd 1),
  section13Hat_plus_initial_lowStrip hH hs hs3]
 calc
  1 / s = 1 * (1 / s) := by ring
  _ ≤ (1 + s ^ d / log D) ^ s * (1 / s) :=
   mul_le_mul_of_nonneg_right hrpow (by positivity)
  _ = (1 + s ^ d / log D) ^ s * s * (1 / s ^ 2) := by
   field_simp [hs.ne']
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Lemma144CaseIIFinalSide (N : ℕ) (s : ℝ) : Prop :=
 Odd N ∧ s ≤ 3
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Lemma144MovingDomainGlobalDepthAt
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ) (N Dmin : ℕ) : Prop :=
 ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
  ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 N →
   x ≤ sourceSigma (D : ℝ) d →
   (D : ℝ) ^ (1 / x) = (z : ℝ) →
   suzukiActualT S N D z ≤
    suzukiVProduct S z *
     (finiteSourceLayer 1 2 N x +
      C * exp (sqrt K) *
       errorEnvelope H N (D : ℝ) d x *
        (log (D : ℝ)) ^ (-Δ))
def Lemma144MovingDomainNatCeilAt
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ) (N Dmin : ℕ) : Prop :=
 ∀ D : ℕ, Dmin ≤ D → 2 ≤ D →
  ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 N →
   x ≤ sourceSigma (D : ℝ) d →
   2 ≤ ⌈(D : ℝ) ^ (1 / x)⌉₊ →
   suzukiActualT S N D ⌈(D : ℝ) ^ (1 / x)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / x)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 N x +
      C * exp (sqrt K) *
       errorEnvelope H N (D : ℝ) d x *
        (log (D : ℝ)) ^ (-Δ))
theorem lemma144MovingDomainGlobalDepthAt_of_natCeil
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ) (N Dmin : ℕ)
  (hceil : Lemma144MovingDomainNatCeilAt S H C K d Δ N Dmin) :
  Lemma144MovingDomainGlobalDepthAt S H C K d Δ N Dmin := by
 intro D z hDmin hD2 hz2 x hx hxSigma hpower
 have hceilz : ⌈(D : ℝ) ^ (1 / x)⌉₊ = z := by
  rw [hpower]
  exact Nat.ceil_natCast z
 have hc := hceil D hDmin hD2 x hx hxSigma
 rw [hceilz] at hc
 exact hc hz2
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem pointwiseInductionContract_of_movingDomainIH
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ) (N D Dmin : ℕ) (σ τ : ℝ)
  (hDmin : 2 ≤ Dmin)
  (hprime : ∀ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊, p.Prime)
  (hscale : CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D Dmin σ τ)
  (hinherited : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
  (hV : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
   0 ≤ suzukiVProduct S p)
  (hC : 0 ≤ C)
  (hSource : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
   finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p))
  (hError : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
   errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
    errorEnvelope H (N - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
  (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
   recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
  (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin) :
  PointwiseInductionContract
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ N D σ τ := by
 have hnatural : NaturalCeilPointwiseInductionContract
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ N D σ τ := by
  intro p hpCarrier
  have hpSupport : p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊ :=
   (Finset.mem_filter.mp hpCarrier).1
  have hpPrime : p.Prime := hprime p hpSupport
  have hp2 : 2 ≤ p := hpPrime.two_le
  have hp0 : 0 < p := hpPrime.pos
  have hqThreshold : Dmin ≤ D ⌈/⌉ p :=
   ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
  have h2pD : 2 * p ≤ D :=
   (Nat.mul_le_mul_right p hDmin).trans (hscale p hpCarrier)
  have hrecursive : recursiveCoordinate D p ∈
    KappaOneModel.parityDomain 2 (N - 1) :=
   parityDomain_mono (hinherited p hpCarrier)
    (coordinate_bounds hp2 h2pD).1
  exact hIH (D ⌈/⌉ p) p hqThreshold hq2 hp2
   (recursiveCoordinate D p) hrecursive (hrecursiveSigma p hpCarrier)
   (recursiveCoordinate_power_identity hp2 hq2)
 have hlog : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) D σ τ,
   0 ≤ log ((D ⌈/⌉ p : ℕ) : ℝ) := by
  intro p hpCarrier
  have hpSupport := (Finset.mem_filter.mp hpCarrier).1
  have hp0 : 0 < p := (hprime p hpSupport).pos
  have hqThreshold := ceilDiv_ge_threshold_of_scale hp0 (hscale p hpCarrier)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
  exact (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega))).le
 exact naturalCeilContract_to_sourceCoordinate
  (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / τ)⌉₊) (suzukiActualT S)
  (fun p => suzukiVProduct S p)
  (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  2 C K Δ N D σ τ hV hC hlog hSource hError hnatural
end
end
section
section
open SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseI_claim145Scale_le_transported_remainderUnit
  (S : BoundingSieve) (H : Section13HatLayers)
  {N D : ℕ} {C CB K d Δ s : ℝ}
  (hH : Section13HatSourceContract H) (hD3 : 3 ≤ D)
  (hC : 0 < C) (hCB : 0 ≤ CB) (hs : 1 ≤ s)
  (hsσ : s ≤ sourceSigma (D : ℝ) d)
  (htransport : errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) ≤
   errorEnvelope H N (D : ℝ) d s) :
  CB * claim14_5Scale S H N (D : ℝ) d Δ
    (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
   (CB / C) * caseI1423RemainderUnit
    (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
    (D : ℝ) (sourceSigma (D : ℝ) d) := by
 have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
 have hlog := Real.log_pos hD
 have hll : 0 < log (log (D : ℝ)) := by
  apply Real.log_pos
  apply (Real.lt_log_iff_exp_lt (zero_lt_one.trans hD)).2
  exact (show exp 1 < 3 by linarith [Real.exp_one_lt_d9]).trans_le
   (by exact_mod_cast hD3)
 have hσ : 0 < sourceSigma (D : ℝ) d := zero_lt_one.trans_le (hs.trans hsσ)
 have hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ) := by
  have hroot : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
   simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hD.le
     ((div_le_one (zero_lt_one.trans_le hs)).2 hs)
  exact_mod_cast (Nat.ceil_le.mpr hroot)
 have hsource := caseISigmaZeroDirectRemainder_le_sourceOrder S H
  (N := N) (C := C) (C145 := CB) (K := K) (Δ := Δ)
  hD hll (by linarith [Real.log_le_sub_one_of_pos hlog]) hzD hσ hC hCB
  (errorEnvelope_nonneg H N hD hσ.le (hH.positive _ _ hσ).le)
 have hbudget :
   sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ
     (sourceSigma (D : ℝ) d) ≤
    sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s := by
  unfold sigma12InheritedBudget
  have hV := sieveDepthVolume_pos S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ)
  exact mul_le_mul_of_nonneg_left htransport (by positivity)
 have hcoef : 0 ≤ caseISourceOrderCoefficient (CB / C) (D : ℝ) d := by
  unfold caseISourceOrderCoefficient
  exact div_nonneg (div_nonneg hCB hC.le) (mul_nonneg hll.le hσ.le)
 exact hsource.trans (by
  convert mul_le_mul_of_nonneg_left hbudget hcoef using 1
  simp only [caseISourceOrderCoefficient, caseI1423RemainderUnit]
  ring)
theorem caseI_three_remainders_le_gap
  {x₀ x₁ x₂ a₀ a₁ a₂ B D d ρ : ℝ} (hB : 0 ≤ B)
  (h₀ : x₀ ≤ a₀ * caseI1423RemainderUnit B D (sourceSigma D d))
  (h₁ : x₁ ≤ a₁ * caseI1423RemainderUnit B D (sourceSigma D d))
  (h₂ : x₂ ≤ a₂ * caseI1423RemainderUnit B D (sourceSigma D d))
  (hgap : caseISourceOrderCoefficient (a₀ + a₁ + a₂) D d ≤ 1 - ρ) :
  x₀ + x₁ + x₂ ≤ (1 - ρ) * B := by
 calc
  x₀ + x₁ + x₂ ≤ (a₀ + a₁ + a₂) *
    caseI1423RemainderUnit B D (sourceSigma D d) := by linarith
  _ = caseISourceOrderCoefficient (a₀ + a₁ + a₂) D d * B := by
   unfold caseI1423RemainderUnit caseISourceOrderCoefficient
   ring
  _ ≤ (1 - ρ) * B := mul_le_mul_of_nonneg_right hgap hB
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem endpoint_sigma11_bound
  (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
  (N D : ℕ) (s : ℝ)
  (hC : 0 < C) (hD : 0 < (D : ℝ))
  (hlog : 0 < log (D : ℝ))
  (hll : 0 < log (log (D : ℝ)))
  (hσ0 : 0 < sourceSigma (D : ℝ) d)
  (hL : 0 ≤ L) (hR : 0 ≤ R)
  (hE0 : 0 ≤ errorEnvelope H N (D : ℝ) d s)
  (htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
   L * R * (sourceSigma (D : ℝ) d *
    log (exp 1 * sourceSigma (D : ℝ) d)) *
     errorEnvelope H N (D : ℝ) d s)
  (hscalarMul : K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
   log (exp 1 * sourceSigma (D : ℝ) d) *
    log (log (D : ℝ)) ≤ (log (D : ℝ)) ^ (1 - Δ))
  (hpowe : (log (D : ℝ)) ^ (-Δ) * log (D : ℝ) =
   (log (D : ℝ)) ^ (1 - Δ)) :
  caseI1423Sigma11Endpoint S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ K s
    (sourceSigma (D : ℝ) d) ≤
   (6 * L * R / (C * exp √K)) *
    caseI1423RemainderUnit
     (sigma12InheritedBudget S H N D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
     (D : ℝ) (sourceSigma (D : ℝ) d) := by
 exact MathlibNt.SieveTheory.caseI1423_endpoint_sigma11_bound
  S H C K d Δ L R N D s hC hD hlog hll hσ0 hL hR hE0 htransport hscalarMul hpowe
theorem caseI1423EndpointSourceBounds_sharp_of_source
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ (N : ℕ) (s : ℝ), 2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
        L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)))
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * log (exp 1 * σ))) :
    ∀ (D N : ℕ) (s : ℝ), 3 ≤ D →
      K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
          log (exp 1 * sourceSigma (D : ℝ) d) *
          log (log (D : ℝ)) /
          (log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
      2 ≤ N → 2 ≤ s →
      s - 1 ∈ KappaOneModel.parityDomain 2 (N - 1) →
      s ≤ sourceSigma (D : ℝ) d →
      let σ := sourceSigma (D : ℝ) d
      let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
      let B := sigma12InheritedBudget S H N D z C K d Δ s
      caseI1423Sigma11Endpoint S N D z K s σ ≤
          (6 * L * R / (C * exp (sqrt K))) *
            caseI1423RemainderUnit B (D : ℝ) σ ∧
        caseI1423Sigma12Endpoint S H N D z C K d Δ s σ ≤
          (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := exp (sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D N s hD3 hscalar hN hs hdom
  have hs0 : 0 < s := by linarith
  have hsm0 : 0 < s - 1 := by linarith
  have hdelta : (s / (s - 1)) ^ Δ ≤ 2 := by
    have hb : s / (s - 1) ≤ 2 := by
      apply (div_le_iff₀ hsm0).2
      linarith
    have hb1 : 1 ≤ s / (s - 1) := by
      apply (le_div_iff₀ hsm0).2
      linarith
    calc
      (s / (s - 1)) ^ Δ ≤ (2 : ℝ) ^ Δ :=
        Real.rpow_le_rpow (zero_le_one.trans hb1) hb hΔ0.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
      _ = 2 := by norm_num
  intro hsσ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / s)⌉₊
  let T := H.T (ErrorSign.ofDepth N) s
  let E0 := errorEnvelope H N (D : ℝ) d s
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < log (D : ℝ) := Real.log_pos hD
  have hll : 0 < log (log (D : ℝ)) := by
    apply Real.log_pos
    have : exp 1 < (D : ℝ) := by
      calc exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 this
  have hσ2 : 2 ≤ σ := hs.trans hsσ
  have hσ0 : 0 < σ := by linarith
  have hlogσ : 0 < log (exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H N hD hs0.le
      (hH.positive (ErrorSign.ofDepth N) s hs0).le
  have hrev := hratio (ErrorSign.ofDepth N) s σ hs hsσ
  have hfin := hfinite N s hN hs hdom
  have htransport : finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
      L * R * (σ * log (exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth N) s hs0
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : s * T ≤ E0 := by
      dsimp [T, E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + s ^ d / log (D : ℝ) := by
        have : 0 ≤ s ^ d / log (D : ℝ) := div_nonneg (Real.rpow_nonneg hs0.le _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase hs0.le
      have hsp := mul_le_mul_of_nonneg_right hp (mul_nonneg hs0.le hTpos.le)
      simpa [E0, errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (N - 1) (s - 1) ≤
          L * ((s - 1) * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := hfin
      _ ≤ L * (s * H.T (ErrorSign.ofDepth N).opposite (s - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        exact mul_le_mul_of_nonneg_right (by linarith)
          (hH.positive _ _ hsm0).le
      _ ≤ L * ((R * (σ * log (exp 1 * σ))) * (s * T)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        dsimp [T, proposition131iiiReverseRatio] at hquot ⊢
        nlinarith [hquot, hTpos.le]
      _ ≤ L * ((R * (σ * log (exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * log (exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s ≤
      2 * R * (σ * log (exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract N (D := (D : ℝ)) (d := d) (Δ := Δ) (s := s) hD hs
    apply hfixed.trans
    dsimp [caseISigma12QDFixedFactor]
    dsimp [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth N).opposite (s - 1) /
        H.T (ErrorSign.ofDepth N) s := by
      exact div_nonneg (hH.positive _ _ hsm0).le (hH.positive _ _ hs0).le
    have hfac : (s / (s - 1)) ^ Δ *
        (H.T (ErrorSign.ofDepth N).opposite (s - 1) /
          H.T (ErrorSign.ofDepth N) s) ≤
        2 * (R * (σ * log (exp 1 * σ))) := by
      exact mul_le_mul hdelta hrev hratio0 (by positivity)
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hfac) hE0
  have hlog1 : 1 ≤ log (D : ℝ) := by
    have he : exp 1 < (D : ℝ) := by
      calc exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact ((Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he).le
  have hpowden : (log (D : ℝ)) ^ (1 - Δ) ≤ log (D : ℝ) := by
    calc
      (log (D : ℝ)) ^ (1 - Δ) ≤ (log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1 (by linarith)
      _ = log (D : ℝ) := by norm_num
  have hpowe : (log (D : ℝ)) ^ (-Δ) * log (D : ℝ) =
      (log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (log (D : ℝ)) ^ (-Δ) * log (D : ℝ) =
          (log (D : ℝ)) ^ (-Δ) * (log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * log (exp 1 * σ) *
      log (log (D : ℝ)) ≤ (log (D : ℝ)) ^ (1 - Δ) := by
    exact (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · exact endpoint_sigma11_bound S H C K d Δ L R N D s hC
      (by linarith : 0 < (D : ℝ)) hlog hll hσ0
      (by linarith [hL]) (by linarith [hR]) (by simpa [E0] using hE0)
      (by simpa [σ, E0] using htransport)
      (by simpa [σ] using hscalarMul) hpowe
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    have hCutoffLog : log ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
        log (D : ℝ) / sourceSigma (D : ℝ) d :=
      log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)
    rw [hCutoffLog]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (sieveDepthVolume_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12Mul : K ^ 2 * σ ^ 3 * log (exp 1 * σ) *
        log (log (D : ℝ)) ≤ log (D : ℝ) :=
      hscalarMul.trans hpowden
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact h2Sieve_endpoint_sigma12_final_algebra_pointwise
      (qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ s)
      (suzukiVProduct S (z : ℝ)) K R σ
      (log (exp 1 * σ)) E0 (log (log (D : ℝ)))
      (log (D : ℝ)) (by linarith [hR] : 0 ≤ R) hσ0 hE0
      (sieveDepthVolume_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul
private theorem caseI_inheritedCoordinate_gt_pointwise
  {D p : ℕ} {s : ℝ}
  (hp : 2 ≤ p) (hD : 1 < D) (hs : 0 < s)
  (hupper : (p : ℝ) < (D : ℝ) ^ (1 / s)) :
  s - 1 < inheritedCoordinate D p := by
 exact MathlibNt.SieveTheory.caseI_inheritedCoordinate_gt hp hD hs hupper
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
variable [hRatio : H2SieveReverseRatioBound]
variable [hPrimeSum : H2SievePrimeSumBound]
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
include hCutoffGeometry hRatio hPrimeSum hHighCoordinate
theorem exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
  (H : Section13HatLayers) {d Δ Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
  ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
   ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ) (s : ℝ),
    C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
    HasDimensionOneLocalProductBound S K →
    2 ≤ M →
    s ∈ KappaOneModel.parityDomain 2 M →
    s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
    2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
    C1 * K ^ Θ < log (D : ℝ) →
    s ≤ sourceSigma (D : ℝ) d →
    H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
    Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
     suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ *
      finiteSourceLayer 1 2 M s +
     sigma12InheritedBudget S H M D
      ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s := by
 have hd1 : 1 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
  have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
  have hseven : 7 < 7 / (1 - Δ) := by
   apply (lt_div_iff₀ hden).2
   nlinarith
  linarith [hsrc.h14_1]
 obtain ⟨L, hL, hfinite⟩ :=
  finiteSourceLayer_pred_le_uniform_oppositeHat
   (lemma132_finiteLayerHatUniform_slack hH)
 obtain ⟨R, hR, hratio⟩ :=
  proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
 let Amax : ℝ := 1 + 2 * L * R + 12 * R
 have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
 obtain ⟨C1coef, hC1coef, hcoef⟩ :=
  exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
   hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
 obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
  exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
 obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
  claim145_caseB_sigmaZero_uniform_strict_in_S H hsrc.hDelta_pos
   hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
 obtain ⟨D12, hD12pos, h12⟩ :=
  exists_sigmaTwelve_internal_contraction_binderUniform_in_S
   (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
 obtain ⟨D146, hD146pos, h146⟩ :=
  eventually_claim14_6_full_internal_at_sourceSigma
   hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
 obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
 obtain ⟨Drec, hrec⟩ := eventually_atTop.1
  (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
 obtain ⟨Derr, herr⟩ := eventually_atTop.1
  (eventually_caseI_errorEnvelope_transport_uniform_in_S
   H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
 obtain ⟨Dpkt, hpkt⟩ := eventually_atTop.1
  (eventually_caseI_strict_pointwise_packet_uniform_in_S H hH hd1 hsrc.hDelta_pos
   (show 2 ≤ (2 : ℕ) by norm_num))
 let Dcut : ℝ := max 4 (max D12 (max D146 (max Dg
  (max (Drec : ℝ) (max (Derr : ℝ) (Dpkt : ℝ))))))
 have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
 obtain ⟨C1cut, hC1cut, hcut⟩ :=
  exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
 let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
 have hC1min : 1 ≤ C1min := le_max_left _ _
 refine ⟨C1min, CB, hC1min, hCB, ?_⟩
 intro S C1 C K M D s hC1 hCcommon hK hlocal hM hsdom hspred hs hsLower
  hlarge hsσ hthreshold hglobal
 have hCBC : CB ≤ C := (le_max_right 3 CB).trans hCcommon
 have hC3 : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
 have hCpos : 0 < C := by linarith
 obtain ⟨hC1one, hcoefC1, hscalarC1, hcaseBC1, hcutC1⟩ :
   1 ≤ C1 ∧ C1coef ≤ C1 ∧ C1scalar ≤ C1 ∧ C1B ≤ C1 ∧ C1cut ≤ C1 := by
  simpa only [C1min, max_le_iff] using hC1
 have hDpos : 0 < (D : ℝ) := by
  exact_mod_cast (show 0 < D by
   by_contra hn
   have hD0 : D = 0 := by omega
   subst D
   norm_num at hlarge
   have hC10 : 0 ≤ C1 :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans (hC1min.trans hC1)
   have hKpow : 0 ≤ K ^ Θ := Real.rpow_nonneg (by linarith) _
   nlinarith [mul_nonneg hC10 hKpow])
 have hDcutD : Dcut < (D : ℝ) := hcut C1 K (D : ℝ) hcutC1 hK hDpos hlarge
 obtain ⟨hD4real, hD12, hD146, hDg, hDrecReal, hDerrReal, hDpktReal⟩ :
   (4 : ℝ) ≤ D ∧ D12 ≤ D ∧ D146 ≤ D ∧ Dg ≤ D ∧
    (Drec : ℝ) ≤ D ∧ (Derr : ℝ) ≤ D ∧ (Dpkt : ℝ) ≤ D := by
  simpa only [Dcut, max_le_iff] using hDcutD.le
 have hD4 : 4 ≤ D := by exact_mod_cast hD4real
 have hD3 : 3 ≤ D := by omega
 have hD2 : 2 ≤ D := by omega
 have hDrec : Drec ≤ D := by exact_mod_cast hDrecReal
 have hDerr : Derr ≤ D := by exact_mod_cast hDerrReal
 have hDpkt : Dpkt ≤ D := by exact_mod_cast hDpktReal
 have g := hg D M hDg s hs hsσ
 have hrecursiveD := hrec D hDrec S
 have hinheritedForError : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D
   (sourceSigma (D : ℝ) d) s,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
  intro p hp
  have hp' := hp
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  apply parityDomain_mono hspred
  exact (caseI_inheritedCoordinate_gt_pointwise
   (Nat.prime_of_mem_primeFactors hp'.1).two_le (by omega)
   (by linarith) hp'.2.2).le
 have herrorD := herr D hDerr S
 have herror := herrorD M s hs hinheritedForError (hrecursiveD s hs)
 obtain ⟨hprime, hscale, hinherited, hsource, herror', hceil, hT, h1413⟩ :=
  hpkt D hDpkt S M s hM hspred hs herror
 let σ : ℝ := sourceSigma (D : ℝ) d
 let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
 have hz : z = ⌈(D : ℝ) ^ (1 / s)⌉₊ := rfl
 have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
 have hprimeZ : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
  intro p hp; exact hprime p (Finset.mem_filter.mp hp).1
 have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s →
   p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ s := by
  intro p hp
  simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
   ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
    (Finset.mem_filter.mp hp).2⟩
 have hscaleZ : CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S z) D 2 σ s := by
  intro p hp; exact hscale p (toFull p hp)
 have hinheritedZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
  intro p hp; exact hinherited p (toFull p hp)
 have hsourceZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
   finiteSourceLayer 1 2 (M - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 2 (M - 1) (inheritedCoordinate D p) := by
  intro p hp; exact hsource p (toFull p hp)
 have herrorZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
   errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
    errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
  intro p hp; exact herror' p (toFull p hp)
 have hrecursiveZ : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ s,
   recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
  intro p hp; exact hrecursiveD s hs p (toFull p hp)
 have hpoint : PointwiseInductionContract
   (suzukiSupportedBelow S z) (suzukiActualT S)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ M D σ s :=
  pointwiseInductionContract_of_movingDomainIH S H C K d Δ M D 2 σ s
   (by norm_num) hprimeZ hscaleZ hinheritedZ
   (by intro p _; exact (sieveDepthVolume_pos S p).le) hCpos.le hsourceZ herrorZ
   hrecursiveZ hglobal
 have h10 := equation14_10_finset_assembly
  (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
  (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  (suzukiVProduct S z) 2 C K Δ M D σ s
  (ne_of_gt (sieveDepthVolume_pos S z))
  (by
   intro p hp
   have hpS := (Finset.mem_filter.mp hp).1
   exact (S.nu_pos_of_prime p (hprimeZ p hpS)
     ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
 have h149 : suzukiActualT S M D z =
   suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
    suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / s)) +
     suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / s)) := by
  by_cases hOddM : Odd M
  ·
   have hs3 : 3 ≤ s := by
    norm_num [ErrorSign.ofDepth, hOddM, ErrorSign.epsilon] at hsLower
    exact hsLower
   exact suzuki_equation14_9_natCeil S hM (by omega) hs3 hz g.hpowerOrder
  ·
   exact suzuki_equation14_9_strict S hM
    (by intro hodd; exact (hOddM hodd).elim) g.hpowerOrder
 have h11raw := caseI_sigmaEleven_le_finiteSourceLayer_add_endpoint
  (S := S) (β := (2 : ℝ)) (s := s) (τ := s) (σ := σ)
  (K := K) (N := M) (D := D) (z := z)
  (by norm_num) hsdom hspred le_rfl hsσ hDreal g.hpowerS g.hpowerS
   g.hpowerSigma g.hpowerOrder le_rfl hz hK hlocal
 have h11 : sigmaEleven (suzukiSupportedBelow S z) S.nu
   (fun p => suzukiVProduct S p) (suzukiVProduct S z) 2 M D σ s ≤
   suzukiVProduct S z * finiteSourceLayer 1 2 M s +
    caseI1423Sigma11Endpoint S M D z K s σ := by
  simpa [caseI1423Sigma11Endpoint, div_self (ne_of_gt (by linarith : 0 < s))] using h11raw
 obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
  h12 S C K hK hlocal hCpos.le D M s z hD12 (by linarith) hsLower
   g.hsigma hsσ hDreal g.hpowerS g.hpowerSigma g.hpowerOrder hz
   hthreshold.le hceil hT h1413
 have hcarrier : sigmaOneCarrier (suzukiSupportedBelow S z) D σ s =
   sigmaOneCarrier S.prodPrimes.primeFactors D σ s := by
  ext p
  simp only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter]
  constructor
  ·
   rintro ⟨⟨hpS, _⟩, hpw, hpv⟩; exact ⟨hpS, hpw, hpv⟩
  ·
   rintro ⟨hpS, hpw, hpv⟩
   exact ⟨⟨hpS, (nat_lt_natCeil_iff_lt_real
    (natCast_rpow_one_div_pos (by omega) s) hz).2 hpv⟩, hpw, hpv⟩
 have h12qSupported :
   sigmaTwelve (suzukiSupportedBelow S z) S.nu
     (fun p => suzukiVProduct S (p : ℝ))
     (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
     (suzukiVProduct S (z : ℝ)) C K Δ M D σ s ≤
    q12.ρ * sigma12InheritedBudget S H M D z C K d Δ s +
     caseI1423Sigma12Endpoint S H M D z C K d Δ s σ := by
  rw [show suzukiSupportedBelow S z =
   S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
  rw [sigmaTwelve_supportedBelow_eq_full S
   (fun p => suzukiVProduct S (p : ℝ))
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   (suzukiVProduct S (z : ℝ)) C K Δ M D z σ s (Nat.le_ceil _)]
  simpa [σ, caseI1423Sigma12Endpoint, sigma12EndpointRemainder,
   div_self (ne_of_gt (by linarith : 0 < s))] using h12q
 have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
  (by exact_mod_cast hD2) hlarge
 have hend := caseI1423EndpointSourceBounds_sharp_of_source
  S H C K d Δ L R hH hCpos hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
   hL hfinite hR hratio D M s hD3 hscalarD hM hs hspred hsσ
 have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) :=
  g.hpowerOrder.trans (Nat.le_ceil _)
 have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
  hlarge hM hzσ
 have hi := (h146 (D : ℝ) hD146).1
 have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
   errorEnvelope H M (D : ℝ) d s := by
  apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
  rw [hH.betaHat_eq]
  exact ⟨hsLower, by simpa [σ] using hsσ⟩
 have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
   (CB / C) * caseI1423RemainderUnit
    (sigma12InheritedBudget S H M D z C K d Δ s) (D : ℝ) σ := by
  apply hzeroRaw.trans
  have hscale := caseI_claim145Scale_le_transported_remainderUnit S H
   (K := K) (Δ := Δ)
   hH hD3 hCpos hCB.le (by linarith : 1 ≤ s) hsσ hEtransport
  simpa only [← mul_assoc, div_mul_cancel₀ _ hCpos.ne'] using hscale
 have hAactual : 0 ≤ CB / C + 6 * L * R /
   (C * exp (sqrt K)) + 12 * R := by positivity
 have hAupper : CB / C + 6 * L * R /
   (C * exp (sqrt K)) + 12 * R ≤ Amax := by
  have hb := caseI_endpointCoefficient_le_commonScale
   (A := (1 : ℝ)) (C := C) (C145 := CB) (K := K) (L := L) (R := R)
   (by norm_num) hC3 (by simpa using hCBC) (by linarith [hL]) (by linarith [hR])
  norm_num at hb
  simpa [Amax] using hb
 obtain ⟨qgap, hqgap, hcoefGap⟩ := hcoef C1 K (D : ℝ)
  (CB / C + 6 * L * R / (C * exp (sqrt K)) + 12 * R)
  hcoefC1 hK (by exact_mod_cast hD2) hAactual hAupper hlarge
 have hqrho : q12.ρ = qgap.ρ := by rw [hq12, hqgap]
 have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ s := by
  unfold sigma12InheritedBudget
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg hCpos.le (Real.exp_pos _).le)
     (sieveDepthVolume_pos S (z : ℝ)).le)
    (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
   (errorEnvelope_nonneg H M hDreal (by linarith)
    (hH.positive _ _ (by linarith)).le)
 have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
    caseI1423Sigma11Endpoint S M D z K s σ +
    caseI1423Sigma12Endpoint S H M D z C K d Δ s σ ≤
   (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ s := by
  rw [hqrho]
  exact caseI_three_remainders_le_gap hbudget hzeroUnit hend.1 hend.2 hcoefGap
 have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
  (N := M) S hD4 hs hz
 have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / s)) = 0 := by
  simpa [lemma144_realTau_eq_s_of_caseI hD4 hs] using h2raw
 have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
   ((D : ℝ) ^ (1 / s)) ≤
   sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
     (suzukiVProduct S z) 2 M D σ s +
    sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
     (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
     (suzukiVProduct S z) C K Δ M D σ s := by
  change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ s ≤ _
  exact h10
 rw [h149, h2]
 linarith [hmiddle, h11, h12qSupported, hside]
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem inheritedCoordinate_gt_one_of_lt_sqrt
  {D p : ℕ} (hp : 2 ≤ p) (hD : 1 < D)
  (hupper : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ))) :
  1 < inheritedCoordinate D p := by
 have hpR : (0 : ℝ) < (p : ℝ) := by positivity
 have hDR : (0 : ℝ) < (D : ℝ) := by positivity
 have hlogp : 0 < log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < p by omega))
 have hloglt := Real.strictMonoOn_log
  (show (p : ℝ) ∈ Set.Ioi 0 by exact hpR)
  (show (D : ℝ) ^ (1 / (2 : ℝ)) ∈ Set.Ioi 0 by
   exact Real.rpow_pos_of_pos hDR _)
  hupper
 rw [Real.log_rpow hDR] at hloglt
 unfold inheritedCoordinate
 have : (2 : ℝ) < log (D : ℝ) / log (p : ℝ) := by
  rw [lt_div_iff₀ hlogp]
  norm_num [one_div] at hloglt ⊢
  nlinarith
 linarith
theorem lemma144_caseI_even_endpoint_inherited_domain
  (S : BoundingSieve) {M D z : ℕ}
  (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
  (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
  ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
 have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  Real.rpow_pos_of_pos (by positivity) _
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
 have hcoord : 1 < inheritedCoordinate D p :=
  inheritedCoordinate_gt_one_of_lt_sqrt hpPrime.two_le (by omega) hpRoot
 have hMmod : M % 2 = 0 := Nat.even_iff.mp hM
 have hpredOdd : (M - 1) % 2 = 1 := by omega
 simp only [KappaOneModel.parityDomain, hpredOdd, if_pos, Set.mem_Ioi]
 norm_num
 exact hcoord
theorem lemma144_caseI_even_endpoint_source_packet
  (S : BoundingSieve) {M D z : ℕ}
  (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
  (hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) :
  ∀ p ∈ SwitchingPrinciple.suzukiSupportedBelow S z,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) ∧
   recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) ∧
   finiteSourceLayer 1 2 (M - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 2 (M - 1) (inheritedCoordinate D p) := by
 intro p hp
 have hp' := Finset.mem_filter.mp hp
 have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
 have hrootPos : 0 < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  Real.rpow_pos_of_pos (by positivity) _
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) :=
  (nat_lt_natCeil_iff_lt_real hrootPos hz).1 hp'.2
 have hpSquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
  have hiff := Real.lt_rpow_inv_iff_of_pos
   (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
   (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hiff hpRoot ⊢
  exact hiff.mp hpRoot
 have hpSquare : p ^ 2 < D := by exact_mod_cast hpSquareR
 have h2p : 2 * p ≤ D := by
  have : 2 * p ≤ p ^ 2 := by nlinarith [hpPrime.two_le]
  omega
 have hinherited := lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD hz p hp
 have hrecursive : recursiveCoordinate D p ∈
   KappaOneModel.parityDomain 2 (M - 1) :=
  parityDomain_mono hinherited (coordinate_bounds hpPrime.two_le h2p).1
 refine ⟨hinherited, hrecursive, ?_⟩
 exact finiteSourceLayer_recursive_le_inherited (by norm_num) (M - 1) D p
  hpPrime.two_le h2p hinherited hrecursive
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Lemma144EvenEndpointMovingIH
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ) (n Dmin : ℕ) : Prop :=
 ∀ D z : ℕ, Dmin ≤ D → 2 ≤ D → 2 ≤ z →
  ∀ x : ℝ, x ∈ KappaOneModel.parityDomain 2 n →
   x ≤ sourceSigma (D : ℝ) d →
   (D : ℝ) ^ (1 / x) = (z : ℝ) →
   suzukiActualT S n D z ≤
    suzukiVProduct S z *
     (finiteSourceLayer 1 2 n x +
      C * exp (sqrt K) *
       errorEnvelope H n (D : ℝ) d x *
        (log (D : ℝ)) ^ (-Δ))
def CaseIEvenEndpointSigma11Edge (S : BoundingSieve) (M D : ℕ) (K σ : ℝ) : Prop :=
 sigmaEleven (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) S.nu
   (fun p => suzukiVProduct S p)
   (suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) 2 M D σ 2 ≤
  suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
   finiteSourceLayer 1 2 M 2 +
  suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
   (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
    log ((D : ℝ) ^ (1 / σ)))
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem finiteSourceLayer_continuousOn_closedDomain
  {β : ℝ} (hβ : 1 < β) (N : ℕ) :
  ContinuousOn (finiteSourceLayer 1 β N) (KappaOneModel.closedDomain β N) := by
 classical
 unfold finiteSourceLayer
 apply continuousOn_finsetSum
 intro n hn
 by_cases hpar : n % 2 = N % 2
 ·
  simp only [hpar, if_true]
  have hclosed : KappaOneModel.closedDomain β n =
    KappaOneModel.closedDomain β N := by
   unfold KappaOneModel.closedDomain KappaOneModel.eps
   rw [hpar]
  have hreg := (KappaOneModel.regular hβ n).continuous
  rw [hclosed] at hreg
  exact hreg.congr fun s _ =>
   (KappaOneModel.layer_eq_suzukiLayer β n s).symm
 ·
  simpa only [hpar, if_false] using
   (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℝ)) _)
private theorem finiteSourceLayer_nonneg_on_closedDomain
  {β : ℝ} (hβ : 1 < β) (N : ℕ) {s : ℝ}
  (hs : s ∈ KappaOneModel.closedDomain β N) :
  0 ≤ finiteSourceLayer 1 β N s := by
 classical
 unfold finiteSourceLayer
 apply Finset.sum_nonneg
 intro n hn
 by_cases hpar : n % 2 = N % 2
 ·
  simp only [hpar, if_true]
  rw [← KappaOneModel.layer_eq_suzukiLayer]
  apply (KappaOneModel.regular hβ n).nonneg s
  unfold KappaOneModel.closedDomain KappaOneModel.eps at hs ⊢
  simpa [hpar] using hs
 ·
  simp [hpar]
private theorem finiteSourceLayer_weighted_antitoneOn_closedDomain
  {β : ℝ} (hβ : 1 < β) (N : ℕ) :
  AntitoneOn (fun s => s * finiteSourceLayer 1 β N s)
   (KappaOneModel.closedDomain β N) := by
 classical
 intro s hs t ht hst
 unfold finiteSourceLayer
 simp only [Finset.mul_sum]
 apply Finset.sum_le_sum
 intro n hn
 by_cases hpar : n % 2 = N % 2
 ·
  simp only [hpar, if_true]
  rw [← KappaOneModel.layer_eq_suzukiLayer,
   ← KappaOneModel.layer_eq_suzukiLayer]
  apply (KappaOneModel.regular hβ n).weighted_antitone
  ·
   unfold KappaOneModel.closedDomain KappaOneModel.eps at hs ⊢
   simpa [hpar] using hs
  ·
   unfold KappaOneModel.closedDomain KappaOneModel.eps at ht ⊢
   simpa [hpar] using ht
  ·
   exact hst
 ·
  simp [hpar]
private theorem finiteSourceLayer_antitoneOn_closedDomain
  {β : ℝ} (hβ : 1 < β) (N : ℕ) :
  AntitoneOn (finiteSourceLayer 1 β N)
   (KappaOneModel.closedDomain β N) := by
 intro s hs t ht hst
 have hweighted := finiteSourceLayer_weighted_antitoneOn_closedDomain hβ N
  hs ht hst
 have hnonneg := finiteSourceLayer_nonneg_on_closedDomain hβ N ht
 have hspos := KappaOneModel.closedDomain_pos hβ hs
 have hscale : s * finiteSourceLayer 1 β N t ≤
   t * finiteSourceLayer 1 β N t :=
  mul_le_mul_of_nonneg_right hst hnonneg
 nlinarith
private noncomputable def sigma11EvenEndpointClamp
  (M : ℕ) (t : ℝ) : ℝ :=
 finiteSourceLayer 1 2 (M - 1) (max 1 (t - 1))
private theorem sigma11EvenEndpointClamp_eq_of_two_le
  (M : ℕ) {t : ℝ} (ht : 2 ≤ t) :
  sigma11EvenEndpointClamp M t =
   finiteSourceLayer 1 2 (M - 1) (t - 1) := by
 simp [sigma11EvenEndpointClamp, max_eq_right (by linarith : 1 ≤ t - 1)]
private theorem sigma11EvenEndpointClamp_conditions
  {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) {σ : ℝ} (_hσ : 2 ≤ σ) :
  Continuous (sigma11EvenEndpointClamp M) ∧
   (∀ t ∈ Set.Icc (2 : ℝ) σ, 0 ≤ sigma11EvenEndpointClamp M t) ∧
   AntitoneOn (fun t => sigma11EvenEndpointClamp M t * t)
    (Set.Icc (2 : ℝ) σ) := by
 have hpred : (M - 1) % 2 = 1 := by
  have hm : M % 2 = 0 := Nat.even_iff.mp hM
  omega
 have hmap : ∀ t : ℝ, max 1 (t - 1) ∈
   KappaOneModel.closedDomain 2 (M - 1) := by
  intro t
  unfold KappaOneModel.closedDomain KappaOneModel.eps
  simp only [hpred, Nat.cast_one, Set.mem_Ici]
  norm_num
 have hcont : Continuous (sigma11EvenEndpointClamp M) := by
  unfold sigma11EvenEndpointClamp
  apply (finiteSourceLayer_continuousOn_closedDomain (by norm_num) (M - 1)).comp_continuous
   (continuous_const.max (continuous_id.sub continuous_const))
  exact hmap
 refine ⟨hcont, ?_, ?_⟩
 ·
  intro t ht
  rw [sigma11EvenEndpointClamp_eq_of_two_le M ht.1]
  apply finiteSourceLayer_nonneg_on_closedDomain (by norm_num) (M - 1)
  simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
  exact ht.1
 ·
  intro x hx y hy hxy
  change sigma11EvenEndpointClamp M y * y ≤ sigma11EvenEndpointClamp M x * x
  rw [sigma11EvenEndpointClamp_eq_of_two_le M hx.1,
   sigma11EvenEndpointClamp_eq_of_two_le M hy.1]
  have hxdom : x - 1 ∈ KappaOneModel.closedDomain 2 (M - 1) := by
   unfold KappaOneModel.closedDomain KappaOneModel.eps
   simp only [hpred, Nat.cast_one, Set.mem_Ici]
   linarith [hx.1]
  have hydom : y - 1 ∈ KappaOneModel.closedDomain 2 (M - 1) := by
   unfold KappaOneModel.closedDomain KappaOneModel.eps
   simp only [hpred, Nat.cast_one, Set.mem_Ici]
   linarith [hy.1]
  have hw := finiteSourceLayer_weighted_antitoneOn_closedDomain
   (by norm_num) (M - 1) hxdom hydom (by linarith : x - 1 ≤ y - 1)
  have hu := finiteSourceLayer_antitoneOn_closedDomain
   (by norm_num) (M - 1) hxdom hydom (by linarith : x - 1 ≤ y - 1)
  nlinarith
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem sigma11_finiteSourceLayer_lemma8_7_even_endpoint
  {S : BoundingSieve} {D z v w σ K : ℝ} {M : ℕ}
  (hM : Even M) (hM2 : 2 ≤ M)
  (hσ : 2 ≤ σ)
  (hD : 1 < D) (hz2 : 2 ≤ z) (hv2 : 2 ≤ v) (hw2 : 2 ≤ w)
  (hwv : w ≤ v) (hvz : v ≤ z)
  (hz : z = D ^ (1 / (2 : ℝ)))
  (hv : v = D ^ (1 / (2 : ℝ)))
  (hw : w = D ^ (1 / σ))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  suzukiLemmaEightSevenPrimeSum S D w v z
    (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
   (1 / (2 : ℝ)) *
     (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) +
    (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
     log w) := by
 let H : ℝ → ℝ := sigma11EvenEndpointClamp M
 obtain ⟨hcont, hnonneg, hanti⟩ :=
  sigma11EvenEndpointClamp_conditions hM hM2 hσ
 have h87 := suzukiLemmaEightSevenDimensionOne hD hz2 hv2 hw2 hwv hvz
  hz hv hw hcont hnonneg hanti hK hlocal
 have hcoord : ∀ x ∈ Set.Icc w v,
   log D / log x ∈ Set.Icc (2 : ℝ) σ := by
  intro x hx
  exact SuzukiPowerCoordinates.log_div_log_mem_Icc hD (by norm_num) hσ hv hw hx
 have hprime : suzukiLemmaEightSevenPrimeSum S D w v z H =
   suzukiLemmaEightSevenPrimeSum S D w v z
    (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) := by
  unfold suzukiLemmaEightSevenPrimeSum
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (Finset.mem_filter.mp hp).2
  have ht := hcoord (p : ℝ) ⟨hp'.1, hp'.2.le⟩
  rw [show H (log D / log p) =
    finiteSourceLayer 1 2 (M - 1) (log D / log p - 1) by
   exact sigma11EvenEndpointClamp_eq_of_two_le M ht.1]
 have hint : (∫ t in (2 : ℝ)..σ, H t) =
   ∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1) := by
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le hσ]
  intro t ht
  exact sigma11EvenEndpointClamp_eq_of_two_le M ht.1
 have hH2 : sigma11EvenEndpointClamp M 2 =
   finiteSourceLayer 1 2 (M - 1) 1 := by
  norm_num [sigma11EvenEndpointClamp]
 rw [hprime, hint, hH2] at h87
 norm_num at h87 ⊢
 simpa only [mul_one] using h87
end
private theorem one_step_closed_predecessor
  {β s τ σ : ℝ} {n : ℕ} (hβ : 1 < β) (hn : 2 ≤ n)
  (hsdom : s ∈ KappaOneModel.parityDomain β n)
  (hτclosed : τ - 1 ∈ KappaOneModel.closedDomain β (n - 1))
  (hsτ : s ≤ τ) (hτσ : τ ≤ σ) :
  (1 / s) * (∫ t in τ..σ, suzukiLayer 1 β (n - 1) (t - 1)) ≤
   suzukiLayer 1 β n s := by
 obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
 let f : ℝ → ℝ := fun t => suzukiLayer 1 β (k + 1) (t - 1)
 let a : ℝ := recursionLower β s (k + 2)
 let b : ℝ := β + (k + 2 : ℕ)
 have hspos : 0 < s := KappaOneModel.closedDomain_pos hβ
  (KappaOneModel.parityDomain_subset_closedDomain β (k + 2) hsdom)
 have hpred : k + 2 - 1 = k + 1 := by omega
 rw [hpred] at hτclosed
 have hthreshold : β + KappaOneModel.eps (k + 2) ≤ τ := by
  unfold KappaOneModel.closedDomain at hτclosed
  simp only [Set.mem_Ici] at hτclosed
  have he := KappaOneModel.eps_succ_succ_add k
  have heR : (KappaOneModel.eps (k + 2) : ℝ) +
    KappaOneModel.eps (k + 1) = 1 := by exact_mod_cast he
  linarith
 have hab : a ≤ b := by
  dsimp [a, b]
  exact (KappaOneModel.lower_mem β s (k + 2)).2
 have hthra : β + KappaOneModel.eps (k + 2) ≤ a := by
  dsimp [a]
  exact (KappaOneModel.lower_mem β s (k + 2)).1
 have haτ : a ≤ τ := by
  dsimp [a]
  calc
   recursionLower β s (k + 2) ≤ max s (β + KappaOneModel.eps (k + 2)) :=
    min_le_left _ _
   _ ≤ τ := max_le hsτ hthreshold
 have hmodelcont : ContinuousOn
   (fun t : ℝ => KappaOneModel.layer β (k + 1) (t - 1))
   (Set.Icc a (max b σ)) := by
  apply (KappaOneModel.regular hβ (k + 1)).continuous.comp
   (continuous_id.sub continuous_const).continuousOn
  intro t ht
  exact KappaOneModel.shifted_mem_previous (hthra.trans ht.1)
 have hfcont : ContinuousOn f (Set.Icc a (max b σ)) := by
  apply hmodelcont.congr
  intro t ht
  exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm
 have hfnonneg : ∀ t ∈ Set.Icc a (max b σ), 0 ≤ f t := by
  intro t ht
  rw [show f t = KappaOneModel.layer β (k + 1) (t - 1) by
   exact (KappaOneModel.layer_eq_suzukiLayer β (k + 1) (t - 1)).symm]
  exact (KappaOneModel.regular hβ (k + 1)).nonneg _
   (KappaOneModel.shifted_mem_previous (hthra.trans ht.1))
 have hfullint : IntervalIntegrable f MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact hfcont.mono (Set.Icc_subset_Icc_right (le_max_left _ _))
 have hrhs_nonneg : 0 ≤ suzukiLayer 1 β (k + 2) s := by
  rw [← KappaOneModel.layer_eq_suzukiLayer]
  exact KappaOneModel.nonneg_on_parityDomain hβ (k + 2) s hsdom
 by_cases hτb : τ ≤ b
 ·
  have hmain : (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := by
   by_cases hσb : σ ≤ b
   ·
    apply intervalIntegral.integral_mono_interval haτ hτσ hσb
    ·
     filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
     apply hfnonneg t
     exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
    ·
     exact hfullint
   ·
    have hbσ : b ≤ σ := le_of_not_ge hσb
    have hτb_int : IntervalIntegrable f MeasureTheory.volume τ b := by
     apply ContinuousOn.intervalIntegrable
     rw [Set.uIcc_of_le hτb]
     exact hfcont.mono (by
      intro t ht
      exact ⟨haτ.trans ht.1, ht.2.trans (le_max_left _ _)⟩)
    have hbσ_int : IntervalIntegrable f MeasureTheory.volume b σ := by
     apply ContinuousOn.intervalIntegrable
     rw [Set.uIcc_of_le hbσ]
     exact hfcont.mono (by
      intro t ht
      exact ⟨hab.trans ht.1, ht.2.trans (le_max_right _ _)⟩)
    have hsuffix : (∫ t in b..σ, f t) = 0 := by
     calc
      (∫ t in b..σ, f t) = ∫ _t in b..σ, (0 : ℝ) := by
       apply intervalIntegral.integral_congr
       rw [Set.uIcc_of_le hbσ]
       intro t ht
       dsimp [f, b]
       apply suzukiLayer_eq_zero_of_le
       have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
        push_cast
        ring
       dsimp [b] at ht
       rw [hcast] at ht
       linarith [ht.1]
      _ = 0 := intervalIntegral.integral_zero
    rw [← intervalIntegral.integral_add_adjacent_intervals hτb_int hbσ_int,
     hsuffix, add_zero]
    apply intervalIntegral.integral_mono_interval haτ hτb le_rfl
    ·
     filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
     apply hfnonneg t
     exact ⟨ht.1.le, ht.2.trans (le_max_left _ _)⟩
    ·
     exact hfullint
  have hraw : (∫ t in τ..σ, f t) ≤ suzukiLayerNumerator 1 β (k + 2) s := by
   calc
    (∫ t in τ..σ, f t) ≤ ∫ t in a..b, f t := hmain
    _ = suzukiLayerNumerator 1 β (k + 2) s := by
     symm
     simpa [a, b, f] using
      SuzukiFiniteContinuousLayers.suzukiLayerNumerator_eq_sourceRecursion_of_two_le
       β s (by omega : 2 ≤ k + 2)
  have hscale := mul_le_mul_of_nonneg_left hraw (by positivity : 0 ≤ 1 / s)
  rw [← rpow_mul_suzukiLayer 1 β (k + 2) hspos] at hscale
  simpa [f, one_div, hspos.ne'] using hscale
 ·
  have hbτ : b ≤ τ := le_of_not_ge hτb
  have hzero : (∫ t in τ..σ, f t) = 0 := by
   calc
    (∫ t in τ..σ, f t) = ∫ _t in τ..σ, (0 : ℝ) := by
     apply intervalIntegral.integral_congr
     rw [Set.uIcc_of_le hτσ]
     intro t ht
     dsimp [f, b] at hbτ ⊢
     apply suzukiLayer_eq_zero_of_le
     have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      ring
     rw [hcast] at hbτ
     linarith [ht.1]
    _ = 0 := intervalIntegral.integral_zero
  rw [hpred]
  rw [show (∫ t in τ..σ, suzukiLayer 1 β (k + 1) (t - 1)) = 0 by
   simpa [f] using hzero, mul_zero]
  exact hrhs_nonneg
theorem Sigma11FiniteLayerMajorization_even_endpoint
  {M : ℕ} (hM : Even M) (hM2 : 2 ≤ M) {σ : ℝ} (hσ : 2 ≤ σ) :
  (1 / (2 : ℝ)) *
    (∫ t in (2 : ℝ)..σ, finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤
   finiteSourceLayer 1 2 M 2 := by
 classical
 rw [integral_finiteSourceLayer_shift_eq_recursionIntegrand]
 unfold finiteSourceRecursionIntegrand
 have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
 have hpred : (M - 1) % 2 = 1 := by omega
 have hclosed : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (M - 1) := by
  simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
  norm_num
 have hsdom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 M := by
  unfold KappaOneModel.parityDomain
  rw [if_neg (by omega : M % 2 ≠ 1)]
  change (2 : ℝ) ≤ 2
  exact le_rfl
 have hint : ∀ n ∈ SwitchingPrinciple.finiteSourceRecursionIndices M,
   IntervalIntegrable (fun t => suzukiLayer 1 2 (n - 1) (t - 1))
    MeasureTheory.volume 2 σ := by
  intro n hn
  have hn' := Finset.mem_filter.mp hn
  have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn'.1).1
  have hnN : n ≤ M := (Finset.mem_Icc.mp hn'.1).2
  have hpredpar : (n - 1) % 2 = (M - 1) % 2 := by omega
  have hdom : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (n - 1) := by
   unfold KappaOneModel.closedDomain KappaOneModel.eps at hclosed ⊢
   simpa [hpredpar] using hclosed
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hσ]
  apply ((KappaOneModel.regular (by norm_num) (n - 1)).continuous.congr
   (fun x _ => (KappaOneModel.layer_eq_suzukiLayer 2 (n - 1) x).symm)).comp
   (continuous_id.sub continuous_const).continuousOn
  intro t ht
  unfold KappaOneModel.closedDomain KappaOneModel.eps at hdom ⊢
  simp only [Set.mem_Ici] at hdom ⊢
  change (2 : ℝ) - (((n - 1) % 2 : ℕ) : ℝ) ≤ t - 1
  calc
   (2 : ℝ) - (((n - 1) % 2 : ℕ) : ℝ) ≤ (1 : ℝ) := hdom
   _ ≤ t - 1 := by linarith [ht.1]
 rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
 calc
  (∑ n ∈ SwitchingPrinciple.finiteSourceRecursionIndices M,
    (1 / (2 : ℝ)) * ∫ t in (2 : ℝ)..σ,
     suzukiLayer 1 2 (n - 1) (t - 1)) ≤
    ∑ n ∈ SwitchingPrinciple.finiteSourceRecursionIndices M, suzukiLayer 1 2 n 2 := by
   apply Finset.sum_le_sum
   intro n hn
   have hn' := Finset.mem_filter.mp hn
   have hnmem := Finset.mem_Icc.mp hn'.1
   have hnpar : n % 2 = M % 2 := hn'.2
   have hpredpar : (n - 1) % 2 = (M - 1) % 2 := by omega
   apply one_step_closed_predecessor (by norm_num) hnmem.1
   ·
    simpa [KappaOneModel.parityDomain, hnpar] using hsdom
   ·
    unfold KappaOneModel.closedDomain KappaOneModel.eps at hclosed ⊢
    simp only [hpredpar, hpred, Nat.cast_one, Set.mem_Ici]
    norm_num
   ·
    exact le_rfl
   ·
    exact hσ
  _ ≤ finiteSourceLayer 1 2 M 2 := by
   unfold SwitchingPrinciple.finiteSourceRecursionIndices finiteSourceLayer
   rw [← Finset.sum_filter]
   apply Finset.sum_le_sum_of_subset_of_nonneg
   ·
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
   ·
    intro n hn hnnot
    have hn' := Finset.mem_filter.mp hn
    have hndom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 n := by
     simpa [KappaOneModel.parityDomain, hn'.2] using hsdom
    rw [← KappaOneModel.layer_eq_suzukiLayer]
    exact KappaOneModel.nonneg_on_parityDomain (by norm_num) n 2 hndom
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem caseI_evenEndpointSigma11Edge
  (S : BoundingSieve) {M D : ℕ} {K σ : ℝ}
  (hM : Even M) (hM2 : 2 ≤ M) (hσ : 2 ≤ σ)
  (hD : 1 < (D : ℝ))
  (hroot2 : 2 ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
  (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
  (hwroot : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (2 : ℝ)))
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  CaseIEvenEndpointSigma11Edge S M D K σ := by
 let w : ℝ := (D : ℝ) ^ (1 / σ)
 let v : ℝ := (D : ℝ) ^ (1 / (2 : ℝ))
 let r : ℝ := (D : ℝ) ^ (1 / (2 : ℝ))
 let z : ℕ := ⌈r⌉₊
 have h87 := sigma11_finiteSourceLayer_lemma8_7_even_endpoint
  (S := S) (D := (D : ℝ)) (z := r) (v := v) (w := w)
  (σ := σ) (K := K) (M := M) hM hM2 hσ hD hroot2 hroot2 hw2
  hwroot le_rfl rfl rfl rfl hK hlocal
 have hmain := Sigma11FiniteLayerMajorization_even_endpoint hM hM2 hσ
 have hprime := h87.trans (add_le_add hmain le_rfl)
 have hscale := mul_le_mul_of_nonneg_left hprime (sieveDepthVolume_pos S z).le
 unfold CaseIEvenEndpointSigma11Edge
 rw [sigmaEleven_eq_lemmaEightSevenPrimeSum_natCeil
  S 2 σ 2 w v r M D z rfl rfl le_rfl rfl]
 change suzukiVProduct S z *
   suzukiLemmaEightSevenPrimeSum S (D : ℝ) w v r
    (fun t => finiteSourceLayer 1 2 (M - 1) (t - 1)) ≤ _
 simpa only [w, z, r, mul_add, mul_assoc] using hscale
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem evenEndpoint_carrier_scale
  (S : BoundingSieve) {D Dmin : ℕ} {σ : ℝ}
  (_hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
  CarrierQuotientThresholdGeometry S.prodPrimes.primeFactors D Dmin σ 2 := by
 intro p hp
 have hp' := hp
 simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
 have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp'.1
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) := hp'.2.2
 have hsquareR : (p : ℝ) ^ (2 : ℕ) < (D : ℝ) := by
  have hiff := Real.lt_rpow_inv_iff_of_pos
   (x := (p : ℝ)) (y := (D : ℝ)) (z := (2 : ℝ))
   (by positivity) (by positivity) (by norm_num)
  norm_num [one_div] at hiff hpRoot ⊢
  exact hiff.mp hpRoot
 have hsquare : p ^ 2 < D := by exact_mod_cast hsquareR
 by_cases hminp : Dmin ≤ p
 ·
  calc
   Dmin * p ≤ p * p := Nat.mul_le_mul_right p hminp
   _ = p ^ 2 := by ring
   _ ≤ D := Nat.le_of_lt hsquare
 ·
  have hpmin : p < Dmin := Nat.lt_of_not_ge hminp
  calc
   Dmin * p ≤ Dmin * Dmin := Nat.mul_le_mul_left Dmin (Nat.le_of_lt hpmin)
   _ = Dmin ^ 2 := by ring
   _ ≤ D := hD
theorem evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ) (M D Dmin : ℕ)
  (hDmin : 2 ≤ Dmin) (hM : Even M) (hM2 : 2 ≤ M) (hD : 4 ≤ D)
  (hscale : CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D Dmin
    (sourceSigma (D : ℝ) d) 2)
  (hrecursiveSigma : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D
    (sourceSigma (D : ℝ) d) 2,
   recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d)
  (hError : ∀ p ∈ sigmaOneCarrier
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊) D
    (sourceSigma (D : ℝ) d) 2,
   errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
    errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p))
  (hC : 0 ≤ C)
  (hIH : Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) Dmin) :
  PointwiseInductionContract
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊)
   (suzukiActualT S) (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ M D (sourceSigma (D : ℝ) d) 2 := by
 let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
 have hpkt := lemma144_caseI_even_endpoint_source_packet S hM hM2 hD (z := z) rfl
 have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
  intro p hp; exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
 have hnatural : NaturalCeilPointwiseInductionContract
   (suzukiSupportedBelow S z) (suzukiActualT S)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ M D (sourceSigma (D : ℝ) d) 2 := by
  intro p hp
  have hpS := (Finset.mem_filter.mp hp).1
  have hpPrime := hprime p hpS
  have hqThreshold := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
  exact hIH (D ⌈/⌉ p) p hqThreshold hq2 hpPrime.two_le
   (recursiveCoordinate D p) (hpkt p hpS).2.1
   (hrecursiveSigma p hp) (recursiveCoordinate_power_identity hpPrime.two_le hq2)
 apply naturalCeilContract_to_sourceCoordinate
  (suzukiSupportedBelow S z) (suzukiActualT S)
  (fun p => suzukiVProduct S p)
  (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  2 C K Δ M D (sourceSigma (D : ℝ) d) 2
 ·
  intro p _; exact (sieveDepthVolume_pos S p).le
 ·
  exact hC
 ·
  intro p hp
  have hpPrime := hprime p (Finset.mem_filter.mp hp).1
  have hqThreshold := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqThreshold
  exact (Real.log_pos (by exact_mod_cast (show 1 < D ⌈/⌉ p by omega))).le
 ·
  intro p hp; exact (hpkt p (Finset.mem_filter.mp hp).1).2.2
 ·
  exact hError
 ·
  simpa [z] using hnatural
private theorem finiteSourceLayer_continuousOn_closedDomain_even
  {β : ℝ} (hβ : 1 < β) (N : ℕ) :
  ContinuousOn (finiteSourceLayer 1 β N) (KappaOneModel.closedDomain β N) := by
 exact MathlibNt.SieveTheory.finiteSourceLayer_continuousOn_closedDomain hβ N
theorem lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  ∃ L : ℝ, 1 ≤ L ∧ ∀ M : ℕ, Even M → 2 ≤ M →
   finiteSourceLayer 1 2 (M - 1) 1 ≤
    L * H.T (ErrorSign.ofDepth M).opposite 1 := by
 obtain ⟨L, hL, hmajor⟩ := lemma132_finiteLayerHatUniform_slack hH
 refine ⟨L, hL, ?_⟩
 intro M hM hM2
 have hpred : (M - 1) % 2 = 1 := by
  have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
  omega
 have hMpred : 1 ≤ M - 1 := by omega
 let F : ℝ → ℝ := fun x => x * finiteSourceLayer 1 2 (M - 1) x
 let G : ℝ → ℝ := fun x => L * x ^ 2 * H.T (ErrorSign.ofDepth (M - 1)) x
 have hclosed : (1 : ℝ) ∈ KappaOneModel.closedDomain 2 (M - 1) := by
  simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
  norm_num
 have hFC : ContinuousWithinAt F (KappaOneModel.closedDomain 2 (M - 1)) 1 := by
  apply continuousWithinAt_id.mul
  exact (finiteSourceLayer_continuousOn_closedDomain_even (by norm_num) (M - 1))
   1 hclosed
 have hGC : ContinuousAt G 1 := by
  dsimp [G]
  have hTcont := (hH.continuous (ErrorSign.ofDepth (M - 1))).continuousAt
   (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact (continuousAt_const.mul (continuousAt_id.pow 2)).mul hTcont
 have hsub : Set.Ioi (1 : ℝ) ⊆ KappaOneModel.closedDomain 2 (M - 1) := by
  intro x hx
  change (1 : ℝ) < x at hx
  simp [KappaOneModel.closedDomain, KappaOneModel.eps, hpred]
  linarith
 have hFt : Tendsto F (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (F 1)) :=
  hFC.mono_left (nhdsWithin_mono 1 hsub)
 have hGt : Tendsto G (𝓝[Set.Ioi (1 : ℝ)] 1) (𝓝 (G 1)) :=
  hGC.tendsto.mono_left inf_le_left
 have hEventually : ∀ᶠ x in 𝓝[Set.Ioi (1 : ℝ)] 1, F x ≤ G x := by
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxdom : x ∈ KappaOneModel.parityDomain 2 (M - 1) := by
   simp [KappaOneModel.parityDomain, hpred]
   norm_num
   exact hx
  exact hmajor (M - 1) x hMpred hxdom
 have hlim : F 1 ≤ G 1 := le_of_tendsto_of_tendsto hFt hGt hEventually
 dsimp [F, G] at hlim
 rw [ErrorSign.ofDepth_pred_eq_opposite (by omega : 1 ≤ M)] at hlim
 simpa using hlim
theorem caseI1423EndpointSourceBounds_evenEndpoint_explicit
    (S : BoundingSieve) (H : Section13HatLayers) (C K d Δ L R : ℝ)
    (hH : Section13HatSourceContract H) (hC : 0 < C)
    (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1) (_hd : 7 / (1 - Δ) < d)
    (hL : 1 ≤ L)
    (hfinite : ∀ M : ℕ, Even M → 2 ≤ M →
      finiteSourceLayer 1 2 (M - 1) 1 ≤
        L * H.T (ErrorSign.ofDepth M).opposite 1)
    (hR : 1 ≤ R)
    (hratio : ∀ (sign : ErrorSign) (s σ : ℝ), 2 ≤ s → s ≤ σ →
      proposition131iiiReverseRatio H sign s ≤
        R * (σ * log (exp 1 * σ))) :
    ∀ (D M : ℕ), 3 ≤ D →
        K ^ 2 * sourceSigma (D : ℝ) d ^ 3 *
            log (exp 1 * sourceSigma (D : ℝ) d) *
            log (log (D : ℝ)) /
            (log (D : ℝ)) ^ (1 - Δ) ≤ 1 →
        Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
        let σ := sourceSigma (D : ℝ) d
        let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
        let B := sigma12InheritedBudget S H M D z C K d Δ 2
        suzukiVProduct S z *
            (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
              log ((D : ℝ) ^ (1 / σ))) ≤
            (6 * L * R / (C * exp (sqrt K))) *
              caseI1423RemainderUnit B (D : ℝ) σ ∧
          caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
            (12 * R) * caseI1423RemainderUnit B (D : ℝ) σ := by
  let E : ℝ := exp (sqrt K)
  let A11 : ℝ := 6 * L * R / (C * E)
  let A12 : ℝ := 12 * R
  have hE : 0 < E := Real.exp_pos _
  intro D M hD3 hscalar hM hM2 h2σ
  dsimp only
  let σ := sourceSigma (D : ℝ) d
  let z := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
  let E0 := errorEnvelope H M (D : ℝ) d 2
  have hD : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hlog : 0 < log (D : ℝ) := Real.log_pos hD
  have hlog1 : 1 < log (D : ℝ) := by
    have he : exp 1 < (D : ℝ) := by
      calc exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
           _ ≤ (D : ℝ) := by exact_mod_cast (show 3 ≤ D by omega)
    exact (Real.lt_log_iff_exp_lt (by positivity : 0 < (D : ℝ))).2 he
  have hll : 0 < log (log (D : ℝ)) := Real.log_pos hlog1
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hlogσ : 0 < log (exp 1 * σ) := by
    rw [Real.log_mul (Real.exp_ne_zero 1) (ne_of_gt hσ0), Real.log_exp]
    have := Real.log_nonneg (by linarith : 1 ≤ σ)
    linarith
  have hE0 : 0 ≤ E0 := by
    dsimp [E0]
    exact errorEnvelope_nonneg H M hD (by norm_num)
      (hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)).le
  have hrev := hratio (ErrorSign.ofDepth M) 2 σ (by norm_num) h2σ
  have hfin := hfinite M hM hM2
  have htransport : finiteSourceLayer 1 2 (M - 1) 1 ≤
      L * R * (σ * log (exp 1 * σ)) * E0 := by
    have hTpos := hH.positive (ErrorSign.ofDepth M) 2 (by norm_num)
    have hquot := (div_le_iff₀ hTpos).mp hrev
    have hpert : 2 * H.T (ErrorSign.ofDepth M) 2 ≤ E0 := by
      dsimp [E0, errorEnvelope, Section13HatLayers.kappaHat]
      norm_num [Real.rpow_one]
      have hbase : 1 ≤ 1 + (2 : ℝ) ^ d / log (D : ℝ) := by
        have : 0 ≤ (2 : ℝ) ^ d / log (D : ℝ) :=
          div_nonneg (Real.rpow_nonneg (by norm_num) _) hlog.le
        linarith
      have hp := Real.one_le_rpow hbase (by norm_num : (0 : ℝ) ≤ 2)
      have hsp : 1 * (2 * H.T (ErrorSign.ofDepth M) 2) ≤
          (1 + (2 : ℝ) ^ d / log (D : ℝ)) ^ (2 : ℝ) *
            (2 * H.T (ErrorSign.ofDepth M) 2) :=
        mul_le_mul_of_nonneg_right hp (mul_nonneg (by norm_num) hTpos.le)
      simpa [errorEnvelope, Section13HatLayers.kappaHat,
        Real.rpow_one, mul_assoc] using hsp
    calc
      finiteSourceLayer 1 2 (M - 1) 1 ≤
          L * H.T (ErrorSign.ofDepth M).opposite 1 := hfin
      _ ≤ L * ((R * (σ * log (exp 1 * σ))) *
          (2 * H.T (ErrorSign.ofDepth M) 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith [hL])
        norm_num at hquot
        have hA : 0 ≤ R * (σ * log (exp 1 * σ)) := by positivity
        calc
          H.T (ErrorSign.ofDepth M).opposite 1 ≤
              R * (σ * log (exp 1 * σ)) * H.T (ErrorSign.ofDepth M) 2 := hquot
          _ ≤ R * (σ * log (exp 1 * σ)) *
              (2 * H.T (ErrorSign.ofDepth M) 2) :=
            mul_le_mul_of_nonneg_left (by linarith [hTpos.le]) hA
      _ ≤ L * ((R * (σ * log (exp 1 * σ))) * E0) := by gcongr
      _ = L * R * (σ * log (exp 1 * σ)) * E0 := by ring
  have hq : qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
      2 * R * (σ * log (exp 1 * σ)) * E0 := by
    have hfixed := caseISigma12_qD_le_fixedFactor_mul_errorEnvelope
      hH.toSection13HatContract M (D := (D : ℝ)) (d := d) (Δ := Δ)
        (s := (2 : ℝ)) hD (by norm_num)
    norm_num [caseISigma12QDFixedFactor, proposition131iiiReverseRatio] at hfixed
    norm_num [proposition131iiiReverseRatio] at hrev
    have hratio0 : 0 ≤ H.T (ErrorSign.ofDepth M).opposite 1 /
        H.T (ErrorSign.ofDepth M) 2 :=
      div_nonneg (hH.positive _ _ (by norm_num)).le
        (hH.positive _ _ (by norm_num)).le
    have hpow : (2 : ℝ) ^ Δ ≤ 2 := by
      calc
        (2 : ℝ) ^ Δ ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hΔ1.le
        _ = 2 := by norm_num
    have hfac : (2 : ℝ) ^ Δ *
        (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) ≤
        2 * (R * (σ * log (exp 1 * σ))) :=
      mul_le_mul hpow hrev hratio0 (by positivity)
    calc
      qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2 ≤
          (2 : ℝ) ^ Δ *
            (H.T (ErrorSign.ofDepth M).opposite 1 / H.T (ErrorSign.ofDepth M) 2) * E0 := hfixed
      _ ≤ (2 * (R * (σ * log (exp 1 * σ)))) * E0 :=
        mul_le_mul_of_nonneg_right hfac hE0
      _ = 2 * R * (σ * log (exp 1 * σ)) * E0 := by ring
  have hpowden : (log (D : ℝ)) ^ (1 - Δ) ≤ log (D : ℝ) := by
    calc
      (log (D : ℝ)) ^ (1 - Δ) ≤ (log (D : ℝ)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog1.le (by linarith)
      _ = log (D : ℝ) := by norm_num
  have hpowe : (log (D : ℝ)) ^ (-Δ) * log (D : ℝ) =
      (log (D : ℝ)) ^ (1 - Δ) := by
    calc
      (log (D : ℝ)) ^ (-Δ) * log (D : ℝ) =
          (log (D : ℝ)) ^ (-Δ) * (log (D : ℝ)) ^ (1 : ℝ) := by norm_num
      _ = (log (D : ℝ)) ^ (-Δ + 1) := (Real.rpow_add hlog _ _).symm
      _ = (log (D : ℝ)) ^ (1 - Δ) := by ring_nf
  have hscalarMul : K ^ 2 * σ ^ 3 * log (exp 1 * σ) *
      log (log (D : ℝ)) ≤ (log (D : ℝ)) ^ (1 - Δ) :=
    (div_le_one (by positivity)).mp (by simpa [σ] using hscalar)
  constructor
  · have hCutoffLog : log ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
        log (D : ℝ) / sourceSigma (D : ℝ) d :=
      log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)
    rw [hCutoffLog]
    have hnorm := h2Sieve_evenEndpoint_sigma11_normalization K σ
      (log (exp 1 * σ)) (log (D : ℝ))
      (log (log (D : ℝ))) Δ hlog hll hσ0 hscalarMul hpowe
    have hL0 : 0 ≤ L := by linarith [hL]
    have hR0 : 0 ≤ R := by linarith [hR]
    calc
      suzukiVProduct S z *
          (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
            (log (D : ℝ) / σ)) =
          6 * suzukiVProduct S z * (K ^ 2 * σ / log (D : ℝ)) *
            finiteSourceLayer 1 2 (M - 1) 1 :=
        h2Sieve_evenEndpoint_sigma11_front _ _ _ _ _ hlog hσ0
      _ ≤ 6 * suzukiVProduct S z * (K ^ 2 * σ / log (D : ℝ)) *
          (L * R * (σ * log (exp 1 * σ)) * E0) := by
        apply mul_le_mul_of_nonneg_left htransport
        exact mul_nonneg
          (mul_nonneg (by norm_num) (sieveDepthVolume_pos S (z : ℝ)).le)
          (div_nonneg (mul_nonneg (sq_nonneg K) hσ0.le) hlog.le)
      _ = 6 * L * R * suzukiVProduct S z * E0 *
          (K ^ 2 * σ ^ 2 * log (exp 1 * σ) / log (D : ℝ)) := by ring
      _ ≤ 6 * L * R * suzukiVProduct S z * E0 *
          ((log (D : ℝ)) ^ (-Δ) /
            (log (log (D : ℝ)) * σ)) := by
        apply mul_le_mul_of_nonneg_left hnorm
        exact mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg (by norm_num) hL0) hR0)
              (sieveDepthVolume_pos S (z : ℝ)).le) hE0
      _ = A11 * caseI1423RemainderUnit
          (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
        dsimp [A11, E, E0, caseI1423RemainderUnit, sigma12InheritedBudget]
        exact h2Sieve_evenEndpoint_sigma11_budget L R C (exp √K)
          (suzukiVProduct S (z : ℝ))
          (errorEnvelope H M (D : ℝ) d 2) ((log (D : ℝ)) ^ (-Δ))
          (log (log (D : ℝ))) σ hC (Real.exp_pos _) hll hσ0
  · unfold caseI1423Sigma12Endpoint caseI1423RemainderUnit sigma12InheritedBudget
    have hCutoffLog : log ((D : ℝ) ^ (1 / sourceSigma (D : ℝ) d)) =
        log (D : ℝ) / sourceSigma (D : ℝ) d :=
      log_rpow_one_div_sourceSigma (D := (D : ℝ)) (d := d) (by positivity)
    rw [hCutoffLog]
    dsimp [σ, z, A12, E, E0] at hq ⊢
    have hfront := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hE.le)
        (sieveDepthVolume_pos S (z : ℝ)).le)
        (Real.rpow_nonneg hlog.le (-Δ)))
    have hscalar12Mul : K ^ 2 * σ ^ 3 * log (exp 1 * σ) *
        log (log (D : ℝ)) ≤ log (D : ℝ) :=
      hscalarMul.trans hpowden
    field_simp [ne_of_gt hlog, ne_of_gt hll, ne_of_gt hσ0] at hfront ⊢
    exact h2Sieve_evenEndpoint_sigma12_algebra
      (qD H (ErrorSign.ofDepth M).opposite (D : ℝ) d Δ 2)
      (suzukiVProduct S (z : ℝ)) K R σ (log (exp 1 * σ)) E0
      (log (log (D : ℝ))) (log (D : ℝ))
      (by linarith [hR]) hσ0 hE0 (sieveDepthVolume_pos S (z : ℝ)).le hll.le
      (by simpa [mul_comm] using hfront) hscalar12Mul
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
variable [hRatio : H2SieveReverseRatioBound]
variable [hPrimeSum : H2SievePrimeSumBound]
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
include hCutoffGeometry hRatio hPrimeSum hHighCoordinate
theorem exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
  (H : Section13HatLayers) {d Δ Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
  ∃ C1min CB : ℝ, 1 ≤ C1min ∧ 0 < CB ∧
   ∀ (S : BoundingSieve) (C1 C K : ℝ) (M D : ℕ),
    C1min ≤ C1 → max 3 CB ≤ C → 2 ≤ K →
    HasDimensionOneLocalProductBound S K →
    Even M → 2 ≤ M →
    C1 * K ^ Θ < log (D : ℝ) →
    Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
    suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
     suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
      finiteSourceLayer 1 2 M 2 +
     sigma12InheritedBudget S H M D
      ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2 := by
 have hd1 : 1 < d := by
  have hden : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
  have hdenlt : 1 - Δ < 1 := by linarith [hsrc.hDelta_pos]
  have hseven : 7 < 7 / (1 - Δ) := by
   apply (lt_div_iff₀ hden).2
   nlinarith
  linarith [hsrc.h14_1]
 obtain ⟨L, hL, hfinite⟩ :=
  lemma132_finiteSourceLayer_evenEndpoint_uniform_sourceLargeConsumer hH
 obtain ⟨R, hR, _hratio⟩ :=
  proposition131iii_uniform_reverse_adjacent_ratio_of_source hH
 let Amax : ℝ := 1 + 2 * L * R + 12 * R
 have hAmax : 0 ≤ Amax := by dsimp [Amax]; positivity
 obtain ⟨C1coef, hC1coef, hcoef⟩ :=
  exists_caseISourceOrderCoefficient_sourceLargeLog_uniform
   hAmax hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.hTheta_pos
 obtain ⟨C1scalar, hC1scalar, hscalar⟩ :=
  exists_caseI1423_sourceScalar_sourceLargeLog_uniform_of_source hsrc
 obtain ⟨C1B, CB, hC1B, hCB, hcaseB⟩ :=
  claim145_caseB_sigmaZero_uniform_even_in_S H hsrc.hDelta_pos
   hsrc.hDelta_lt hsrc.h14_1 hsrc.one_le_theta hH
 obtain ⟨D12, hD12pos, h12⟩ :=
  exists_sigmaTwelve_internal_contraction_binderUniform_in_S
   (H := H) hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
 obtain ⟨D146, hD146pos, h146⟩ :=
  eventually_claim14_6_full_internal_at_sourceSigma
   hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
 obtain ⟨Dg, hDgpos, hg⟩ := exists_caseI_preThreshold_geometry_packet d hd1
 obtain ⟨Dσ, hDσpos, hσlarge⟩ := exists_sourceSigma_three_threshold d hsrc.d_pos
 obtain ⟨Drec, hrec⟩ := eventually_atTop.1
  (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
 obtain ⟨Derr, herr⟩ := eventually_atTop.1
  (eventually_caseI_errorEnvelope_transport_uniform_in_S
   H hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt)
 let Dcut : ℝ := max 4 (max D12 (max D146
  (max Dg (max Dσ (max (Drec : ℝ) (Derr : ℝ))))))
 have hDcut : 0 < Dcut := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
 obtain ⟨C1cut, hC1cut, hcut⟩ :=
  exists_sourceLargeLog_fixedThreshold_of_source hsrc Dcut hDcut
 let C1min : ℝ := max 1 (max C1coef (max C1scalar (max C1B C1cut)))
 have hC1min : 1 ≤ C1min := le_max_left _ _
 refine ⟨C1min, CB, hC1min, hCB, ?_⟩
 intro S C1 C K M D hC1 hCcommon hK hlocal hM hM2 hlarge hglobal
 have hCBC : CB ≤ C := (le_max_right 3 CB).trans hCcommon
 have hC3 : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
 have hCpos : 0 < C := by linarith
 obtain ⟨hC1one, hcoefC1, hscalarC1, hcaseBC1, hcutC1⟩ :
   1 ≤ C1 ∧ C1coef ≤ C1 ∧ C1scalar ≤ C1 ∧ C1B ≤ C1 ∧ C1cut ≤ C1 := by
  simpa only [C1min, max_le_iff] using hC1
 have hDpos : 0 < (D : ℝ) := by
  exact_mod_cast (show 0 < D by
   by_contra hn
   have hD0 : D = 0 := by omega
   subst D
   norm_num at hlarge
   have hC10 : 0 ≤ C1 :=
    (show (0 : ℝ) ≤ 1 by norm_num).trans (hC1min.trans hC1)
   have hKpow : 0 ≤ K ^ Θ := Real.rpow_nonneg (by linarith) _
   nlinarith [mul_nonneg hC10 hKpow])
 have hDcutD : Dcut < (D : ℝ) := hcut C1 K (D : ℝ) hcutC1 hK hDpos hlarge
 obtain ⟨hD4real, hD12, hD146, hDg, hDσ, hDrecReal, hDerrReal⟩ :
   (4 : ℝ) ≤ D ∧ D12 ≤ D ∧ D146 ≤ D ∧ Dg ≤ D ∧ Dσ ≤ D ∧
    (Drec : ℝ) ≤ D ∧ (Derr : ℝ) ≤ D := by
  simpa only [Dcut, max_le_iff] using hDcutD.le
 have hD4 : 4 ≤ D := by exact_mod_cast hD4real
 have hD3 : 3 ≤ D := by omega
 have hD2 : 2 ≤ D := by omega
 have hDrec : Drec ≤ D := by exact_mod_cast hDrecReal
 have hDerr : Derr ≤ D := by exact_mod_cast hDerrReal
 have hσ3 : (3 : ℝ) ≤ sourceSigma (D : ℝ) d := hσlarge _ hDσ
 have h2σ : (2 : ℝ) ≤ sourceSigma (D : ℝ) d := by linarith
 have g := hg D M hDg 2 (by norm_num) h2σ
 let σ : ℝ := sourceSigma (D : ℝ) d
 let z : ℕ := ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊
 have hz : z = ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ := rfl
 have hDreal : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
 have hprime : ∀ p ∈ suzukiSupportedBelow S z, p.Prime := by
  intro p hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
 have toFull : ∀ p, p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2 →
   p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
  intro p hp
  simpa only [sigmaOneCarrier, suzukiSupportedBelow, Finset.mem_filter] using
   ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1,
    (Finset.mem_filter.mp hp).2⟩
 have hscale : CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S z) D 2 σ 2 := by
  intro p hp
  exact evenEndpoint_carrier_scale S (by norm_num) (by norm_num [show 4 ≤ D from hD4])
   p (toFull p hp)
 have hrecursiveD := hrec D hDrec S
 have hrecursiveSigma : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
   recursiveCoordinate D p ≤ sourceSigma ((D ⌈/⌉ p : ℕ) : ℝ) d := by
  intro p hp
  exact hrecursiveD 2 (by norm_num) p (toFull p hp)
 have hinheritedFull : ∀ p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (M - 1) := by
  intro p hp
  apply lemma144_caseI_even_endpoint_inherited_domain S hM hM2 hD4 hz p
  apply Finset.mem_filter.mpr
  exact ⟨(Finset.mem_filter.mp hp).1,
   (nat_lt_natCeil_iff_lt_real (natCast_rpow_one_div_pos (by omega) (2 : ℝ)) hz).2
    (Finset.mem_filter.mp hp).2.2⟩
 have herrorD := herr D hDerr S
 have herror : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S z) D σ 2,
   errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (recursiveCoordinate D p) ≤
    errorEnvelope H (M - 1) (D ⌈/⌉ p : ℕ) d (inheritedCoordinate D p) := by
  intro p hp
  exact herrorD M 2 (by norm_num) hinheritedFull
   (hrecursiveD 2 (by norm_num)) p (toFull p hp)
 have hpoint := evenEndpoint_pointwiseContract_of_movingIH_sourceLargeConsumer
  S H C K d Δ M D 2 (by norm_num) hM hM2 hD4 hscale hrecursiveSigma herror
   (by
    have hC3' : (3 : ℝ) ≤ C := (le_max_left 3 CB).trans hCcommon
    linarith) hglobal
 have h10 := equation14_10_finset_assembly
  (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
  (suzukiActualT S) (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
  (suzukiVProduct S z) 2 C K Δ M D σ 2
  (ne_of_gt (sieveDepthVolume_pos S z))
  (by
   intro p hp
   have hpS := (Finset.mem_filter.mp hp).1
   exact (S.nu_pos_of_prime p (hprime p hpS)
     ((Nat.mem_primeFactors.mp (Finset.mem_filter.mp hpS).1).2.1)).le) hpoint
 have h149 : suzukiActualT S M D z =
   suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
    suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ)) ((D : ℝ) ^ (1 / (2 : ℝ))) +
     suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) := by
  simpa [σ] using suzuki_equation14_9_strict (D := D) (z := z) S hM2
   (fun hOdd => (Nat.not_even_iff_odd.mpr hOdd hM).elim) g.hpowerOrder
 have h11 := caseI_evenEndpointSigma11Edge S hM hM2 h2σ hDreal
  g.hpowerS g.hpowerSigma g.hpowerOrder hK hlocal
 have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
  intro p hp hpw hpv
  have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
   simp only [sigmaOneCarrier, Finset.mem_filter]
   exact ⟨hp, hpw, hpv⟩
  exact ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
   evenEndpoint_carrier_scale S (by norm_num)
    (by norm_num [show 4 ≤ D from hD4]) p hpc⟩
 have hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (2 : ℝ)) →
   0 ≤ H.T (ErrorSign.ofDepth (M - 1)) (inheritedCoordinate D p) := by
  intro p hp hpw hpv
  have hpc : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 2 := by
   simp only [sigmaOneCarrier, Finset.mem_filter]
   exact ⟨hp, hpw, hpv⟩
  have hcoord := hinheritedFull p hpc
  have hpred : (M - 1) % 2 = 1 := by
   have hm0 : M % 2 = 0 := Nat.even_iff.mp hM
   omega
  have hcoord0 : 0 < inheritedCoordinate D p := by
   simp only [KappaOneModel.parityDomain, hpred, if_pos, Set.mem_Ioi] at hcoord
   norm_num at hcoord
   linarith
  exact (hH.positive _ _ hcoord0).le
 have hEvenLower : 2 + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
  have hnotOdd : ¬ Odd M := fun ho => (Nat.not_even_iff_odd.mpr ho) hM
  simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
 have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon ≤ (2 : ℝ) := by
  rw [hH.betaHat_eq]
  exact hEvenLower
 obtain ⟨q12, hq12, _h12raw, h12q⟩ :=
  h12 S C K hK hlocal (by linarith [hCcommon]) D M 2 z hD12
   (by norm_num) hEvenLower (by linarith [hσ3]) h2σ hDreal
   g.hpowerS g.hpowerSigma g.hpowerOrder hz hthreshold hceil hT
   (by
    intro p hp hpw hpv
    have hcp := hceil p hp hpw hpv
    exact claim14_13_pointwise_carrier H (by omega) hcp.1 hcp.2 hd1
     hsrc.hDelta_pos (hT p hp hpw hpv))
 have h12qSupported :
   sigmaTwelve (suzukiSupportedBelow S z) S.nu
     (fun p => suzukiVProduct S (p : ℝ))
     (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
     (suzukiVProduct S (z : ℝ)) C K Δ M D σ 2 ≤
    q12.ρ * sigma12InheritedBudget S H M D z C K d Δ 2 +
     caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ := by
  rw [show suzukiSupportedBelow S z =
   S.prodPrimes.primeFactors.filter (fun p => p < z) from rfl]
  rw [sigmaTwelve_supportedBelow_eq_full S
   (fun p => suzukiVProduct S (p : ℝ))
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   (suzukiVProduct S (z : ℝ)) C K Δ M D z σ 2
   (by dsimp [z]; exact Nat.le_ceil _)]
  simpa [sigma12EndpointRemainder, caseI1423Sigma12Endpoint] using h12q
 have hscalarD := hscalar C1 K (D : ℝ) hscalarC1 hK
  (by exact_mod_cast hD2) hlarge
 have hend := caseI1423EndpointSourceBounds_evenEndpoint_explicit
  S H C K d Δ L R hH hCpos hsrc.hDelta_pos
   hsrc.hDelta_lt hsrc.h14_1 hL hfinite hR _hratio
   D M hD3 hscalarD hM hM2 h2σ
 have hzσ : (D : ℝ) ^ (1 / sourceSigma (D : ℝ) d) ≤ (z : ℝ) := by
  simpa [z, σ] using g.hpowerOrder.trans (Nat.le_ceil _)
 have hzeroRaw := hcaseB S C1 C K M D z hcaseBC1 hCBC hK hlocal hD2
  hlarge hM hM2 hzσ
 have hi := (h146 (D : ℝ) hD146).1
 have hEtransport : errorEnvelope H M (D : ℝ) d σ ≤
   errorEnvelope H M (D : ℝ) d 2 := by
  apply errorEnvelope_endpoint_le_of_claim14_6 hH.toSection13HatContract hDreal hi
  rw [hH.betaHat_eq]
  exact ⟨hEvenLower, by simpa [σ] using h2σ⟩
 have hzeroUnit : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) ≤
   (CB / C) * caseI1423RemainderUnit
    (sigma12InheritedBudget S H M D z C K d Δ 2) (D : ℝ) σ := by
  apply hzeroRaw.trans
  have hscale := caseI_claim145Scale_le_transported_remainderUnit S H
   (K := K) (Δ := Δ)
   hH hD3 hCpos hCB.le (by norm_num : (1 : ℝ) ≤ 2) h2σ hEtransport
  simpa only [← mul_assoc, div_mul_cancel₀ _ hCpos.ne'] using hscale
 have hAactual : 0 ≤ CB / C + 6 * L * R /
   (C * exp (sqrt K)) + 12 * R := by
  positivity
 have hAupper : CB / C + 6 * L * R /
   (C * exp (sqrt K)) + 12 * R ≤ Amax := by
  have hb := caseI_endpointCoefficient_le_commonScale
   (A := (1 : ℝ)) (C := C) (C145 := CB) (K := K) (L := L) (R := R)
   (by norm_num) hC3 (by simpa using hCBC) (by linarith [hL]) (by linarith [hR])
  norm_num at hb
  simpa [Amax] using hb
 obtain ⟨qgap, hqgap, hcoefGap⟩ := hcoef C1 K (D : ℝ)
  (CB / C + 6 * L * R / (C * exp (sqrt K)) + 12 * R)
  hcoefC1 hK (by exact_mod_cast hD2) hAactual hAupper hlarge
 have hqrho : q12.ρ = qgap.ρ := by rw [hq12, hqgap]
 have hbudget : 0 ≤ sigma12InheritedBudget S H M D z C K d Δ 2 := by
  unfold sigma12InheritedBudget
  exact mul_nonneg
   (mul_nonneg
    (mul_nonneg
     (mul_nonneg hCpos.le (Real.exp_pos _).le)
     (sieveDepthVolume_pos S (z : ℝ)).le)
    (Real.rpow_nonneg (Real.log_nonneg hDreal.le) _))
   (errorEnvelope_nonneg H M hDreal (by norm_num)
    (hH.positive _ _ (by norm_num)).le)
 have hside : suzukiSigmaZero S M D z ((D : ℝ) ^ (1 / σ)) +
    suzukiVProduct S z * (6 * K ^ 2 * finiteSourceLayer 1 2 (M - 1) 1 /
     log ((D : ℝ) ^ (1 / σ))) +
    caseI1423Sigma12Endpoint S H M D z C K d Δ 2 σ ≤
   (1 - q12.ρ) * sigma12InheritedBudget S H M D z C K d Δ 2 := by
  rw [hqrho]
  exact caseI_three_remainders_le_gap hbudget hzeroUnit hend.1 hend.2 hcoefGap
 have h2raw := lemma144_sigmaTwo_eq_zero_of_kappaOne_caseI
  (N := M) S hD4 (by norm_num : (2 : ℝ) ≤ 2) hz
 have h2 : suzukiSigmaTwo S M D z ((D : ℝ) ^ (1 / (2 : ℝ))) = 0 := by
  simpa [lemma144_realTau_eq_s_of_caseI hD4 (by norm_num : (2 : ℝ) ≤ 2)] using h2raw
 have hmiddle : suzukiSigmaOne S M D z ((D : ℝ) ^ (1 / σ))
   ((D : ℝ) ^ (1 / (2 : ℝ))) ≤
   sigmaEleven (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
     (suzukiVProduct S z) 2 M D σ 2 +
    sigmaTwelve (suzukiSupportedBelow S z) S.nu (fun p => suzukiVProduct S p)
     (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
     (suzukiVProduct S z) C K Δ M D σ 2 := by
  change sigmaOne (suzukiSupportedBelow S z) S.nu (suzukiActualT S) M D σ 2 ≤ _
  exact h10
 dsimp [CaseIEvenEndpointSigma11Edge] at h11
 rw [h149, h2]
 linarith [hmiddle, h11, h12qSupported, hside]
end
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem caseII_endpoint_source_layers_uniform
  {H : Section13HatLayers} (hH : Section13HatSourceContract H) :
  ∃ L3 L2 : ℝ, 0 ≤ L3 ∧ 0 ≤ L2 ∧
   ∀ N : ℕ, Odd N → 3 ≤ N →
    finiteSourceLayer 1 2 N 3 ≤ L3 ∧
    finiteSourceLayer 1 2 (N - 1) 2 ≤ L2 := by
 obtain ⟨C, hC, hfinite⟩ :=
  finiteSourceLayer_le_uniform_mul_hat (lemma132_finiteLayerHatUniform_slack hH)
 let L3 : ℝ := C * (3 * max (H.T .plus 3) (H.T .minus 3))
 let L2 : ℝ := C * (2 * max (H.T .plus 2) (H.T .minus 2))
 have hT3p : 0 ≤ H.T .plus 3 := (hH.positive .plus 3 (by norm_num)).le
 have hT3m : 0 ≤ H.T .minus 3 := (hH.positive .minus 3 (by norm_num)).le
 have hT2p : 0 ≤ H.T .plus 2 := (hH.positive .plus 2 (by norm_num)).le
 have hT2m : 0 ≤ H.T .minus 2 := (hH.positive .minus 2 (by norm_num)).le
 refine ⟨L3, L2, ?_, ?_, ?_⟩
 ·
  dsimp [L3]
  positivity
 ·
  dsimp [L2]
  positivity
 ·
  intro N hN hN3
  have hNmod : N % 2 = 1 := Nat.odd_iff.mp hN
  have hpredmod : (N - 1) % 2 = 0 := by omega
  have h3dom : (3 : ℝ) ∈ KappaOneModel.parityDomain 2 N := by
   rw [KappaOneModel.parityDomain, if_pos hNmod]
   norm_num
  have h2dom : (2 : ℝ) ∈ KappaOneModel.parityDomain 2 (N - 1) := by
   rw [KappaOneModel.parityDomain, if_neg (by omega : (N - 1) % 2 ≠ 1)]
   norm_num
  have h3 := hfinite N 3 (by omega) (by norm_num) h3dom
  have h2 := hfinite (N - 1) 2 (by omega) (by norm_num) h2dom
  have hsign3 :
    H.T (ErrorSign.ofDepth N) 3 ≤ max (H.T .plus 3) (H.T .minus 3) := by
   cases ErrorSign.ofDepth N with
   | plus => exact le_max_left _ _
   | minus => exact le_max_right _ _
  have hsign2 :
    H.T (ErrorSign.ofDepth (N - 1)) 2 ≤
     max (H.T .plus 2) (H.T .minus 2) := by
   cases ErrorSign.ofDepth (N - 1) with
   | plus => exact le_max_left _ _
   | minus => exact le_max_right _ _
  constructor
  ·
   calc
    finiteSourceLayer 1 2 N 3 ≤ C * (3 * H.T (ErrorSign.ofDepth N) 3) := h3
    _ ≤ L3 := by
     dsimp [L3]
     gcongr
  ·
   calc
    finiteSourceLayer 1 2 (N - 1) 2 ≤
      C * (2 * H.T (ErrorSign.ofDepth (N - 1)) 2) := h2
    _ ≤ L2 := by
     dsimp [L2]
     gcongr
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseIIAlgebraicEndpointCoeffSourceLarge
  (N : ℕ) (D σ K : ℝ) : ℝ :=
 9 * K * finiteSourceLayer 1 2 N 3 +
  18 * K ^ 2 * σ * (1 + 3 * K / log D) *
   finiteSourceLayer 1 2 (N - 1) 2
noncomputable def caseIIQDRelativeEndpointCoeffSourceLarge
  (D Δ K : ℝ) : ℝ :=
 216 * K ^ 2 * (1 + 3 * K / log D) * ((3 : ℝ) / 2) ^ Δ
noncomputable def caseIIEndpointRelativeCoeffSourceLarge
  (N : ℕ) (D Δ σ K : ℝ) : ℝ :=
 caseIIAlgebraicEndpointCoeffSourceLarge N D σ K * (log D) ^ (Δ - 1) +
  σ * caseIIQDRelativeEndpointCoeffSourceLarge D Δ K / log D +
  27 * K * (log D) ^ (Δ - 1)
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple
open SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
set_option maxHeartbeats 1200000 in
theorem caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
  (S : BoundingSieve) (H : Section13HatLayers)
  {N D z : ℕ} {yr zr d Δ σ C K B0 s : ℝ}
  (hH : Section13HatContract H 2) (hN : Odd N)
  (hD : exp 1 ≤ (D : ℝ))
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hσ : 3 ≤ σ) (hs1 : 1 < s)
  (hK : 0 ≤ K) (_hC : 0 ≤ C)
  (hsmall : (3 : ℝ) ^ d ≤ log (D : ℝ))
  (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
  (hP : 3 ≤ C * exp (sqrt K))
  (hyr : yr = (D : ℝ) ^ (1 / (3 : ℝ)))
  (_hzr : zr = (D : ℝ) ^ (1 / s))
  (hz : z = ⌈zr⌉₊) :
  caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
    suzukiVProduct S (z : ℝ) *
     (K * 3 ^ 2 / (s * log (D : ℝ))) ≤
   B0 + suzukiVProduct S (z : ℝ) *
    (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
     (C * exp (sqrt K)) * errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ) *
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by
 have hD1 : 1 < (D : ℝ) := (Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD
 have hD0 : 0 < (D : ℝ) := zero_lt_one.trans hD1
 have hlog1 : 1 ≤ log (D : ℝ) := by
  rw [← Real.log_exp 1]
  exact Real.strictMonoOn_log.monotoneOn (Real.exp_pos 1) hD0 hD
 have hlog : 0 < log (D : ℝ) := zero_lt_one.trans_le hlog1
 have hs : 0 < s := zero_lt_one.trans hs1
 have hσ0 : 0 < σ := by linarith
 have hF : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
 have hNm : (N - 1) % 2 = 0 := by
  have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
  omega
 have hFp : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
  simp [KappaOneModel.parityDomain, hNm]
 have hL : 0 ≤ (log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
 have hlogyr : log yr = (1 / 3 : ℝ) * log (D : ℝ) := by
  rw [hyr, Real.log_rpow hD0]
 have hlogw : log ((D : ℝ) ^ (1 / σ)) = (1 / σ) * log (D : ℝ) := by
  rw [Real.log_rpow hD0]
 have hratio : 1 + K / log yr = 1 + 3 * K / log (D : ℝ) := by
  rw [hlogyr]; field_simp [ne_of_gt hlog]
 have hthree : 3 / s ≤ (3 : ℝ) := by
  simpa using div_le_self (by norm_num : (0 : ℝ) ≤ 3) hs1.le
 have hSigma : caseIIEndpointSigma11 K N (D : ℝ) σ =
   6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / log (D : ℝ) := by
  unfold caseIIEndpointSigma11; rw [hlogw]; field_simp [ne_of_gt hσ0, ne_of_gt hlog]
 let P : ℝ := C * exp (sqrt K)
 let E : ℝ := errorEnvelope H N (D : ℝ) d s
 have hP0 : 0 ≤ P := by positivity
 have hE0 : 0 ≤ E := by linarith
 have hPE : 1 ≤ P * E := by
  have hP3 : 3 ≤ P := by simpa [P] using hP
  calc 1 = 3 * (1 / 3 : ℝ) := by norm_num
   _ ≤ P * E := mul_le_mul hP3 hE (by norm_num) hP0
 have hmain :
   (3 / s) * (K / log yr) * finiteSourceLayer 1 2 N 3 ≤
    P * E * (9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ)) := by
  rw [hlogyr]
  have hbase : 0 ≤ 9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ) := by positivity
  calc
   (3 / s) * (K / ((1 / 3 : ℝ) * log (D : ℝ))) * finiteSourceLayer 1 2 N 3 =
     (9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ)) / s := by ring
   _ ≤ 9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ) := div_le_self hbase hs1.le
   _ = 1 * (9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ)) := by ring
   _ ≤ P * E * (9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
 have h11 :
   (3 / s) * (1 + K / log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ ≤
    P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / log (D : ℝ)) := by
  rw [hratio, hSigma]
  let X : ℝ := 6 * K ^ 2 * finiteSourceLayer 1 2 (N - 1) 2 * σ / log (D : ℝ)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hratio_pos : 0 ≤ 1 + 3 * K / log (D : ℝ) := by positivity
  have hbase : 0 ≤ σ * (18 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / log (D : ℝ) := by positivity
  calc
   (3 / s) * (1 + 3 * K / log (D : ℝ)) * X ≤ 3 * (1 + 3 * K / log (D : ℝ)) * X := by gcongr
   _ = σ * (18 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / log (D : ℝ) := by dsimp [X]; ring
   _ = 1 * (σ * (18 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / log (D : ℝ)) := by ring
   _ ≤ P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / log (D : ℝ)) := mul_le_mul_of_nonneg_right hPE hbase
 have hq3eq : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 =
   (1 + (3 : ℝ) ^ d / log (D : ℝ)) ^ 2 * ((3 : ℝ) / 2) ^ Δ := qD_opposite_three_eq_of_odd hH hN
 have hx0 : 0 ≤ (3 : ℝ) ^ d / log (D : ℝ) := by positivity
 have hx1 : (3 : ℝ) ^ d / log (D : ℝ) ≤ 1 := (div_le_one hlog).2 hsmall
 have hq3 : qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 ≤ 4 * ((3 : ℝ) / 2) ^ Δ := by
  rw [hq3eq]
  have hp : 0 ≤ ((3 : ℝ) / 2) ^ Δ := Real.rpow_nonneg (by norm_num) _
  apply mul_le_mul_of_nonneg_right _ hp
  nlinarith [sq_nonneg ((3 : ℝ) ^ d / log (D : ℝ))]
 have hq3nonneg : 0 ≤ qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by rw [hq3eq]; positivity
 have hqend :
   (3 / s) * (1 + K / log yr) *
     (P * (log (D : ℝ)) ^ (-Δ) *
      (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
        log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) ≤
    P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ)) := by
  rw [hratio, hlogw]
  unfold caseIIQDRelativeEndpointCoeffSourceLarge
  let X : ℝ := P * (log (D : ℝ)) ^ (-Δ)
  have hX : 0 ≤ X := by dsimp [X, P]; positivity
  have htail : 0 ≤ 6 * K ^ 2 * σ / log (D : ℝ) := by positivity
  calc
   (3 / s) * (1 + 3 * K / log (D : ℝ)) *
     (X * (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
       ((1 / σ) * log (D : ℝ)) * (3 / 3))) =
     (3 / s) * (1 + 3 * K / log (D : ℝ)) * X *
      (6 * K ^ 2 * σ / log (D : ℝ)) * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 := by field_simp [ne_of_gt hσ0, ne_of_gt hlog]
   _ ≤ 3 * (1 + 3 * K / log (D : ℝ)) * X *
      (6 * K ^ 2 * σ / log (D : ℝ)) * (4 * ((3 : ℝ) / 2) ^ Δ) := by gcongr
   _ = (σ * (72 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * P * ((3 : ℝ) / 2) ^ Δ) / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ) := by dsimp [X]; ring
   _ = P * 1 * (σ * (72 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ) := by ring
   _ ≤ P * (3 * E) * (σ * (72 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ) := by
    have hbase2 : 0 ≤ P * (σ * (72 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ) := by positivity
    have h13 : (1 : ℝ) ≤ 3 * E := by
     calc (1 : ℝ) = 3 * (1 / 3 : ℝ) := by norm_num
      _ ≤ 3 * E := mul_le_mul_of_nonneg_left hE (by norm_num)
    nlinarith
   _ = P * E * ((σ * (216 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * ((3 : ℝ) / 2) ^ Δ) / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ)) := by ring
 have hlog_cancel :
   (log (D : ℝ)) ^ (Δ - 1) * (log (D : ℝ)) ^ (-Δ) =
    (log (D : ℝ))⁻¹ := by
  rw [← Real.rpow_neg_one, ← Real.rpow_add hlog]
  congr 1
  ring
 have hbracket :
   (3 / s) * (K / log yr) * finiteSourceLayer 1 2 N 3 +
     (3 / s) * (1 + K / log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
    (3 / s) * (1 + K / log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K ≤
   caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
     P * E * (log (D : ℝ)) ^ (-Δ) *
      caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
    P * E * (log (D : ℝ)) ^ (-Δ) *
     (27 * K * (log (D : ℝ)) ^ (Δ - 1)) := by
  have hqsplit :
    (3 / s) * (1 + K / log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K =
     caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
      (3 / s) * (1 + K / log yr) *
       (P * (log (D : ℝ)) ^ (-Δ) *
        (6 * K ^ 2 * qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ 3 /
          log ((D : ℝ) ^ (1 / σ)) * (3 / 3))) := by
   unfold caseIIEndpointQD caseIIPositiveDeltaIntegralPart P
   ring
  rw [hqsplit]
  have ht :
    P * E * (9 * K * finiteSourceLayer 1 2 N 3 / log (D : ℝ)) +
    P * E * (σ * (18 * K ^ 2 * (1 + 3 * K / log (D : ℝ)) * finiteSourceLayer 1 2 (N - 1) 2) / log (D : ℝ)) +
    P * E * ((σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / log (D : ℝ)) * (log (D : ℝ)) ^ (-Δ)) =
    P * E * (log (D : ℝ)) ^ (-Δ) * caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K -
    P * E * (log (D : ℝ)) ^ (-Δ) * (27 * K * (log (D : ℝ)) ^ (Δ - 1)) := by
   unfold caseIIEndpointRelativeCoeffSourceLarge caseIIAlgebraicEndpointCoeffSourceLarge
   simp only [div_eq_mul_inv]
   rw [← hlog_cancel]
   ring
  linarith only [hmain, h11, hqend, ht]
 have hsource :
   K * 3 ^ 2 / (s * log (D : ℝ)) ≤
    P * E * (log (D : ℝ)) ^ (-Δ) *
     (27 * K * (log (D : ℝ)) ^ (Δ - 1)) := by
  have hbase : 0 ≤ 9 * K / log (D : ℝ) := by positivity
  calc
   K * 3 ^ 2 / (s * log (D : ℝ)) =
     (9 * K / log (D : ℝ)) / s := by ring
   _ ≤ 9 * K / log (D : ℝ) := div_le_self hbase hs1.le
   _ ≤ P * E * (9 * K / log (D : ℝ)) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hPE hbase
   _ ≤ P * E * (27 * K / log (D : ℝ)) := by
    have hPE0 : 0 ≤ P * E := hPE.trans' zero_le_one
    apply mul_le_mul_of_nonneg_left _ hPE0
    have : 9 * K / log (D : ℝ) ≤ 27 * K / log (D : ℝ) := by
     apply (div_le_div_iff_of_pos_right hlog).2
     nlinarith
    exact this
   _ = P * E * (log (D : ℝ)) ^ (-Δ) *
     (27 * K * (log (D : ℝ)) ^ (Δ - 1)) := by
    calc
     P * E * (27 * K / log (D : ℝ)) =
       P * E * (27 * K) * (log (D : ℝ))⁻¹ := by
        simp only [div_eq_mul_inv]
        ring
     _ = P * E * (27 * K) *
       ((log (D : ℝ)) ^ (Δ - 1) *
        (log (D : ℝ)) ^ (-Δ)) := by rw [hlog_cancel]
     _ = P * E * (log (D : ℝ)) ^ (-Δ) *
       (27 * K * (log (D : ℝ)) ^ (Δ - 1)) := by ring
 have hbracket_source :
   (3 / s) * (K / log yr) * finiteSourceLayer 1 2 N 3 +
     (3 / s) * (1 + K / log yr) * caseIIEndpointSigma11 K N (D : ℝ) σ +
    (3 / s) * (1 + K / log yr) * caseIIEndpointQD H N (D : ℝ) d Δ σ C K +
    K * 3 ^ 2 / (s * log (D : ℝ)) ≤
   caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
    P * E * (log (D : ℝ)) ^ (-Δ) *
     caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K := by
  linarith
 have hVz : suzukiVProduct S (z : ℝ) = suzukiVProduct S zr :=
  suzukiVProduct_natCeil_real_eq S hz
 unfold caseIIRoundedTransportErr
 rw [hVz]
 dsimp [P, E] at hbracket_source ⊢
 simpa only [mul_add, add_assoc, add_left_comm, add_comm] using add_le_add_left
  (mul_le_mul_of_nonneg_left hbracket_source (sieveDepthVolume_pos S zr).le) B0
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology Asymptotics
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def caseIIConcreteRoundedRelativeBracketSourceLarge
  (N : ℕ) (D d Δ σ K : ℝ) : ℝ :=
 (1 + 3 * K / log D) *
   (1 - 1 / σ) ^ (1 - Δ) * perturbation D d 0 3 +
  caseIIEndpointRelativeCoeffSourceLarge N D Δ σ K
private theorem sourceLargeLog_core_decay
  {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
  (M : ℝ) (hM : 0 ≤ M) :
  ∃ C1min : ℝ, 1 ≤ C1min ∧ ∀ (C1 K D : ℝ),
   C1min ≤ C1 → 2 ≤ K → 2 ≤ D → C1 * K ^ Θ < log D →
   M * K ^ 2 * sourceSigma D d ^ 2 * (log D) ^ (Δ - 1) ≤
    5 * (1 - Δ) / 32 := by
 let β : ℝ := 1 - Δ
 have hβ : 0 < β := sub_pos.mpr hsrc.hDelta_lt
 have hd : 0 < d := hsrc.d_pos
 have hΘ : 0 < Θ := hsrc.hTheta_pos
 let η : ℝ := β - (2 / Θ + 3 / d)
 have hη : 0 < η := by
  dsimp [η, β]
  linarith [hsrc.h14_4]
 let B : ℝ := max 1 (128 * M / (5 * β))
 have hB1 : 1 ≤ B := le_max_left _ _
 have hB0 : 0 < B := zero_lt_one.trans_le hB1
 let Xpow : ℝ := B ^ (1 / η)
 have hXpow0 : 0 ≤ Xpow := Real.rpow_nonneg hB0.le _
 have hdom0 :=
  (isLittleO_log_rpow_rpow_atTop 2 (show 0 < 1 / d by positivity)).bound
   (show (0 : ℝ) < 1 by norm_num)
 obtain ⟨Xlog, hXlog⟩ := eventually_atTop.1 hdom0
 let C1min : ℝ := max (max 2 (log 27)) (max Xlog Xpow)
 have hC1 : 1 ≤ C1min := by
  exact (show (1 : ℝ) ≤ 2 by norm_num).trans
   ((le_max_left 2 (log 27)).trans (le_max_left _ _))
 refine ⟨C1min, hC1, ?_⟩
 intro C1 K D hC1C hK hD2 hlarge
 let x : ℝ := log D
 have hK0 : 0 < K := by linarith
 have hK1 : 1 ≤ K := by linarith
 have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hΘ.le
 have hxC1 : C1 < x := by
  calc
   C1 ≤ C1 * K ^ Θ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
     (zero_le_one.trans (hC1.trans hC1C))
   _ < x := by simpa [x] using hlarge
 have hxMin : C1min < x := hC1C.trans_lt hxC1
 have hx2 : 2 < x :=
  (le_max_left 2 (log 27)).trans_lt
   ((le_max_left (max 2 (log 27)) _).trans_lt hxMin)
 have hx1 : 1 ≤ x := by linarith
 have hx0 : 0 < x := by linarith
 have hlog27x : log 27 ≤ x :=
  (le_max_right 2 (log 27)).trans
   ((le_max_left (max 2 (log 27)) _).trans hxMin.le)
 have hD1 : 1 < D := by linarith
 have hD0 : 0 < D := zero_lt_one.trans hD1
 have hlog27D : log (27 * D) = log 27 + x := by
  rw [Real.log_mul (by norm_num : (27 : ℝ) ≠ 0) (ne_of_gt hD0)]
 have hinner_le : log (27 * D) ≤ 2 * x := by
  rw [hlog27D]
  linarith
 have hinner_pos : 0 < log (27 * D) := by
  rw [hlog27D]
  have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
  positivity
 have hll_le : log (log (27 * D)) ≤ 2 * log x := by
  have h := Real.strictMonoOn_log.monotoneOn hinner_pos
   (show 0 < 2 * x by positivity) hinner_le
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hx0)] at h
  have hlog2 : log 2 ≤ log x :=
   Real.strictMonoOn_log.monotoneOn (by norm_num) hx0 hx2.le
  linarith
 have hlogdom : (log x) ^ 2 ≤ x ^ (1 / d) := by
  have hXlogMin : Xlog ≤ C1min :=
   (le_max_left Xlog Xpow).trans (le_max_right _ _)
  have h := hXlog x (hXlogMin.trans hxMin.le)
  change |log x ^ (2 : ℝ)| ≤ 1 * |x ^ (1 / d)| at h
  rw [Real.rpow_two, abs_of_nonneg (sq_nonneg _),
   abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at h
  exact h
 have hll0 : 0 ≤ log (log (27 * D)) := by
  have hinner1 : 1 ≤ log (27 * D) := by
   rw [hlog27D]
   have : 0 < log (27 : ℝ) := Real.log_pos (by norm_num)
   linarith
  exact Real.log_nonneg hinner1
 have hlogx0 : 0 ≤ log x := Real.log_nonneg hx1
 have hllsq : log (log (27 * D)) ^ 2 ≤
   4 * (log x) ^ 2 := by
  nlinarith [sq_nonneg (log (log (27 * D)) - 2 * log x)]
 have hsigSq : sourceSigma D d ^ 2 ≤ 4 * x ^ (3 / d) := by
  calc
   sourceSigma D d ^ 2 =
     (x ^ (1 / d)) ^ 2 * log (log (27 * D)) ^ 2 := by
    simp only [sourceSigma, x]
    ring
   _ ≤ (x ^ (1 / d)) ^ 2 * (4 * (log x) ^ 2) := by
    gcongr
   _ ≤ (x ^ (1 / d)) ^ 2 * (4 * x ^ (1 / d)) := by
    gcongr
   _ = 4 * x ^ (3 / d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    calc
     x ^ (1 / d * (2 : ℝ)) * (4 * x ^ (1 / d)) =
       4 * (x ^ (1 / d * 2) * x ^ (1 / d)) := by ring
     _ = 4 * x ^ (1 / d * 2 + 1 / d) := by rw [Real.rpow_add hx0]
     _ = 4 * x ^ (3 / d) := by congr 2; ring
 have hKTheta : K ^ Θ < x := by
  calc
   K ^ Θ ≤ C1 * K ^ Θ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
     (hC1.trans hC1C) (Real.rpow_nonneg hK0.le _)
   _ < x := by simpa [x] using hlarge
 have hKsq : K ^ 2 ≤ x ^ (2 / Θ) := by
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hK0.le Θ) hKTheta.le
   (show 0 ≤ 2 / Θ by positivity)
  calc
   K ^ 2 = (K ^ Θ) ^ (2 / Θ) := by
    rw [← Real.rpow_mul hK0.le]
    have : Θ * (2 / Θ) = 2 := by field_simp
    rw [this, Real.rpow_two]
   _ ≤ x ^ (2 / Θ) := hpow
 have hprod : K ^ 2 * sourceSigma D d ^ 2 ≤
   4 * x ^ (2 / Θ + 3 / d) := by
  calc
   K ^ 2 * sourceSigma D d ^ 2 ≤
     x ^ (2 / Θ) * (4 * x ^ (3 / d)) :=
    mul_le_mul hKsq hsigSq (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
   _ = 4 * x ^ (2 / Θ + 3 / d) := by
    calc
     x ^ (2 / Θ) * (4 * x ^ (3 / d)) =
       4 * (x ^ (2 / Θ) * x ^ (3 / d)) := by ring
     _ = 4 * x ^ (2 / Θ + 3 / d) := by rw [Real.rpow_add hx0]
 have hdecay : x ^ (-η) ≤ 1 / B := by
  have hXpowMin : Xpow ≤ C1min :=
   (le_max_right Xlog Xpow).trans (le_max_right _ _)
  have hXpowx : Xpow ≤ x := hXpowMin.trans hxMin.le
  have hp := Real.rpow_le_rpow hXpow0 hXpowx hη.le
  have hpId : Xpow ^ η = B := by
   dsimp [Xpow]
   rw [← Real.rpow_mul hB0.le]
   have : (1 / η) * η = 1 := by field_simp
   rw [this, Real.rpow_one]
  rw [hpId] at hp
  have hxη : 0 < x ^ η := Real.rpow_pos_of_pos hx0 _
  rw [Real.rpow_neg hx0.le]
  simpa only [one_div] using one_div_le_one_div_of_le hB0 hp
 have hpowid :
   x ^ (2 / Θ + 3 / d) * x ^ (Δ - 1) = x ^ (-η) := by
  rw [← Real.rpow_add hx0]
  congr 1
  dsimp [η, β]
  ring
 have hMB : 4 * M / B ≤ 5 * β / 32 := by
  have hcoef : 128 * M / (5 * β) ≤ B := le_max_right _ _
  have hscaled := mul_le_mul_of_nonneg_right hcoef
   (show 0 ≤ 5 * β / 32 by positivity)
  have hBpos : 0 < B := hB0
  apply (div_le_iff₀ hBpos).2
  calc
   4 * M = (128 * M / (5 * β)) * (5 * β / 32) := by
    field_simp
    ring
   _ ≤ B * (5 * β / 32) := hscaled
  nlinarith
 change M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) ≤ _
 calc
  M * K ^ 2 * sourceSigma D d ^ 2 * x ^ (Δ - 1) =
    M * (K ^ 2 * sourceSigma D d ^ 2) * x ^ (Δ - 1) := by ring
  _ ≤ M * (4 * x ^ (2 / Θ + 3 / d)) * x ^ (Δ - 1) := by
   gcongr
  _ = 4 * M * x ^ (-η) := by rw [← hpowid]; ring
  _ ≤ 4 * M * (1 / B) := by gcongr
  _ = 4 * M / B := by ring
  _ ≤ 5 * (1 - Δ) / 32 := by simpa [β] using hMB
private theorem perturbation_three_le_one_add_seven_ratio_sourceLarge
  {D d : ℝ} (hlog : 0 < log D) (hd : 0 ≤ d)
  (hsmall : 3 ^ d ≤ log D) :
  perturbation D d 0 3 ≤ 1 + 7 * (3 ^ d / log D) := by
 exact perturbation_three_le_one_add_seven_ratio hlog hd hsmall
set_option maxHeartbeats 1200000 in
theorem exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform
  {H : Section13HatLayers} (hH : Section13HatSourceContract H)
  {d Δ Θ : ℝ} (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
  ∃ C1min : ℝ, 1 ≤ C1min ∧
   ∀ (C1 K : ℝ) (N D : ℕ),
    C1min ≤ C1 → 2 ≤ K → 2 ≤ D →
    C1 * K ^ Θ < log (D : ℝ) → Odd N → 3 ≤ N →
    27 * (1 - Δ) / (32 * sourceSigma (D : ℝ) d) ≤
     1 - caseIIConcreteRoundedRelativeBracketSourceLarge
      N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K := by
 obtain ⟨L3, L2, hL3, hL2, hLayers⟩ := caseII_endpoint_source_layers_uniform hH
 let rΔ : ℝ := ((3 : ℝ) / 2) ^ Δ
 let p : ℝ := 3 ^ d
 let J : ℝ := 3 + 28 * p
 let M : ℝ := 9 * L3 + 72 * L2 + 864 * rΔ + 27 + J
 have hr0 : 0 ≤ rΔ := by dsimp [rΔ]; positivity
 have hp0 : 0 < p := by dsimp [p]; positivity
 have hJ0 : 0 ≤ J := by dsimp [J]; positivity
 have hM0 : 0 ≤ M := by dsimp [M]; positivity
 obtain ⟨Cdec, hCdec, hdec⟩ := sourceLargeLog_core_decay hsrc M hM0
 let C1min : ℝ := max Cdec (max (exp 1) p)
 have hCmin : 1 ≤ C1min := hCdec.trans (le_max_left _ _)
 refine ⟨C1min, hCmin, ?_⟩
 intro C1 K N D hC1 hK hD hlarge hN hN3
 let x : ℝ := log (D : ℝ)
 let σ : ℝ := sourceSigma (D : ℝ) d
 let c : ℝ := (1 - 1 / σ) ^ (1 - Δ)
 have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
 have hD1 : (1 : ℝ) < D := by exact_mod_cast (show 1 < D by omega)
 have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
 have hx0 : 0 < x := by simpa [x] using Real.log_pos hDreal1
 have hCdecC : Cdec ≤ C1 := (le_max_left _ _).trans hC1
 have hxC : C1 < x := by
  have hK0 : 0 < K := by linarith
  have hKΘ1 : 1 ≤ K ^ Θ := Real.one_le_rpow (by linarith) hsrc.hTheta_pos.le
  calc
   C1 ≤ C1 * K ^ Θ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hKΘ1
     (zero_le_one.trans (hCmin.trans hC1))
   _ < x := by simpa [x] using hlarge
 have hxExp : exp 1 < x :=
  ((le_max_left (exp 1) p).trans (le_max_right Cdec _)).trans_lt
   (hC1.trans_lt hxC)
 have hxp : p < x :=
  ((le_max_right (exp 1) p).trans (le_max_right Cdec _)).trans_lt
   (hC1.trans_lt hxC)
 have hx1 : 1 ≤ x := (Real.one_lt_exp_iff.mpr zero_lt_one).le.trans hxExp.le
 have hK0 : 0 < K := by linarith
 have hK1 : 1 ≤ K := by linarith
 have hKΘ : K ^ Θ < x := by
  calc
   K ^ Θ ≤ C1 * K ^ Θ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
     (hCmin.trans hC1) (Real.rpow_nonneg hK0.le _)
   _ < x := by simpa [x] using hlarge
 have hTheta1 : 1 ≤ Θ := hsrc.one_le_theta
 have hKlePow : K ≤ K ^ Θ := by
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK1 hTheta1
 have hKx : K ≤ x := hKlePow.trans hKΘ.le
 have hfac : 1 + 3 * K / x ≤ 4 := by
  have hratio : K / x ≤ 1 := (div_le_one hx0).2 hKx
  calc
   1 + 3 * K / x = 1 + 3 * (K / x) := by ring
   _ ≤ 1 + 3 * 1 := by gcongr
   _ = 4 := by norm_num
 have hfac0 : 0 ≤ 1 + 3 * K / x := by positivity
 have hDexp : exp (exp 1) ≤ (D : ℝ) := by
  apply (Real.le_log_iff_exp_le (by positivity : (0 : ℝ) < (D : ℝ))).mp
  simpa [x] using hxExp.le
 have hσ1 : 1 < σ := by
  simpa [σ, sourceSigma, SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma] using
   SwitchingPrinciple.SuzukiLemma144KappaOne.sourceSigma_gt_one_of_large hsrc.d_pos hDexp
 have hσ0 : 0 < σ := zero_lt_one.trans hσ1
 have hc0 : 0 ≤ c := by
  dsimp [c]
  apply Real.rpow_nonneg
  rw [sub_nonneg, div_le_one hσ0]
  exact hσ1.le
 have hc1 : c ≤ 1 := by
  dsimp [c]
  apply Real.rpow_le_one
  ·
   rw [sub_nonneg, div_le_one hσ0]
   exact hσ1.le
  ·
   linarith [one_div_pos.mpr hσ0]
  ·
   linarith [hsrc.hDelta_lt]
 have hpow0 : 0 ≤ x ^ (Δ - 1) := Real.rpow_nonneg hx0.le _
 have hinvpow : x⁻¹ ≤ x ^ (Δ - 1) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hsrc.hDelta_pos])
 obtain ⟨hLayer3, hLayer2⟩ := hLayers N hN hN3
 have hNm : (N - 1) % 2 = 0 := by
  have := Nat.odd_iff.mp hN
  omega
 have hLayer2nonneg : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
  simp [KappaOneModel.parityDomain, hNm]
 have hA0 :
   caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K ≤
    9 * K * L3 + 72 * K ^ 2 * σ * L2 := by
  unfold caseIIAlgebraicEndpointCoeffSourceLarge
  change 9 * K * finiteSourceLayer 1 2 N 3 +
   18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ _
  have hfirst : 9 * K * finiteSourceLayer 1 2 N 3 ≤ 9 * K * L3 := by
   exact mul_le_mul_of_nonneg_left hLayer3 (by positivity)
  have hsecond :
    18 * K ^ 2 * σ * (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤
     72 * K ^ 2 * σ * L2 := by
   calc
    _ ≤ 18 * K ^ 2 * σ * 4 * L2 := by
     have hpos : 0 ≤ 18 * K ^ 2 * σ := by positivity
     have hterm2 : (1 + 3 * K / x) * finiteSourceLayer 1 2 (N - 1) 2 ≤ 4 * L2 :=
      mul_le_mul hfac hLayer2 hLayer2nonneg (by norm_num : (0 : ℝ) ≤ 4)
     simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hterm2 hpos
    _ = 72 * K ^ 2 * σ * L2 := by ring
  exact add_le_add hfirst hsecond
 have hQ :
   caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K ≤
    864 * K ^ 2 * rΔ := by
  unfold caseIIQDRelativeEndpointCoeffSourceLarge
  change 216 * K ^ 2 * (1 + 3 * K / x) * ((3 : ℝ) / 2) ^ Δ ≤ _
  calc
   _ ≤ 216 * K ^ 2 * 4 * rΔ := by gcongr
   _ = 864 * K ^ 2 * rΔ := by ring
 have hbaseUnit : 1 ≤ K * σ := by
  calc
   1 ≤ σ := hσ1.le
   _ ≤ K * σ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 hσ0.le
 have hKsigma : K * σ ≤ K ^ 2 * σ ^ 2 := by
  calc
   K * σ = (K * σ) * 1 := by ring
   _ ≤ (K * σ) * (K * σ) :=
    mul_le_mul_of_nonneg_left hbaseUnit (mul_nonneg hK0.le hσ0.le)
   _ = K ^ 2 * σ ^ 2 := by ring
 let T : ℝ := K ^ 2 * σ ^ 2 * x ^ (Δ - 1)
 have hT0 : 0 ≤ T := by dsimp [T]; positivity
 have hEndScaled :
   caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
    (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by
  unfold caseIIEndpointRelativeCoeffSourceLarge
  change (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
   σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
   27 * K * x ^ (Δ - 1)) * σ ≤ _
  have h0 : 9 * K * L3 * x ^ (Δ - 1) * σ ≤ 9 * L3 * T := by
   dsimp [T]
   have hL3pos : 0 ≤ 9 * L3 * x ^ (Δ - 1) := by positivity
   calc
    9 * K * L3 * x ^ (Δ - 1) * σ = (9 * L3 * x ^ (Δ - 1)) * (K * σ) := by ring
    _ ≤ (9 * L3 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma hL3pos
    _ = 9 * L3 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
  have h1 : 72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ = 72 * L2 * T := by
   dsimp [T]
   ring
  have hqinv :
    σ * (864 * K ^ 2 * rΔ) / x * σ ≤ 864 * rΔ * T := by
   rw [div_eq_mul_inv]
   dsimp [T]
   have h864pos : 0 ≤ 864 * rΔ * K ^ 2 * σ ^ 2 := by positivity
   calc
    σ * (864 * K ^ 2 * rΔ) * x⁻¹ * σ =
      864 * rΔ * K ^ 2 * σ ^ 2 * x⁻¹ := by ring
    _ ≤ 864 * rΔ * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow h864pos
    _ = 864 * rΔ * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
  have h2 : 27 * K * x ^ (Δ - 1) * σ ≤ 27 * T := by
   dsimp [T]
   have h27pos : 0 ≤ 27 * x ^ (Δ - 1) := by positivity
   calc
    27 * K * x ^ (Δ - 1) * σ = (27 * x ^ (Δ - 1)) * (K * σ) := by ring
    _ ≤ (27 * x ^ (Δ - 1)) * (K ^ 2 * σ ^ 2) := mul_le_mul_of_nonneg_left hKsigma h27pos
    _ = 27 * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
  calc
   (caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) +
     σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x +
     27 * K * x ^ (Δ - 1)) * σ =
    caseIIAlgebraicEndpointCoeffSourceLarge N (D : ℝ) σ K * x ^ (Δ - 1) * σ +
     σ * caseIIQDRelativeEndpointCoeffSourceLarge (D : ℝ) Δ K / x * σ +
     27 * K * x ^ (Δ - 1) * σ := by ring
   _ ≤ (9 * K * L3 + 72 * K ^ 2 * σ * L2) * x ^ (Δ - 1) * σ +
     σ * (864 * K ^ 2 * rΔ) / x * σ +
     27 * K * x ^ (Δ - 1) * σ := by
    gcongr
   _ = 9 * K * L3 * x ^ (Δ - 1) * σ +
     72 * K ^ 2 * σ * L2 * x ^ (Δ - 1) * σ +
     σ * (864 * K ^ 2 * rΔ) / x * σ +
     27 * K * x ^ (Δ - 1) * σ := by ring
   _ ≤ 9 * L3 * T + 72 * L2 * T + 864 * rΔ * T + 27 * T := by
    exact add_le_add (add_le_add (add_le_add h0 h1.le) hqinv) h2
   _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := by ring
 have hpLog : 3 ^ d ≤ log (D : ℝ) := by simpa [p, x] using hxp.le
 have hpert := perturbation_three_le_one_add_seven_ratio_sourceLarge
  (D := (D : ℝ)) (d := d) (by simpa [x] using hx0) hsrc.d_pos.le hpLog
 let fac : ℝ := 1 + 3 * K / x
 have hmainPert : fac * c * perturbation (D : ℝ) d 0 3 ≤
   fac * c * (1 + 7 * (p / x)) := by
  exact mul_le_mul_of_nonneg_left hpert (mul_nonneg hfac0 hc0)
 have hexcess : fac * (1 + 7 * (p / x)) - 1 ≤ J * K / x := by
  have hxinv0 : 0 ≤ x⁻¹ := inv_nonneg.mpr hx0.le
  have hxinv1 : x⁻¹ ≤ 1 := (inv_le_one₀ hx0).2 hx1
  have hcross : x⁻¹ * x⁻¹ ≤ x⁻¹ := mul_le_of_le_one_left hxinv0 hxinv1
  dsimp [fac, J]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hcros := mul_le_mul_of_nonneg_left hcross
   (show 0 ≤ 21 * K * p by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hK1 (show 0 ≤ 7 * p by positivity)]
 have hIntegral :
   ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
    J * T := by
  have hraw :
    (1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c ≤ J * K / x := by
   calc
    _ ≤ fac * c * (1 + 7 * (p / x)) - c := by
     simpa [fac] using sub_le_sub_right hmainPert c
    _ = c * (fac * (1 + 7 * (p / x)) - 1) := by ring
    _ ≤ fac * (1 + 7 * (p / x)) - 1 := by
     apply mul_le_of_le_one_left _ hc1
     have hfac1 : 1 ≤ fac := by
      have : 0 ≤ 3 * K / x := by positivity
      dsimp [fac]; linarith
     have hsecond1 : 1 ≤ 1 + 7 * (p / x) := by
      have : 0 ≤ 7 * (p / x) := by positivity
      linarith
     have := mul_le_mul hfac1 hsecond1 (by norm_num : (0 : ℝ) ≤ 1) (by linarith)
     nlinarith
    _ ≤ J * K / x := hexcess
  have hs := mul_le_mul_of_nonneg_right hraw hσ0.le
  dsimp [T]
  calc
   ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤
     (J * K / x) * σ := hs
   _ = J * (K * σ) * x⁻¹ := by rw [div_eq_mul_inv]; ring
   _ ≤ J * (K ^ 2 * σ ^ 2) * x⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKsigma (by positivity)) (by positivity)
   _ ≤ J * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := mul_le_mul_of_nonneg_left hinvpow (by positivity)
   _ = J * (K ^ 2 * σ ^ 2 * x ^ (Δ - 1)) := by ring
 have hTotalScaled :
   (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
    ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ ≤
     M * T := by
  have hEnd2 : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ ≤
    (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T := hEndScaled
  have hInt2 : ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ ≤ J * T := hIntegral
  calc
   (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
    ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) * σ =
    caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K * σ +
     ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) * σ := by ring
   _ ≤ (9 * L3 + 72 * L2 + 864 * rΔ + 27) * T + J * T := add_le_add hEnd2 hInt2
   _ = (9 * L3 + 72 * L2 + 864 * rΔ + 27 + J) * T := by ring
   _ = M * T := by rfl
 have hCore := hdec C1 K (D : ℝ) hCdecC hK hDreal hlarge
 have hCore' : M * T ≤ 5 * (1 - Δ) / 32 := by
  have hTotal : M * T = M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) := by
   dsimp [T]
   ring
  have hCoreRe : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) ≤ 5 * (1 - Δ) / 32 := by
   have hd1 : M * (K ^ 2 * σ ^ 2) * x ^ (Δ - 1) = M * K ^ 2 * σ ^ 2 * x ^ (Δ - 1) := by ring
   rw [hd1]
   exact hCore
  rw [hTotal]
  exact hCoreRe
 have hExcess :
   caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
     ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
    5 * (1 - Δ) / (32 * σ) := by
  apply (le_div_iff₀ (show 0 < 32 * σ by positivity)).2
  nlinarith [hTotalScaled.trans hCore']
 have hGap : (1 - Δ) / σ ≤ 1 - c := by
  simpa [c] using rpow_contraction_gap
   hsrc.hDelta_pos hsrc.hDelta_lt hσ1
 change 27 * (1 - Δ) / (32 * σ) ≤
  1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 +
   caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K)
 have ht : caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K +
     ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c) ≤
    5 * (1 - Δ) / (32 * σ) := hExcess
 calc
  27 * (1 - Δ) / (32 * σ) = (1 - Δ) / σ - 5 * (1 - Δ) / (32 * σ) := by ring
  _ ≤ 1 - c - 5 * (1 - Δ) / (32 * σ) := by linarith [hGap]
  _ ≤ 1 - c - (caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K + ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 - c)) := by linarith [ht]
  _ = 1 - ((1 + 3 * K / x) * c * perturbation (D : ℝ) d 0 3 + caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K) := by ring
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
section
variable [hPrimeSum : H2SievePrimeSumBound]
include hPrimeSum
theorem caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
  (S : BoundingSieve) (H : Section13HatLayers)
  {N D y z : ℕ} {σ C C1 K ΘK Δ d B0 s : ℝ}
  (hH : Section13HatContract H 2)
  (hN : Odd N) (hN2 : 2 ≤ N)
  (hycube : ∀ p ∈ suzukiSupportedBelow S y, p ^ 3 < D)
  (hyceil : y = ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
  (hyDhalf : (y : ℝ) ≤ (D : ℝ) / 2)
  (h3σ : 3 ≤ σ)
  (hD : exp 1 ≤ (D : ℝ))
  (hDlarge : 2 * log 2 ≤ log (D : ℝ))
  (hwy : (D : ℝ) ^ (1 / σ) ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
  (hy2 : 2 ≤ (y : ℝ))
  (hyr2 : 2 ≤ (D : ℝ) ^ (1 / (3 : ℝ)))
  (hw2 : 2 ≤ (D : ℝ) ^ (1 / σ))
  (hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C1 K ΘK σ →
   (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
    S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
     suzukiSourceV S m (D ⌈/⌉ p) p)) ≤ B0)
  (hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   0 ≤ S.nu p)
  (hC : 0 ≤ C)
  (hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   0 ≤ log ((D ⌈/⌉ p : ℕ) : ℝ))
  (hSourceDomain : ∀ p ∈ sigmaOneCarrier
    (suzukiSupportedBelow S y) D σ 3,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
   recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1))
  (hErrorTransport : ∀ p ∈ sigmaOneCarrier
    (suzukiSupportedBelow S y) D σ 3,
   errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (recursiveCoordinate D p) ≤
    errorEnvelope H (N - 1) ((D ⌈/⌉ p : ℕ) : ℝ) d
     (inheritedCoordinate D p))
  (hIH : NaturalCeilPointwiseInductionContract
   (suzukiSupportedBelow S y)
   (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ N D σ 3)
  (hErrorThreshold : H.betaHat + (ErrorSign.ofDepth N).epsilon ≤ 3)
  (hK : 2 ≤ K)
  (hlocal : HasDimensionOneLocalProductBound S K)
  (hClaim14_6_ii : Claim14_6_MonotoneQPremise H (D : ℝ) d Δ σ)
  (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hCeilFull : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D)
  (hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p))
  (hClaim14_13 : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ)))
  (hs1 : 1 < s) (hs3 : s ≤ 3)
  (hyrzr : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (D : ℝ) ^ (1 / s))
  (hyz : y ≤ z) (hyLower : (y - 1) ^ 3 < D) (hyUpper : D ≤ y ^ 3)
  (hzceil : z = ⌈(D : ℝ) ^ (1 / s)⌉₊)
  (hzr2 : 2 ≤ (D : ℝ) ^ (1 / s))
  (hsmall : (3 : ℝ) ^ d ≤ log (D : ℝ))
  (hE : (1 / 3 : ℝ) ≤ errorEnvelope H N (D : ℝ) d s)
  (hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ))
  (hClaim14_6_iii : (∫ t in (3 : ℝ)..σ,
    qD H (ErrorSign.ofDepth N).opposite (D : ℝ) d Δ t) ≤
   (1 - 1 / σ) ^ (1 - Δ) *
    lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3)
  (hLambdaCubic : lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 3 ≤
   perturbation (D : ℝ) d 0 3 *
    lambda H (ErrorSign.ofDepth N) (D : ℝ) d 0 s)
  (hP : 3 ≤ C * exp (sqrt K))
  (_hPE : 1 ≤ (C * exp (sqrt K)) *
   errorEnvelope H N (D : ℝ) d s) :
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
   B0 + suzukiVProduct S (z : ℝ) *
    (finiteSourceLayer 1 2 N s +
     (C * exp (sqrt K)) *
      errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ) *
      caseIIConcreteRoundedRelativeBracketSourceLarge
       N (D : ℝ) d Δ σ K) := by
 let yr : ℝ := (D : ℝ) ^ (1 / (3 : ℝ))
 let zr : ℝ := (D : ℝ) ^ (1 / s)
 have hs : 0 < s := zero_lt_one.trans hs1
 have hK0 : 0 ≤ K := by linarith
 have hσ0 : 0 ≤ σ := by linarith
 have hF0 : 0 ≤ finiteSourceLayer 1 2 N 3 := caseII_finiteSourceLayer_three_nonneg hN
 have hNm : (N - 1) % 2 = 0 := by
  have hnmod : N % 2 = 1 := Nat.odd_iff.mp hN
  omega
 have hF1 : 0 ≤ finiteSourceLayer 1 2 (N - 1) 2 := by
  apply finiteSourceLayer_nonneg_on_parityDomain (by norm_num) (N - 1)
  simp [KappaOneModel.parityDomain, hNm]
 have hSharp :=
  caseII_total_le_from_caseI_endpoint_explicit_rawBase_natCeil_of_errorTransport
   (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
   (σ := σ) (C := C) (C1 := C1) (K := K) (ΘK := ΘK)
   (Δ := Δ) (d := d) (B0 := B0) (s := s)
   hH hN hN2 hycube hyceil hyDhalf h3σ hD hDlarge hwy hy2 hyr2 hw2
   hEndpoint hnu hC hlog hSourceDomain hErrorTransport hIH
   hErrorThreshold hK hlocal hClaim14_6_ii hΔ0.le hCeilFull hT
   hClaim14_13 hs hs3 hyrzr hyz hyLower hyUpper hzceil hzr2
 have hPacket :=
  caseII_rounded_transportErr_le_positiveDelta_relative_packet_sourceLarge_coefficients
   (S := S) (H := H) (N := N) (D := D) (z := z)
   (yr := yr) (zr := zr) (d := d) (Δ := Δ) (σ := σ)
   (C := C) (K := K) (B0 := B0) (s := s)
   hH hN hD hΔ0 hΔ1 h3σ hs1 hK0 hC hsmall hE hP rfl rfl
   (by simpa [zr] using hzceil)
 have hIntegral := caseIIRoundedIntegralPart_source_relative
  (H := H) (N := N) (D := (D : ℝ)) (yr := yr)
  (d := d) (Δ := Δ) (σ := σ) (C := C) (K := K) (s := s)
  rfl ((Real.one_lt_exp_iff.mpr (by norm_num)).trans_le hD) hs hC hK0
  hcut hClaim14_6_iii hLambdaCubic
 let P : ℝ := C * exp (sqrt K)
 let E : ℝ := errorEnvelope H N (D : ℝ) d s
 let L : ℝ := (log (D : ℝ)) ^ (-Δ)
 let R : ℝ := (1 + 3 * K / log (D : ℝ)) *
  (1 - 1 / σ) ^ (1 - Δ) * perturbation (D : ℝ) d 0 3
 let C_end := caseIIEndpointRelativeCoeffSourceLarge N (D : ℝ) Δ σ K
 have hEndpointScaled :
   caseIIRoundedTransportErr S H N (D : ℝ) yr zr d Δ σ C K B0 s +
     suzukiVProduct S (z : ℝ) *
      (K * 3 ^ 2 / (s * log (D : ℝ))) ≤
    B0 + suzukiVProduct S (z : ℝ) *
     (P * E * L * R + P * E * L * C_end) := by
  calc
   _ ≤ B0 + suzukiVProduct S (z : ℝ) *
     (caseIIPositiveDeltaIntegralPart H N (D : ℝ) yr d Δ σ C K s +
      P * E * L * C_end) := by
       simpa [P, E, L, C_end, yr, zr] using hPacket
   _ ≤ B0 + suzukiVProduct S (z : ℝ) *
     (P * E * L * R + P * E * L * C_end) := by
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (sieveDepthVolume_pos S (z : ℝ)).le
    exact add_le_add (by simpa [P, E, L, R] using hIntegral) le_rfl
 calc
  (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
    suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
     (caseIIRoundedTransportErr S H N (D : ℝ) yr zr
      d Δ σ C K B0 s + suzukiVProduct S (z : ℝ) *
       (K * 3 ^ 2 / (s * log (D : ℝ)))) := by
    convert hSharp using 1; ring
  _ ≤ suzukiVProduct S (z : ℝ) * finiteSourceLayer 1 2 N s +
     (B0 + suzukiVProduct S (z : ℝ) *
      (P * E * L * R + P * E * L * C_end)) := by
    linarith [hEndpointScaled]
  _ = B0 + suzukiVProduct S (z : ℝ) *
    (finiteSourceLayer 1 2 N s +
     (C * exp (sqrt K)) *
      errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ) *
      caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ σ K) := by
   dsimp [P, E, L, R, C_end, caseIIConcreteRoundedRelativeBracketSourceLarge]
   ring
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
private theorem caseII_raw_cubic_scale
  (S : BoundingSieve) {D Dmin : ℕ} {d : ℝ}
  (hDmin : 2 ≤ Dmin) (hD : Dmin ^ 2 ≤ D) :
  CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊)
   D Dmin (sourceSigma (D : ℝ) d) 3 := by
 exact MathlibNt.SieveTheory.caseII_cubic_carrier_quotient_scale
  (D := D) (Dmin := Dmin) (d := d) S hDmin hD
theorem caseII_sameCAt_to_literal_moving
  (S : BoundingSieve) (H : Section13HatLayers)
  {M D : ℕ} {d Δ C K s : ℝ}
  (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
  suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
    (finiteSourceLayer 1 2 M s +
     C * exp (sqrt K) * errorEnvelope H M (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
 dsimp [Lemma144CaseIISameCAt] at h
 rw [suzukiActualT_eq_parity_sum, ← sourceParityIndices_eq_actualParityCarrier]
 exact h
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
variable [hPrimeSum : H2SievePrimeSumBound]
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
include hCutoffGeometry hPrimeSum hHighCoordinate
set_option maxHeartbeats 1200000 in
theorem exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
  (H : Section13HatLayers)
  {Dmin : ℕ} {d Δ Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
  (hDmin : 2 ≤ Dmin) :
  ∃ C1min : ℝ, 1 ≤ C1min ∧
   ∀ (S : BoundingSieve) (C1 C K : ℝ) (N D : ℕ) (s : ℝ),
    C1min ≤ C1 → 3 ≤ C → 2 ≤ K → 2 ≤ D →
    HasDimensionOneLocalProductBound S K →
    C1 * K ^ Θ < log (D : ℝ) →
    Odd N → 3 ≤ N → 1 < s → s ≤ 3 →
    Lemma144MovingDomainGlobalDepthAt S H C K d Δ (N - 1) Dmin →
    Lemma144CaseIISameCAt S H N D d Δ C K s := by
 have hbeta : 0 < 1 - Δ := sub_pos.mpr hsrc.hDelta_lt
 have hd7 : 7 < d := by
  have hfrac : 7 ≤ 7 / (1 - Δ) := by
   rw [le_div_iff₀ hbeta]
   nlinarith [hsrc.hDelta_pos]
  exact hfrac.trans_lt hsrc.h14_1
 have hd1 : 1 < d := by linarith
 obtain ⟨Dg, _hDg, hg⟩ :=
  exists_sourceSigma_doubleRounded_geometry_threshold d hd1
 obtain ⟨Derr, herrorAt⟩ := eventually_atTop.1
  (eventually_caseII_errorEnvelope_transport_uniform_in_S H hH hd1)
 obtain ⟨Dcoord, hcoordinateAt⟩ := eventually_atTop.1
  (eventually_recursiveCoordinate_le_quotient_sourceSigma_uniform hd1)
 obtain ⟨D146, _hD146, h146⟩ :=
  eventually_claim14_6_full_internal_at_sourceSigma
   hH hd1 hsrc.hDelta_pos hsrc.hDelta_lt
 obtain ⟨Cgap, hCgap1, hgap⟩ :=
  exists_caseIIConcreteRoundedRelativeBracketSourceLarge_gap_uniform hH hsrc
 obtain ⟨Ccase, CB, hCcase0, hCB0, hCaseBAll⟩ :=
  claim145_caseB_uniform_in_S H hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1
   hsrc.one_le_theta hH
 obtain ⟨Dconst, _hDconst, hconst3⟩ :=
  exists_claim145_gap_constant_threshold (C := (3 : ℝ)) (C145 := CB)
   (by norm_num) hsrc.hDelta_lt
 let A : ℝ := (1 + 3 * d) * (4 : ℝ) ^ d
 let Dlarge : ℝ := exp (max 1 (3 * A))
 let C1min : ℝ :=
  3 + max 0 Cgap + max 0 Ccase + max 0 Dg +
   (Derr : ℝ) + (Dcoord : ℝ) + max 0 D146 + max 0 Dconst +
   max 0 Dlarge + (Dmin ^ 2 : ℝ)
 have hmGap : 0 ≤ max (0 : ℝ) Cgap := le_max_left _ _
 have hmCase : 0 ≤ max (0 : ℝ) Ccase := le_max_left _ _
 have hmDg : 0 ≤ max (0 : ℝ) Dg := le_max_left _ _
 have hm146 : 0 ≤ max (0 : ℝ) D146 := le_max_left _ _
 have hmConst : 0 ≤ max (0 : ℝ) Dconst := le_max_left _ _
 have hmLarge : 0 ≤ max (0 : ℝ) Dlarge := le_max_left _ _
 have hCmin1 : 1 ≤ C1min := by
  dsimp [C1min]
  nlinarith [hmGap, hmCase, hmDg, hm146, hmConst, hmLarge]
 refine ⟨C1min, hCmin1, ?_⟩
 intro S C1 C K N D s hCmin hC3 hK hD2 hlocal hlarge hN hN3 hs1 hs3 hglobal
 have hCaseB := hCaseBAll S
 have hC10 : 0 ≤ C1 := hCmin1.trans hCmin |>.trans' zero_le_one
 have hK1 : 1 ≤ K := by linarith
 have hKpow : 1 ≤ K ^ Θ := Real.one_le_rpow hK1 hsrc.hTheta_pos.le
 have hC1log : C1 < log (D : ℝ) := by
  calc
   C1 = C1 * 1 := by ring
   _ ≤ C1 * K ^ Θ := mul_le_mul_of_nonneg_left hKpow hC10
   _ < log (D : ℝ) := hlarge
 have hCminlog : C1min < log (D : ℝ) := hCmin.trans_lt hC1log
 have hDnat1 : 1 < D := by omega
 have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
 have hD0 : (0 : ℝ) < (D : ℝ) := zero_lt_one.trans hDreal1
 have hlogDlt : log (D : ℝ) < (D : ℝ) := by
  exact (Real.log_le_sub_one_of_pos hD0).trans_lt
   (sub_lt_self _ zero_lt_one)
 have hCminD : C1min < (D : ℝ) := hCminlog.trans hlogDlt
 have hcuts : Cgap ≤ C1min ∧ Ccase ≤ C1min ∧ Dg ≤ C1min ∧
   (Derr : ℝ) ≤ C1min ∧ (Dcoord : ℝ) ≤ C1min ∧ D146 ≤ C1min ∧
   Dconst ≤ C1min ∧ Dlarge ≤ C1min ∧ (Dmin ^ 2 : ℝ) ≤ C1min := by
  dsimp [C1min]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
   linarith [le_max_right (0 : ℝ) Cgap, le_max_right (0 : ℝ) Ccase,
    le_max_right (0 : ℝ) Dg, le_max_right (0 : ℝ) D146,
    le_max_right (0 : ℝ) Dconst, le_max_right (0 : ℝ) Dlarge,
    Nat.cast_nonneg (α := ℝ) Derr, Nat.cast_nonneg (α := ℝ) Dcoord,
    sq_nonneg (Dmin : ℝ)]
 obtain ⟨hCgap, hCcase, hDg, hDerrR, hDcoordR, hD146, hDconst, hDlarge, hDsqR⟩ := hcuts
 have hDg := hDg.trans hCminD.le
 have hDerrR := hDerrR.trans hCminD.le
 have hDcoordR := hDcoordR.trans hCminD.le
 have hD146 := hD146.trans hCminD.le
 have hDconst := hDconst.trans hCminD.le
 have hDlarge := hDlarge.trans hCminD.le
 have hDsq : Dmin ^ 2 ≤ D := by exact_mod_cast hDsqR.trans hCminD.le
 have herrorD := herrorAt D (by exact_mod_cast hDerrR) S
 have hcoordinateD := hcoordinateAt D (by exact_mod_cast hDcoordR) S
 have hCgap := hCgap.trans hCmin
 have hCcase := hCcase.trans hCmin
 have hD4 : 4 ≤ D := by
  have : 4 ≤ Dmin ^ 2 := by nlinarith
  exact this.trans hDsq
 have hDnat1 : 1 < D := by omega
 have hDreal1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast hDnat1
 let y : ℕ := ⌈(D : ℝ) ^ (1 / (3 : ℝ))⌉₊
 let z : ℕ := ⌈(D : ℝ) ^ (1 / s)⌉₊
 let σ : ℝ := sourceSigma (D : ℝ) d
 have g := hg S D hDg s hs1 hs3
 have hscale : CarrierQuotientThresholdGeometry
   (suzukiSupportedBelow S y) D Dmin σ 3 := by
  simpa [y, σ] using caseII_raw_cubic_scale (d := d) S hDmin hDsq
 have hceil : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) → 2 ≤ p ∧ 2 * p ≤ D := by
  intro p hp _hpl hpu
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hrootle : (D : ℝ) ^ (1 / (3 : ℝ)) ≤ (y : ℝ) := by
   simpa [y] using Nat.le_ceil ((D : ℝ) ^ (1 / (3 : ℝ)))
  have hpD : (2 : ℝ) * p ≤ (D : ℝ) := by
   have hpyle : (p : ℝ) ≤ (y : ℝ) := hpu.le.trans hrootle
   linarith [g.hyDhalf]
  exact ⟨hp2, by exact_mod_cast hpD⟩
 have hdomains : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   inheritedCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) ∧
   recursiveCoordinate D p ∈ KappaOneModel.parityDomain 2 (N - 1) := by
  intro p hpCarrier
  have hp' := hpCarrier
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpFull : p ∈ S.prodPrimes.primeFactors :=
   (Finset.mem_filter.mp hp'.1).1
  obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
  have hinherited2 : 2 ≤ inheritedCoordinate D p :=
   (caseII_raw_inherited_gt_two hp2 (by omega) (by simpa [y] using hp'.2.2)).le
  have hrec2 : 2 ≤ recursiveCoordinate D p :=
   hinherited2.trans (coordinate_bounds hp2 h2p).1
  have hNm : (N - 1) % 2 = 0 := by
   have hmod : N % 2 = 1 := Nat.odd_iff.mp hN
   omega
  constructor <;> simp [KappaOneModel.parityDomain, *]
 have herror : CaseIIErrorEnvelopeTransport S H N D d :=
  herrorD N s hN hs1 hs3 (by simpa [y, σ] using hdomains)
 have hsource : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   finiteSourceLayer 1 2 (N - 1) (recursiveCoordinate D p) ≤
    finiteSourceLayer 1 2 (N - 1) (inheritedCoordinate D p) := by
  intro p hpCarrier
  have hp' := hpCarrier
  simp only [sigmaOneCarrier, Finset.mem_filter] at hp'
  have hpFull : p ∈ S.prodPrimes.primeFactors :=
   (Finset.mem_filter.mp hp'.1).1
  obtain ⟨hp2, h2p⟩ := hceil p hpFull hp'.2.1 (by simpa [y] using hp'.2.2)
  exact finiteSourceLayer_recursive_le_inherited (by norm_num) (N - 1) D p
   hp2 h2p (hdomains p hpCarrier).1 (hdomains p hpCarrier).2
 have hIH : NaturalCeilPointwiseInductionContract
   (suzukiSupportedBelow S y)
   (fun n D' p => ∑ m ∈ sourceParityIndices n, suzukiSourceV S m D' p)
   (fun p => suzukiVProduct S p)
   (fun n D' x => errorEnvelope H n (D' : ℝ) d x)
   2 C K Δ N D σ 3 := by
  intro p hpCarrier
  have hpSupport : p ∈ suzukiSupportedBelow S y :=
   (Finset.mem_filter.mp hpCarrier).1
  have hpPrime : p.Prime :=
   Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpSupport).1
  have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hpCarrier)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
  change (∑ m ∈ sourceParityIndices (N - 1),
   suzukiSourceV S m (D ⌈/⌉ p) p) ≤ _
  rw [sourceParityIndices_eq_actualParityCarrier,
   ← suzukiActualT_eq_parity_sum]
  have hpCarrierFull : p ∈ sigmaOneCarrier S.prodPrimes.primeFactors D σ 3 := by
   exact Finset.mem_filter.mpr ⟨
    (Finset.mem_filter.mp hpSupport).1, (Finset.mem_filter.mp hpCarrier).2⟩
  exact hglobal (D ⌈/⌉ p) p hqmin hq2 hpPrime.two_le
   (recursiveCoordinate D p) (hdomains p hpCarrier).2
   (by simpa [σ] using hcoordinateD 3 (by norm_num) p hpCarrierFull)
   (recursiveCoordinate_power_identity hpPrime.two_le hq2)
 have hEndpoint : Claim14_5Regime 2 (D : ℝ) σ C K σ σ →
   (∑ p ∈ suzukiSupportedBelow S ⌈(D : ℝ) ^ (1 / σ)⌉₊,
    S.nu p * (∑ m ∈ sourceParityIndices (N - 1),
     suzukiSourceV S m (D ⌈/⌉ p) p)) ≤
    caseIIOddClaim145Endpoint S d N D := by
  intro _
  have hrec := suzukiActualT_caseI_recurrence_natCeil
   (S := S) (N := N) (D := D) (s := σ)
   (by omega) (by omega) (by simpa [σ] using g.h3σ) rfl
  rw [caseIIOddClaim145Endpoint]
  simp_rw [sourceParityIndices_eq_actualParityCarrier,
   ← suzukiActualT_eq_parity_sum]
  simpa [σ] using le_of_eq hrec.symm
 have hnu : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   0 ≤ S.nu p := by
  intro p hp
  have hpf : p ∈ S.prodPrimes.primeFactors :=
   (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  exact (S.nu_pos_of_prime p (Nat.mem_primeFactors.mp hpf).1
   (Nat.mem_primeFactors.mp hpf).2.1).le
 have hlog : ∀ p ∈ sigmaOneCarrier (suzukiSupportedBelow S y) D σ 3,
   0 ≤ log ((D ⌈/⌉ p : ℕ) : ℝ) := by
  intro p hp
  have hps : p ∈ suzukiSupportedBelow S y := (Finset.mem_filter.mp hp).1
  have hpPrime : p.Prime :=
   Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hps).1
  have hqmin := ceilDiv_ge_threshold_of_scale hpPrime.pos (hscale p hp)
  have hq2 : 2 ≤ D ⌈/⌉ p := hDmin.trans hqmin
  exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ D ⌈/⌉ p by omega))
 have hT : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
   0 ≤ H.T (ErrorSign.ofDepth (N - 1)) (inheritedCoordinate D p) := by
  intro p hp _hpl hpu
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  exact (hH.positive _ _ (by
   have hcoord : 2 < inheritedCoordinate D p :=
    caseII_raw_inherited_gt_two hp2 hDnat1 hpu
   exact (show (0 : ℝ) < 2 by norm_num).trans hcoord)).le
 have h1413 : ∀ p ∈ S.prodPrimes.primeFactors,
   (D : ℝ) ^ (1 / σ) ≤ (p : ℝ) →
   (p : ℝ) < (D : ℝ) ^ (1 / (3 : ℝ)) →
   Claim14_13PointwisePremise H N (D : ℝ) d Δ
    (log (D : ℝ) / log (p : ℝ)) ((D : ℝ) / (p : ℝ)) := by
  intro p hp hpl hpu
  obtain ⟨hp2, h2p⟩ := hceil p hp (by simpa [σ] using hpl) hpu
  exact claim14_13_pointwise_carrier H (by omega) hp2 h2p hd1 hsrc.hDelta_pos
   (by simpa [inheritedCoordinate] using hT p hp hpl hpu)
 obtain ⟨hi, hii, hiiiAll⟩ := h146 (D : ℝ) hD146
 have hsign3 : 2 + (ErrorSign.ofDepth N).epsilon ≤ (3 : ℝ) := by
  rw [ErrorSign.ofDepth_of_odd hN]
  norm_num [ErrorSign.epsilon]
 have hiii := (hiiiAll (ErrorSign.ofDepth N) 3 hsign3 g.h3σ).le
 have hcut : 0 ≤ (1 - 1 / σ) ^ (1 - Δ) := by
  apply Real.rpow_nonneg
  have hσ0 : 0 < σ := by dsimp [σ]; linarith [g.h3σ]
  have : 1 / σ ≤ 1 := (div_le_one hσ0).2 (by linarith [g.h3σ])
  linarith
 have hLambda := lambda_three_le_perturb_three_mul_lambda_caseII
  hH.toSection13HatContract hDreal1 (by linarith : 0 ≤ d)
  (zero_lt_one.trans hs1) hs3
 have hE := one_third_le_errorEnvelope_caseII
  (d := d) hH.toSection13HatContract hN hDreal1 hs1 hs3
 have hP : 3 ≤ C * exp (sqrt K) := by
  have hexp : 1 ≤ exp (sqrt K) := Real.one_le_exp (Real.sqrt_nonneg K)
  calc
   3 ≤ C := hC3
   _ = C * 1 := by ring
   _ ≤ C * exp (sqrt K) :=
    mul_le_mul_of_nonneg_left hexp (by linarith)
 have hPE : 1 ≤ C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s := by
  nlinarith [mul_le_mul hP hE (by norm_num : (0 : ℝ) ≤ 1 / 3)
   (by positivity : 0 ≤ C * exp (sqrt K))]
 have hrelative :
   (∑ n ∈ sourceParityIndices N, suzukiSourceV S n D z) ≤
    caseIIOddClaim145Endpoint S d N D + suzukiVProduct S (z : ℝ) *
     (finiteSourceLayer 1 2 N s +
      (C * exp (sqrt K)) * errorEnvelope H N (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ) *
       caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ) d Δ
        (sourceSigma (D : ℝ) d) K) := by
  exact caseII_total_le_doubleRounded_direct_sourceLarge_relative_natCeil_of_errorTransport
   (S := S) (H := H) (N := N) (D := D) (y := y) (z := z)
   (σ := σ) (C := C) (C1 := C) (K := K) (ΘK := σ)
   (Δ := Δ) (d := d) (B0 := caseIIOddClaim145Endpoint S d N D) (s := s)
   hH.toSection13HatContract hN (by omega) g.hycube g.hyceil g.hyDhalf
   g.h3σ g.hD g.hDlarge g.hwy g.hy2 g.hyr2 g.hw2 hEndpoint hnu
   (by linarith) hlog hdomains herror hIH
   (by
    rw [hH.toSection13HatContract.betaHat_eq, ErrorSign.ofDepth_of_odd hN]
    norm_num [ErrorSign.epsilon])
   hK hlocal (by simpa [σ] using hii) hsrc.hDelta_pos hsrc.hDelta_lt
   (by simpa [σ] using hceil) hT h1413 hs1 hs3 g.hyrzr g.hyz
   g.hyLower g.hyUpper g.hzceil g.hzr2 g.h3dlog hE hcut hiii
   (by rw [ErrorSign.ofDepth_of_odd hN]; exact hLambda) hP hPE
 have hB := hCaseB C1 K N D (sourceSigma (D : ℝ) d)
  hCcase hK hlocal hD2 (by linarith [g.h3σ]) hlarge le_rfl
 have hendpointClaim : caseIIOddClaim145Endpoint S d N D ≤
   CB * claim14_5Scale S H N (D : ℝ) d Δ
    (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) := by
  simpa [ActualClaim145BoundAt, caseIIOddClaim145Endpoint] using hB
 have hA0 : 0 ≤ A := by dsimp [A]; positivity
 have hlogLarge : 3 * A ≤ log (D : ℝ) := by
  have hmax : max 1 (3 * A) ≤ log (D : ℝ) := by
   apply (Real.le_log_iff_exp_le hD0).2
   exact hDlarge
  exact (le_max_right 1 (3 * A)).trans hmax
 have hcoordLarge : A ≤ (1 / 3 : ℝ) * log (D : ℝ) := by linarith
 have hs0 : 0 < s := zero_lt_one.trans hs1
 have hrootD : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) := by
  have hexp : 1 / s ≤ (1 : ℝ) := by rw [div_le_one hs0]; exact hs1.le
  simpa only [Real.rpow_one] using
   Real.rpow_le_rpow_of_exponent_le hDreal1.le hexp
 have hzDnat : z ≤ D := by dsimp [z]; exact Nat.ceil_le.mpr hrootD
 have hzD : (z : ℝ) ≤ (D : ℝ) := by exact_mod_cast hzDnat
 have hV := suzukiVProduct_mono_antitone S hzD
 have hsdomain : s ∈ KappaOneModel.parityDomain 2 N := by
  rw [KappaOneModel.parityDomain, Nat.odd_iff.mp hN]
  norm_num
  exact hs1
 have hEtransport := errorEnvelope_coordinate_transport_full
  hH.toSection13HatContract
  (N := N) (D := (D : ℝ)) (d := d) (σ := sourceSigma (D : ℝ) d)
  (x := s) (y := sourceSigma (D : ℝ) d)
  (by linarith) hDreal1 (by simpa [A] using hcoordLarge) hi hsdomain
  (hs3.trans g.h3σ) le_rfl
 have hEσ0 : 0 ≤ errorEnvelope H N (D : ℝ) d (sourceSigma (D : ℝ) d) :=
  errorEnvelope_nonneg H N hDreal1 (by linarith [g.h3σ])
   (hH.positive (ErrorSign.ofDepth N) _ (by linarith [g.h3σ])).le
 have hL : 0 ≤ (log (D : ℝ)) ^ (-Δ) :=
  Real.rpow_nonneg (Real.log_pos hDreal1).le _
 have hVD : 0 ≤ claim14_5VProduct S (D : ℝ) := by
  simpa [claim14_5VProduct, suzukiVProduct] using
   (sieveDepthVolume_pos S (D : ℝ)).le
 have hVz : claim14_5VProduct S (D : ℝ) ≤ suzukiVProduct S (z : ℝ) := by
  simpa [claim14_5VProduct, suzukiVProduct] using hV
 have hconstBase := hconst3 (D : ℝ) hDconst
 have hconstant : CB ≤ 27 * C * (1 - Δ) * log (D : ℝ) / 32 := by
  calc
   CB ≤ 27 * 3 * (1 - Δ) * log (D : ℝ) / 32 := hconstBase
   _ ≤ 27 * C * (1 - Δ) * log (D : ℝ) / 32 := by
    gcongr
 have hgapD := hgap C1 K N D hCgap hK hD2 hlarge hN hN3
 have hscale :
   CB * claim14_5Scale S H N (D : ℝ) d Δ
     (sourceSigma (D : ℝ) d) K (sourceSigma (D : ℝ) d) ≤
    suzukiVProduct S (z : ℝ) *
     ((C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ)) *
      (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
       d Δ (sourceSigma (D : ℝ) d) K)) := by
  unfold claim14_5Scale
  simpa [z, mul_assoc] using claim145_endpoint_absorbed_by_caseII_gap
   hVD hVz (Real.exp_pos (sqrt K)).le hEσ0 hEtransport hL
   (Real.log_pos hDreal1) (by linarith [g.h3σ]) hsrc.hDelta_lt.le
   hCB0.le (by linarith : 0 ≤ C) hgapD hconstant
 have hendpoint : caseIIOddClaim145Endpoint S d N D ≤
   suzukiVProduct S (z : ℝ) *
    ((C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) *
     (1 - caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
      d Δ (sourceSigma (D : ℝ) d) K)) := hendpointClaim.trans hscale
 dsimp [Lemma144CaseIISameCAt]
 simpa [sourceParityIndices, z] using
  (caseII_sameC_of_relative_and_endpoint_gap
   (scale := C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
    (log (D : ℝ)) ^ (-Δ))
   (bracket := caseIIConcreteRoundedRelativeBracketSourceLarge N (D : ℝ)
    d Δ (sourceSigma (D : ℝ) d) K)
   hendpoint hrelative)
end
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem claim14_5VProduct_le_suzukiVProduct
  (S : BoundingSieve) {z D : ℝ} (hzD : z ≤ D) :
  claim14_5VProduct S D ≤ suzukiVProduct S z := by
 simpa only [claim14_5VProduct, suzukiVProduct] using
  (suzukiVProduct_mono_antitone S hzD)
theorem ActualClaim145BoundAt.to_lemma144_moving_of_scalar
  (S : BoundingSieve) (H : Section13HatLayers)
  {C C145 K d Δ s : ℝ} {N D : ℕ}
  (hC145 : 0 ≤ C145)
  (hH : Section13HatSourceContract H)
  (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
  (hzD : (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) ≤ (D : ℝ))
  (hscalar : C145 / (log (D : ℝ) * sourceSigma (D : ℝ) d) ≤ C)
  (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
  suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
    (finiteSourceLayer 1 2 N s +
     C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
 have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
 have hlog : 0 < log (D : ℝ) := Real.log_pos hD1
 have hsig : 0 < sourceSigma (D : ℝ) d := sourceSigma_pos_of_nat_two_le hD
 have hs0 : 0 < s := by
  by_cases hodd : N % 2 = 1
  ·
   rw [KappaOneModel.parityDomain, if_pos hodd] at hs
   norm_num at hs
   exact lt_trans zero_lt_one hs
  ·
   rw [KappaOneModel.parityDomain, if_neg hodd] at hs
   exact lt_of_lt_of_le (by norm_num) hs
 have hE : 0 ≤ errorEnvelope H N (D : ℝ) d s :=
  errorEnvelope_nonneg H N hD1 hs0.le
   (hH.toSection13HatContract.positive _ s hs0).le
 have hL : 0 ≤ (log (D : ℝ)) ^ (-Δ) := Real.rpow_nonneg hlog.le _
 have hV := claim14_5VProduct_le_suzukiVProduct S hzD
 have hV0 : 0 ≤ claim14_5VProduct S (D : ℝ) := by
  simpa [claim14_5VProduct, suzukiVProduct] using
   (sieveDepthVolume_pos S (D : ℝ)).le
 have hVz0 : 0 ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) :=
  (sieveDepthVolume_pos S _).le
 have hratio0 : 0 ≤ C145 / (log (D : ℝ) * sourceSigma (D : ℝ) d) :=
  div_nonneg hC145 (mul_pos hlog hsig).le
 have hmain := finiteSourceLayer_nonneg_on_parityDomain (by norm_num : (1 : ℝ) < 2) N hs
 change suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
  C145 * claim14_5Scale S H N (D : ℝ) d Δ (sourceSigma (D : ℝ) d) K s at hclaim
 apply hclaim.trans
 unfold claim14_5Scale
 calc
  C145 * (claim14_5VProduct S (D : ℝ) *
     (exp (sqrt K) /
      (log (D : ℝ) * sourceSigma (D : ℝ) d)) *
     errorEnvelope H N (D : ℝ) d s * (log (D : ℝ)) ^ (-Δ))
    = claim14_5VProduct S (D : ℝ) *
      (C145 / (log (D : ℝ) * sourceSigma (D : ℝ) d) *
       exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
        (log (D : ℝ)) ^ (-Δ)) := by ring
  _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
   gcongr
  _ ≤ suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 N s +
      C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ)) := by
   exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hmain) hVz0
noncomputable def claim145UniformNormalizationConstant (C145 d : ℝ) : ℝ :=
 C145 / (log 2 * sourceSigma 2 d)
theorem claim145_uniform_scalar_normalization
  (C145 d : ℝ) (hC145 : 0 ≤ C145) (hd : 0 < d) :
  0 ≤ claim145UniformNormalizationConstant C145 d ∧
   ∀ D : ℕ, 2 ≤ D →
    C145 / (log (D : ℝ) * sourceSigma (D : ℝ) d) ≤
     claim145UniformNormalizationConstant C145 d := by
 have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
 have hinner2 : 1 < log (27 * (2 : ℝ)) := by
  have harg : 0 < 27 * (2 : ℝ) := by norm_num
  apply (Real.lt_log_iff_exp_lt harg).2
  exact Real.exp_one_lt_d9.trans (by norm_num)
 have hsigma2 : 0 < sourceSigma 2 d := by
  unfold sourceSigma
  exact mul_pos (Real.rpow_pos_of_pos hlog2 _) (Real.log_pos hinner2)
 have hden2 : 0 < log 2 * sourceSigma 2 d := mul_pos hlog2 hsigma2
 constructor
 ·
  exact div_nonneg hC145 hden2.le
 intro D hD
 have hDreal : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
 have hDpos : 0 < (D : ℝ) := by positivity
 have hlogD : 0 < log (D : ℝ) :=
  Real.log_pos (by exact_mod_cast (show 1 < D by omega))
 have hlog_mono : log (2 : ℝ) ≤ log (D : ℝ) :=
  Real.strictMonoOn_log.monotoneOn (by norm_num) hDpos hDreal
 have hrpow_mono :
   (log (2 : ℝ)) ^ (1 / d) ≤
    (log (D : ℝ)) ^ (1 / d) :=
  Real.rpow_le_rpow hlog2.le hlog_mono (by positivity)
 have h27mono : (27 : ℝ) * 2 ≤ 27 * (D : ℝ) := by nlinarith
 have hlog27Dpos : 0 < log (27 * (D : ℝ)) :=
  Real.log_pos (by nlinarith)
 have hlog27mono :
   log (27 * (2 : ℝ)) ≤ log (27 * (D : ℝ)) :=
  Real.strictMonoOn_log.monotoneOn
   (show 0 < 27 * (2 : ℝ) by norm_num)
   (show 0 < 27 * (D : ℝ) by positivity) h27mono
 have hloglog_mono :
   log (log (27 * (2 : ℝ))) ≤
    log (log (27 * (D : ℝ))) :=
  Real.strictMonoOn_log.monotoneOn
   (show 0 < log (27 * (2 : ℝ)) by linarith [hinner2])
   hlog27Dpos hlog27mono
 have hsigma_mono : sourceSigma 2 d ≤ sourceSigma (D : ℝ) d := by
  unfold sourceSigma
  exact mul_le_mul hrpow_mono hloglog_mono
   (Real.log_pos hinner2).le (Real.rpow_nonneg hlogD.le _)
 have hden_mono :
   log 2 * sourceSigma 2 d ≤
    log (D : ℝ) * sourceSigma (D : ℝ) d :=
  mul_le_mul hlog_mono hsigma_mono hsigma2.le hlogD.le
 exact div_le_div_of_nonneg_left hC145 hden2 hden_mono
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem natCeil_rpow_le_self_on_parityDomain
  {N D : ℕ} {s : ℝ} (hD : 2 ≤ D)
  (hs : s ∈ KappaOneModel.parityDomain 2 N) :
  ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ D := by
 have hs1 : 1 < s := by
  by_cases hodd : N % 2 = 1
  ·
   simp [KappaOneModel.parityDomain, hodd] at hs
   norm_num at hs ⊢
   exact hs
  ·
   have hs2 : 2 ≤ s := by
    simpa [KappaOneModel.parityDomain, hodd] using hs
   linarith
 have hs0 : 0 < s := zero_lt_one.trans hs1
 apply Nat.ceil_le.mpr
 calc
  (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 : ℝ) :=
   Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ D by omega))
    ((div_le_one hs0).2 hs1.le)
  _ = (D : ℝ) := Real.rpow_one _
theorem actualClaim145_to_moving_at_common_constant
  (S : BoundingSieve) (H : Section13HatLayers)
  {C C145 K d Δ s : ℝ} {N D : ℕ}
  (hC145 : 0 ≤ C145) (hd : 0 < d)
  (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
  (hH : Section13HatSourceContract H)
  (hD : 2 ≤ D) (hs : s ∈ KappaOneModel.parityDomain 2 N)
  (hclaim : ActualClaim145BoundAt S H N D d Δ K s C145) :
  suzukiActualT S N D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
    (finiteSourceLayer 1 2 N s +
     C * exp (sqrt K) * errorEnvelope H N (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
 apply ActualClaim145BoundAt.to_lemma144_moving_of_scalar S H hC145 hH hD hs
  (by exact_mod_cast natCeil_rpow_le_self_on_parityDomain hD hs)
 ·
  exact (claim145_uniform_scalar_normalization C145 d hC145 hd).2 D hD |>.trans hCnorm
 ·
  exact hclaim
theorem lemma14_4_noDmin_successor_of_actual_cases
  (S : BoundingSieve) (H : Section13HatLayers)
  {C C145 K d Δ C1 Θ : ℝ} (N : ℕ)
  (hC145 : 0 ≤ C145) (hd : 0 < d)
  (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
  (hH : Section13HatSourceContract H)
  (_hK : 2 ≤ K) (_hlocal : HasDimensionOneLocalProductBound S K)
  (hpred : Lemma144MovingDomainNatCeilAt S H C K d Δ N 2)
  (hclaim : ∀ (D : ℕ) (s : ℝ),
   2 ≤ D → 2 ≤ s →
   (log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
   ActualClaim145BoundAt S H (N + 1) D d Δ K s C145)
  (hcaseI : ∀ (D : ℕ) (s : ℝ),
   2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
   s ≤ sourceSigma (D : ℝ) d →
   2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   ¬ (log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
   ¬ Lemma144CaseIIFinalSide (N + 1) s →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
   suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 (N + 1) s +
      C * exp (sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ)))
  (hcaseII : ∀ (D : ℕ) (s : ℝ),
   2 ≤ D → s ∈ KappaOneModel.parityDomain 2 (N + 1) →
   s ≤ sourceSigma (D : ℝ) d →
   2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   Lemma144CaseIIFinalSide (N + 1) s →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
   suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 (N + 1) s +
      C * exp (sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ))) :
  Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2 := by
 have hpredGlobal := lemma144MovingDomainGlobalDepthAt_of_natCeil
  S H C K d Δ N 2 hpred
 intro D _hcut hD s hs hsSigma hz
 by_cases hs2 : 2 ≤ s
 ·
  by_cases hregime :
    log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s
  ·
   exact actualClaim145_to_moving_at_common_constant S H hC145 hd hCnorm hH hD hs
    (hclaim D s hD hs2 hregime)
  ·
   by_cases hII : Lemma144CaseIIFinalSide (N + 1) s
   ·
    exact hcaseII D s hD hs hsSigma hz hII hpredGlobal
   ·
    exact hcaseI D s hD hs hsSigma hz hregime hII hpredGlobal
 ·
  have hodd : Odd (N + 1) := by
   by_contra heven
   have hmod : (N + 1) % 2 ≠ 1 := by simpa [Nat.odd_iff] using heven
   have : 2 ≤ s := by simpa [KappaOneModel.parityDomain, hmod] using hs
   exact hs2 this
  have hII : Lemma144CaseIIFinalSide (N + 1) s :=
   ⟨hodd, le_trans (le_of_not_ge hs2) (by norm_num)⟩
  exact hcaseII D s hD hs hsSigma hz hII hpredGlobal
theorem lemma14_4_noDmin_allDepth_induction
  (S : BoundingSieve) (H : Section13HatLayers)
  (C K d Δ : ℝ)
  (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
  (hsucc : ∀ N : ℕ, 1 ≤ N →
   Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 →
   Lemma144MovingDomainNatCeilAt S H C K d Δ (N + 1) 2) :
  ∀ N : ℕ, 1 ≤ N →
   Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
 intro N hN
 induction N, hN using Nat.le_induction with
 | base => exact hbase
 | succ N hN ih => exact hsucc N hN ih
theorem lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases
  (S : BoundingSieve) (H : Section13HatLayers)
  {C C145 K d Δ C1 Θ : ℝ}
  (hC145 : 0 ≤ C145) (hd : 0 < d)
  (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
  (hH : Section13HatSourceContract H)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
  (hbase : Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2)
  (hclaim : ∀ (N D : ℕ) (s : ℝ),
   1 ≤ N → 2 ≤ D → 2 ≤ s →
   (log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
   ActualClaim145BoundAt S H N D d Δ K s C145)
  (hcaseI : ∀ (N D : ℕ) (s : ℝ),
   1 ≤ N → 2 ≤ D →
   s ∈ KappaOneModel.parityDomain 2 (N + 1) →
   s ≤ sourceSigma (D : ℝ) d →
   2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   ¬ (log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
   ¬ Lemma144CaseIIFinalSide (N + 1) s →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
   suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 (N + 1) s +
      C * exp (sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ)))
  (hcaseII : ∀ (N D : ℕ) (s : ℝ),
   1 ≤ N → 2 ≤ D →
   s ∈ KappaOneModel.parityDomain 2 (N + 1) →
   s ≤ sourceSigma (D : ℝ) d →
   2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   Lemma144CaseIIFinalSide (N + 1) s →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
   suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 (N + 1) s +
      C * exp (sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ))) :
  ∀ N : ℕ, 1 ≤ N →
   Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
 apply lemma14_4_noDmin_allDepth_induction S H C K d Δ hbase
 intro N hN hpred
 exact lemma14_4_noDmin_successor_of_actual_cases S H N hC145 hd hCnorm
  hH hK hlocal hpred
  (fun D s hD hs hregime => hclaim (N + 1) D s (by omega) hD hs hregime)
  (fun D s hD hs hsSigma hz hregime hside hglobal =>
   hcaseI N D s hN hD hs hsSigma hz hregime hside hglobal)
  (fun D s hD hs hsSigma hz hside hglobal =>
   hcaseII N D s hN hD hs hsSigma hz hside hglobal)
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
noncomputable def lemma144BaseOneUniformConstant (K Δ : ℝ) : ℝ :=
 9 * K * (log 2) ^ (Δ - 1) / exp (sqrt K)
noncomputable def lemma144BaseOneGlobalConstant (Δ : ℝ) : ℝ :=
 18 * (log 2) ^ (Δ - 1)
theorem lemma144BaseOneUniformConstant_le_global
  {K Δ : ℝ} (hK : 0 ≤ K) :
  lemma144BaseOneUniformConstant K Δ ≤ lemma144BaseOneGlobalConstant Δ := by
 have hsqrt : 0 ≤ sqrt K := Real.sqrt_nonneg K
 have hsquare : (sqrt K) ^ 2 = K := Real.sq_sqrt hK
 have hseries := Real.pow_div_factorial_le_exp (sqrt K) hsqrt 2
 norm_num [Nat.factorial] at hseries
 rw [hsquare] at hseries
 have hexp : 0 < exp (sqrt K) := Real.exp_pos _
 have hratio : K / exp (sqrt K) ≤ 2 := by
  apply (div_le_iff₀ hexp).2
  linarith
 have hpow : 0 ≤ (log 2) ^ (Δ - 1) := Real.rpow_nonneg (Real.log_pos (by norm_num)).le _
 unfold lemma144BaseOneUniformConstant lemma144BaseOneGlobalConstant
 calc
  9 * K * (log 2) ^ (Δ - 1) / exp (sqrt K) =
    9 * (log 2) ^ (Δ - 1) * (K / exp (sqrt K)) := by ring
  _ ≤ 9 * (log 2) ^ (Δ - 1) * 2 := by gcongr
  _ = 18 * (log 2) ^ (Δ - 1) := by ring
private theorem baseOne_localError_le_uniformEnvelope
  {H : Section13HatLayers} (hH : Section13HatContract H 2)
  {D : ℕ} {d Δ C K s : ℝ}
  (hD : 2 ≤ D) (hΔ1 : Δ < 1) (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
  (hK : 2 ≤ K) (hs : 1 < s) (hs3 : s ≤ 3) :
  9 * K / (s * log (D : ℝ)) ≤
   C * exp (sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
    (log (D : ℝ)) ^ (-Δ) := by
 have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
 have hlog : 0 < log (D : ℝ) := Real.log_pos hD1
 have hlog2 : 0 < log (2 : ℝ) := Real.log_pos (by norm_num)
 have hlogmono : log (2 : ℝ) ≤ log (D : ℝ) := by
  exact Real.strictMonoOn_log.monotoneOn
   (show (0 : ℝ) < 2 by norm_num) (zero_lt_one.trans hD1)
   (by exact_mod_cast hD)
 have hexp0 : 0 < exp (sqrt K) := Real.exp_pos _
 have hK0 : 0 ≤ K := le_trans (by norm_num) hK
 have hpow :
   (log (D : ℝ)) ^ (Δ - 1) ≤ (log 2) ^ (Δ - 1) :=
  Real.rpow_le_rpow_of_nonpos hlog2 hlogmono (by linarith)
 have hcoef0 :
   9 * K * (log 2) ^ (Δ - 1) ≤
    C * exp (sqrt K) := by
  have hm := mul_le_mul_of_nonneg_right hC hexp0.le
  simpa [lemma144BaseOneUniformConstant, div_eq_mul_inv] using hm
 have hcoef :
   9 * K * (log (D : ℝ)) ^ (Δ - 1) ≤
    C * exp (sqrt K) := by
  exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num) hK0)).trans hcoef0
 have hraw :
   9 * K / (s * log (D : ℝ)) ≤
    C * exp (sqrt K) * (1 / s) *
     (log (D : ℝ)) ^ (-Δ) := by
  rw [div_le_iff₀ (mul_pos (zero_lt_one.trans hs) hlog)]
  have hp := mul_le_mul_of_nonneg_right hcoef
   (Real.rpow_nonneg hlog.le (1 - Δ))
  have hpowcancel :
    (log (D : ℝ)) ^ (Δ - 1) *
     (log (D : ℝ)) ^ (1 - Δ) = 1 := by
   rw [← Real.rpow_add hlog]
   norm_num
  calc
   9 * K ≤
     (9 * K * (log (D : ℝ)) ^ (Δ - 1)) *
      (log (D : ℝ)) ^ (1 - Δ) := by
       rw [mul_assoc, hpowcancel, mul_one]
   _ ≤ (C * exp (sqrt K)) *
      (log (D : ℝ)) ^ (1 - Δ) := hp
   _ = (C * exp (sqrt K) * (1 / s) *
      (log (D : ℝ)) ^ (-Δ)) *
       (s * log (D : ℝ)) := by
      rw [show (1 - Δ : ℝ) = -Δ + 1 by ring, Real.rpow_add hlog,
       Real.rpow_one]
      field_simp [ne_of_gt (zero_lt_one.trans hs)]
 have hE : 1 / s ≤ errorEnvelope H 1 (D : ℝ) d s :=
  one_div_le_errorEnvelope_one_lowStrip hH hD1 (zero_lt_one.trans hs) hs3
 have hC0 : 0 ≤ C := by
  have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
   unfold lemma144BaseOneUniformConstant
   positivity
  exact hconst0.trans hC
 exact hraw.trans (mul_le_mul_of_nonneg_right
  (mul_le_mul_of_nonneg_left hE (mul_nonneg hC0 hexp0.le))
  (Real.rpow_nonneg hlog.le _))
private theorem baseOne_lowStrip_le_uniformEnvelope
  {S : BoundingSieve} {H : Section13HatLayers}
  (hH : Section13HatContract H 2)
  {d Δ C K : ℝ} (hΔ1 : Δ < 1)
  (hC : lemma144BaseOneUniformConstant K Δ ≤ C)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
  (D : ℕ) (s : ℝ) (hD : 2 ≤ D)
  (hs : s ∈ KappaOneModel.parityDomain 2 1) (hs3 : s ≤ 3)
  (hz2 : 2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊) :
  suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
    (finiteSourceLayer 1 2 1 s +
     C * exp (sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
 have hs1 : 1 < s := by
  norm_num [KappaOneModel.parityDomain] at hs ⊢
  exact hs
 have hs0 : 0 < s := zero_lt_one.trans hs1
 have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
 by_cases hroot : 2 ≤ (D : ℝ) ^ (1 / s)
 ·
  have hdom : s ∈ suzukiParityDomainOne 2 1 := by
   simpa [suzukiParityDomainOne] using hs
  have hbase := lemma14_4_base_one_natCeil
   (S := S) (D := D) (z := ⌈(D : ℝ) ^ (1 / s)⌉₊)
   (s := s) (K := K) rfl hD1 hdom hs3 hroot
   (le_trans (by norm_num) hK) hlocal
  have habs := baseOne_localError_le_uniformEnvelope
   (d := d) hH hD hΔ1 hC hK hs1 hs3
  exact hbase.trans (mul_le_mul_of_nonneg_left
   (add_le_add (le_refl _) habs) (suzukiVProduct_nonneg S _))
 ·
  have hrootlt : (D : ℝ) ^ (1 / s) < 2 := lt_of_not_ge hroot
  have hzle : ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤ 2 := Nat.ceil_le.mpr hrootlt.le
  have hzEq : ⌈(D : ℝ) ^ (1 / s)⌉₊ = 2 := by omega
  rw [suzukiActualT_one]
  rw [suzukiSourceV_one_eq_zero_of_cube_lt_below S (by
   intro p hp
   rw [hzEq] at hp
   interval_cases p <;> norm_num <;> omega)]
  apply mul_nonneg (suzukiVProduct_nonneg S _)
  have hmain : 0 ≤ finiteSourceLayer 1 2 1 s := by
   rw [finiteSourceLayer_one_eq_lowStrip hs3]
   positivity
  have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
   errorEnvelope_nonneg H 1 hD1 hs0.le
    (hH.positive _ s hs0).le
  have hC0 : 0 ≤ C := by
   have hconst0 : 0 ≤ lemma144BaseOneUniformConstant K Δ := by
    unfold lemma144BaseOneUniformConstant
    positivity
   exact hconst0.trans hC
  exact add_nonneg hmain (by positivity)
theorem lemma14_4_base_one_lowStrip_global_allD
  {S : BoundingSieve} {H : Section13HatLayers}
  (hH : Section13HatContract H 2)
  {d Δ C K : ℝ} (hΔ1 : Δ < 1)
  (hC : lemma144BaseOneGlobalConstant Δ ≤ C)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  ∀ (D : ℕ) (s : ℝ),
   2 ≤ D → s ∈ KappaOneModel.parityDomain 2 1 → s ≤ 3 →
   2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 1 s +
      C * exp (sqrt K) * errorEnvelope H 1 (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ)) := by
 intro D s hD hs hs3 hz2
 exact baseOne_lowStrip_le_uniformEnvelope hH hΔ1
  ((lemma144BaseOneUniformConstant_le_global (by linarith : 0 ≤ K)).trans hC)
  hK hlocal D s hD hs hs3 hz2
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem finiteSourceLayer_one_eq_zero_of_three_le
  {s : ℝ} (hs3 : 3 ≤ s) :
  finiteSourceLayer 1 2 1 s = 0 := by
 simp [finiteSourceLayer, suzukiLayer, baseLower, dPowDensity,
  intervalIntegral.integral_const]
 norm_num at hs3 ⊢
 rw [min_eq_right hs3]
 ring
 exact Or.inr trivial
theorem suzukiActualT_one_natCeil_eq_zero_of_three_lt
  (S : BoundingSieve) {D : ℕ} {s : ℝ}
  (hD : 1 ≤ D) (hs3 : 3 < s) :
  suzukiActualT S 1 D ⌈(D : ℝ) ^ (1 / s)⌉₊ = 0 := by
 rw [suzukiActualT_one]
 apply suzukiSourceV_one_eq_zero_of_cube_lt_below
 intro p hp
 have hDreal : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
 have hs0 : 0 < (3 : ℝ) := by norm_num
 have hcut : (D : ℝ) ^ (1 / s) ≤ (D : ℝ) ^ (1 / 3 : ℝ) :=
  rpow_one_div_mono_of_le hDreal hs0 hs3.le
 have hroot0 : 0 < (D : ℝ) ^ (1 / s) := by positivity
 have hpRoot : (p : ℝ) < (D : ℝ) ^ (1 / s) := by
  rw [← Nat.lt_ceil]
  exact hp
 have hpCubeRoot : (p : ℝ) < (D : ℝ) ^ (1 / 3 : ℝ) :=
  hpRoot.trans_le hcut
 by_cases hp0 : p = 0
 ·
  subst p
  simp
  omega
 have hpReal0 : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hp0)
 have hDpos : 0 < (D : ℝ) := lt_of_lt_of_le zero_lt_one hDreal
 have hr := Real.lt_rpow_inv_iff_of_pos
  (x := (p : ℝ)) (y := (D : ℝ)) (z := (3 : ℝ))
  hpReal0.le hDpos.le (by norm_num)
 norm_num [one_div] at hr
 have hpCubeReal : (p : ℝ) ^ (3 : ℕ) < (D : ℝ) := hr.mp hpCubeRoot
 exact_mod_cast hpCubeReal
end
end
section
open scoped Classical
open Filter Finset MeasureTheory Set Topology
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
theorem lemma14_4_base_one_full_global_allD
  {S : BoundingSieve} {H : Section13HatLayers}
  (hH : Section13HatContract H 2)
  {d Δ C K : ℝ} (hΔ1 : Δ < 1)
  (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K) :
  Lemma144MovingDomainNatCeilAt S H C K d Δ 1 2 := by
 intro D _hcut hD s hs hsSigma hz2
 by_cases hs3 : s ≤ 3
 ·
  exact lemma14_4_base_one_lowStrip_global_allD hH hΔ1 hCbase hK hlocal
   D s hD hs hs3 hz2
 ·
  have hs3' : 3 < s := lt_of_not_ge hs3
  rw [suzukiActualT_one_natCeil_eq_zero_of_three_lt S (by omega) hs3']
  rw [finiteSourceLayer_one_eq_zero_of_three_le hs3'.le, zero_add]
  have hs1 : 1 < s := by
   norm_num [KappaOneModel.parityDomain] at hs ⊢
   exact hs
  have hD1 : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hE : 0 ≤ errorEnvelope H 1 (D : ℝ) d s :=
   errorEnvelope_nonneg H 1 hD1 (by linarith) (hH.positive _ s (by linarith)).le
  have hC0 : 0 ≤ C :=
   (by unfold lemma144BaseOneGlobalConstant; positivity :
    0 ≤ lemma144BaseOneGlobalConstant Δ) |>.trans hCbase
  exact mul_nonneg (suzukiVProduct_nonneg S _) (by positivity)
theorem lemma144_caseI_additive_to_moving
  (S : BoundingSieve) (H : Section13HatLayers)
  {C K d Δ s : ℝ} {M D : ℕ}
  (h : suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
    sigma12InheritedBudget S H M D ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s) :
  suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
    (finiteSourceLayer 1 2 M s +
     C * exp (sqrt K) * errorEnvelope H M (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
 apply h.trans_eq
 unfold sigma12InheritedBudget
 ring
theorem lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even
  (S : BoundingSieve) (H : Section13HatLayers)
  {C C145 K d Δ C1 Θ : ℝ}
  (hC145 : 0 ≤ C145) (hd : 0 < d)
  (hCnorm : claim145UniformNormalizationConstant C145 d ≤ C)
  (hH : Section13HatSourceContract H)
  (hΔ1 : Δ < 1)
  (hCbase : lemma144BaseOneGlobalConstant Δ ≤ C)
  (hK : 2 ≤ K) (hlocal : HasDimensionOneLocalProductBound S K)
  (hclaim : ∀ (N D : ℕ) (s : ℝ),
   1 ≤ N → 2 ≤ D → 2 ≤ s →
   (log (D : ℝ) ≤ C1 * K ^ Θ ∨ sourceSigma (D : ℝ) d ≤ s) →
   ActualClaim145BoundAt S H N D d Δ K s C145)
  (hstrict : ∀ (M D : ℕ) (s : ℝ),
   2 ≤ M → s ∈ KappaOneModel.parityDomain 2 M →
   s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) →
   2 ≤ s → 2 + (ErrorSign.ofDepth M).epsilon ≤ s →
   C1 * K ^ Θ < log (D : ℝ) →
   s ≤ sourceSigma (D : ℝ) d →
   H.betaHat + (ErrorSign.ofDepth M).epsilon < s →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
   suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / s)⌉₊ * finiteSourceLayer 1 2 M s +
     sigma12InheritedBudget S H M D
      ⌈(D : ℝ) ^ (1 / s)⌉₊ C K d Δ s)
  (heven : ∀ (M D : ℕ),
   Even M → 2 ≤ M → (2 : ℝ) ≤ sourceSigma (D : ℝ) d →
   C1 * K ^ Θ < log (D : ℝ) →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ (M - 1) 2 →
   suzukiActualT S M D ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ ≤
    suzukiVProduct S ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ *
     finiteSourceLayer 1 2 M 2 +
    sigma12InheritedBudget S H M D
     ⌈(D : ℝ) ^ (1 / (2 : ℝ))⌉₊ C K d Δ 2)
  (hcaseII : ∀ (N D : ℕ) (s : ℝ),
   1 ≤ N → 2 ≤ D →
   s ∈ KappaOneModel.parityDomain 2 (N + 1) →
   s ≤ sourceSigma (D : ℝ) d →
   2 ≤ ⌈(D : ℝ) ^ (1 / s)⌉₊ →
   Lemma144CaseIIFinalSide (N + 1) s →
   Lemma144MovingDomainGlobalDepthAt S H C K d Δ N 2 →
   suzukiActualT S (N + 1) D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
    suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
     (finiteSourceLayer 1 2 (N + 1) s +
      C * exp (sqrt K) * errorEnvelope H (N + 1) (D : ℝ) d s *
       (log (D : ℝ)) ^ (-Δ))) :
  ∀ N : ℕ, 1 ≤ N →
   Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
 apply lemma14_4_noDmin_allDepth_of_actualClaim145_and_cases S H
  hC145 hd hCnorm hH hK hlocal
  (lemma14_4_base_one_full_global_allD hH.toSection13HatContract hΔ1 hCbase hK hlocal)
  hclaim
 ·
  intro N D s hN hD hs hsSigma hz hregime hnotII hglobal
  have hlarge : C1 * K ^ Θ < log (D : ℝ) :=
   lt_of_not_ge (fun hsmall => hregime (Or.inl hsmall))
  let M := N + 1
  have hM2 : 2 ≤ M := by dsimp [M]; omega
  by_cases hMeven : Even M
  ·
   by_cases hsEq : s = 2
   ·
    subst s
    exact lemma144_caseI_additive_to_moving S H
     (heven M D hMeven hM2 hsSigma hlarge (by simpa [M] using hglobal))
   ·
    have hs2lt : (2 : ℝ) < s := lt_of_le_of_ne (by
     simpa [M, KappaOneModel.parityDomain, Nat.even_iff.mp hMeven] using hs) (Ne.symm hsEq)
    have hpredMod : (M - 1) % 2 = 1 := by
     have hm := Nat.even_iff.mp hMeven
     omega
    have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
     simp [KappaOneModel.parityDomain, hpredMod]
     linarith
    have hnotOdd : ¬ Odd M := Nat.not_odd_iff_even.mpr hMeven
    have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
     simp [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon]
     exact hs2lt.le
    have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
     rw [hH.betaHat_eq]
     simpa [ErrorSign.ofDepth, hnotOdd, ErrorSign.epsilon] using hs2lt
    exact lemma144_caseI_additive_to_moving S H
     (hstrict M D s hM2 (by simpa [M] using hs) hspred hs2lt.le hlower
      hlarge hsSigma hthreshold (by simpa [M] using hglobal))
  ·
   have hModd : Odd M := Nat.not_even_iff_odd.mp hMeven
   have hs3 : (3 : ℝ) < s := by
    apply lt_of_not_ge
    intro hsle
    exact hnotII ⟨by simpa [M] using hModd, hsle⟩
   have hpredMod : (M - 1) % 2 = 0 := by
    have hm := Nat.odd_iff.mp hModd
    omega
   have hspred : s - 1 ∈ KappaOneModel.parityDomain 2 (M - 1) := by
    simp [KappaOneModel.parityDomain, hpredMod]
    linarith
   have hlower : 2 + (ErrorSign.ofDepth M).epsilon ≤ s := by
    rw [ErrorSign.ofDepth_of_odd hModd]
    norm_num [ErrorSign.epsilon]
    exact hs3.le
   have hthreshold : H.betaHat + (ErrorSign.ofDepth M).epsilon < s := by
    rw [hH.betaHat_eq, ErrorSign.ofDepth_of_odd hModd]
    norm_num [ErrorSign.epsilon]
    exact hs3
   exact lemma144_caseI_additive_to_moving S H
    (hstrict M D s hM2 (by simpa [M] using hs) hspred (by linarith) hlower
     hlarge hsSigma hthreshold (by simpa [M] using hglobal))
 ·
  exact hcaseII
end
end
section
open scoped Classical
open Finset MeasureTheory Set
section
open LinearSieve SwitchingPrinciple SuzukiFiniteContinuousLayers
open SwitchingPrinciple.SuzukiLemma144Equation1410
open SwitchingPrinciple.SuzukiLemma144KappaOne
def Claim145SourceCompleteUniformInS
  (H : Section13HatLayers) (d Δ Θ : ℝ) : Prop :=
 ∃ C1min CB : ℝ, 0 < C1min ∧ 0 < CB ∧
  ∀ C1 : ℝ, C1min ≤ C1 →
   ∃ C145 : ℝ, 0 < C145 ∧
    ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
     2 ≤ K → HasDimensionOneLocalProductBound S K →
     2 ≤ D → 2 ≤ s →
     (log (D : ℝ) ≤ C1 * K ^ Θ ∨
      sourceSigma (D : ℝ) d ≤ s) →
     ActualClaim145BoundAt S H N D d Δ K s C145
class _root_.H2SieveOddLowStripBound : Prop where
 bound
  (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
  (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd' : 7 / (1-Δ) < d) (hΘ' : 2 / Θ + 3 / d < 1-Δ) :
  ∃ C145 : ℝ, 0 ≤ C145 ∧
   ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
    2 ≤ K → Odd N → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 1 < s → s ≤ 2 →
    log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s C145
section
variable [hOddStrip : H2SieveOddLowStripBound]
include hOddStrip
theorem claim145_odd_lowStrip_smallLog_actual_uniform_in_S
  (H : Section13HatLayers) {d Δ C1 Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hC1 : 0 ≤ C1) (hΘ : 0 < Θ) (hd : 0 < d)
  (hsource : 2 / d < 1 / Θ) (hΔ0 : 0 < Δ) (hΔ1 : Δ < 1)
  (hd' : 7 / (1-Δ) < d) (hΘ' : 2 / Θ + 3 / d < 1-Δ) :
  ∃ C145 : ℝ, 0 ≤ C145 ∧
   ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
    2 ≤ K → Odd N → HasDimensionOneLocalProductBound S K →
    2 ≤ D → 1 < s → s ≤ 2 →
    log (D : ℝ) ≤ C1 * K ^ Θ →
    ActualClaim145BoundAt S H N D d Δ K s C145 := hOddStrip.bound H hH hC1 hΘ hd hsource hΔ0 hΔ1 hd' hΘ'
end
private theorem caseII_sameCAt_to_literal_moving_uniform
  (S : BoundingSieve) (H : Section13HatLayers)
  {M D : ℕ} {d Δ C K s : ℝ}
  (h : Lemma144CaseIISameCAt S H M D d Δ C K s) :
  suzukiActualT S M D ⌈(D : ℝ) ^ (1 / s)⌉₊ ≤
   suzukiVProduct S (⌈(D : ℝ) ^ (1 / s)⌉₊ : ℝ) *
    (finiteSourceLayer 1 2 M s +
     C * exp (sqrt K) * errorEnvelope H M (D : ℝ) d s *
      (log (D : ℝ)) ^ (-Δ)) := by
 exact caseII_sameCAt_to_literal_moving S H h
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
variable [hRatio : H2SieveReverseRatioBound]
variable [hPrimeSum : H2SievePrimeSumBound]
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
variable [hOddStrip : H2SieveOddLowStripBound]
include hCutoffGeometry hRatio hPrimeSum hHighCoordinate hOddStrip
theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
  (H : Section13HatLayers) {d Δ Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hsrc : SuzukiClaim145SourceParameters d Δ Θ)
  (hclaimUniform : Claim145SourceCompleteUniformInS H d Δ Θ) :
  ∃ C1min : ℝ, 0 < C1min ∧
   ∀ C1 : ℝ, C1min ≤ C1 →
    ∃ C145 Clow C : ℝ,
     0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
     ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      ∀ N : ℕ, 1 ≤ N →
       Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
 obtain ⟨C1claim, _CBclaim, hC1claim, _hCBclaim, hclaimAll⟩ := hclaimUniform
 obtain ⟨C1strict, CBstrict, hC1strict, hCBstrict, hstrictAll⟩ :=
  exists_lemma14_4_caseI_final_producer_sourceLargeLog_pointwise_uniform_in_S
   H hH hsrc
 obtain ⟨C1even, CBeven, hC1even, hCBeven, hevenAll⟩ :=
  exists_lemma14_4_caseI_evenEndpoint_sourceLargeLog_pointwise_uniform_in_S
   H hH hsrc
 obtain ⟨C1caseII, hC1caseII, hcaseIIAll⟩ :=
  exists_lemma144_caseII_odd_sameC_sourceLargeLog_uniform_moving_uniform_in_S
   H hH hsrc (show 2 ≤ (2 : ℕ) by omega)
 let C1min : ℝ := max 1 (max C1claim (max C1strict (max C1even C1caseII)))
 have hC1min : 0 < C1min := zero_lt_one.trans_le (le_max_left _ _)
 refine ⟨C1min, hC1min, ?_⟩
 intro C1 hC1
 have hparts :
   C1claim ≤ C1 ∧ C1strict ≤ C1 ∧ C1even ≤ C1 ∧ C1caseII ≤ C1 := by
  have hm : max C1claim (max C1strict (max C1even C1caseII)) ≤ C1 :=
   (le_max_right 1 _).trans (show C1min ≤ C1 from hC1)
  simpa only [max_le_iff] using hm
 obtain ⟨C145, hC145, hclaim⟩ := hclaimAll C1 hparts.1
 have hC10 : 0 ≤ C1 := hC1min.le.trans hC1
 obtain ⟨Clow, hClow, hlow⟩ :=
  claim145_odd_lowStrip_smallLog_actual_uniform_in_S H hH hC10
   hsrc.hTheta_pos hsrc.d_pos hsrc.h14_3 hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hsrc.h14_4
 let C : ℝ := max 3 (max CBstrict (max CBeven
  (max (lemma144BaseOneGlobalConstant Δ)
   (max (claim145UniformNormalizationConstant C145 d)
    (claim145UniformNormalizationConstant Clow d)))))
 have hC3 : 3 ≤ C := le_max_left _ _
 have hCstrict : max 3 CBstrict ≤ C := by
  apply max_le hC3
  exact (le_max_left CBstrict _).trans (le_max_right 3 _)
 have hCeven : max 3 CBeven ≤ C := by
  apply max_le hC3
  exact (le_max_left CBeven _).trans
   ((le_max_right CBstrict _).trans (le_max_right 3 _))
 have hCbase : lemma144BaseOneGlobalConstant Δ ≤ C := by
  exact (le_max_left (lemma144BaseOneGlobalConstant Δ) _).trans
   ((le_max_right CBeven _).trans
    ((le_max_right CBstrict _).trans (le_max_right 3 _)))
 have hCnorm : claim145UniformNormalizationConstant C145 d ≤ C := by
  exact (le_max_left (claim145UniformNormalizationConstant C145 d) _).trans
   ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
    ((le_max_right CBeven _).trans
     ((le_max_right CBstrict _).trans (le_max_right 3 _))))
 have hClowNorm : claim145UniformNormalizationConstant Clow d ≤ C := by
  exact (le_max_right (claim145UniformNormalizationConstant C145 d) _).trans
   ((le_max_right (lemma144BaseOneGlobalConstant Δ) _).trans
    ((le_max_right CBeven _).trans
     ((le_max_right CBstrict _).trans (le_max_right 3 _))))
 refine ⟨C145, Clow, C, hC145, hClow, hC3, ?_⟩
 intro S K hK hlocal
 apply lemma14_4_noDmin_allDepth_of_sourceLarge_strict_even S H
  hC145.le hsrc.d_pos hCnorm hH hsrc.hDelta_lt hCbase hK hlocal
 ·
  intro N D s hN hD hs hregime
  exact hclaim S K N D s hK hlocal hD hs hregime
 ·
  intro M D s hM hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
  exact hstrictAll S C1 C K M D s hparts.2.1 hCstrict hK hlocal hM
   hsdom hspred hs hsLower hlarge hsSigma hthreshold hglobal
 ·
  intro M D hMeven hM hsSigma hlarge hglobal
  exact hevenAll S C1 C K M D hparts.2.2.1 hCeven hK hlocal hMeven hM
   hlarge hglobal
 ·
  intro N D s hN hD hsdom hsSigma hz hside hglobal
  have hodd : Odd (N + 1) := hside.1
  have hM3 : 3 ≤ N + 1 := by
   have hmod : (N + 1) % 2 = 1 := Nat.odd_iff.mp hodd
   omega
  have hs1 : 1 < s := by
   have hs1' : (2 : ℝ) - 1 < s := by
    simpa [KappaOneModel.parityDomain, Nat.odd_iff.mp hodd] using hsdom
   norm_num at hs1' ⊢
   exact hs1'
  by_cases hlarge : C1 * K ^ Θ < log (D : ℝ)
  ·
   apply caseII_sameCAt_to_literal_moving_uniform S H
   exact hcaseIIAll S C1 C K (N + 1) D s hparts.2.2.2 hC3 hK hD
    hlocal hlarge hodd hM3 hs1 hside.2 (by simpa using hglobal)
  ·
   have hsmall : log (D : ℝ) ≤ C1 * K ^ Θ := le_of_not_gt hlarge
   by_cases hs2 : 2 ≤ s
   ·
    exact actualClaim145_to_moving_at_common_constant S H hC145.le
     hsrc.d_pos hCnorm hH hD hsdom
     (hclaim S K (N + 1) D s hK hlocal hD hs2 (Or.inl hsmall))
   ·
    exact actualClaim145_to_moving_at_common_constant S H hClow
     hsrc.d_pos hClowNorm hH hD hsdom
     (hlow S K (N + 1) D s hK hodd hlocal hD hs1
      (le_of_not_ge hs2) hsmall)
end
section
variable [hCutoffGeometry : H2SieveMovingCutoffGeometry]
variable [hRatio : H2SieveReverseRatioBound]
variable [hPrimeSum : H2SievePrimeSumBound]
variable [hHighCoordinate : H2SieveLargeCoordinateBound]
variable [hOddStrip : H2SieveOddLowStripBound]
variable [hEndpoint : H2SieveEndpointRangeBound]
include hCutoffGeometry hRatio hPrimeSum hHighCoordinate hOddStrip hEndpoint
theorem exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
  (H : Section13HatLayers) {d Δ Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
  ∃ C1min : ℝ, 0 < C1min ∧
   ∀ C1 : ℝ, C1min ≤ C1 →
    ∃ C145 Clow C : ℝ,
     0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
     ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      ∀ N : ℕ, 1 ≤ N →
       Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 := by
 have hclaim : Claim145SourceCompleteUniformInS H d Δ Θ := by
  simpa only [Claim145SourceCompleteUniformInS] using
   (exists_claim145_source_complete_uniform_in_S H hsrc.toGeneric
    hsrc.hDelta_pos hsrc.hDelta_lt hsrc.h14_1 hH)
 exact exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S
  H hH hsrc hclaim
theorem exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source
  (H : Section13HatLayers) {d Δ Θ : ℝ}
  (hH : Section13HatSourceContract H)
  (hsrc : SuzukiClaim145SourceParameters d Δ Θ) :
  ∃ C1min : ℝ, 0 < C1min ∧
   ∀ C1 : ℝ, C1min ≤ C1 →
    ∃ C145 Clow C : ℝ,
     0 < C145 ∧ 0 ≤ Clow ∧ 3 ≤ C ∧
     ∀ (S : BoundingSieve) (K : ℝ),
      2 ≤ K → HasDimensionOneLocalProductBound S K →
      ∀ N : ℕ, 1 ≤ N →
       Lemma144MovingDomainNatCeilAt S H C K d Δ N 2 :=
 exists_lemma14_4_literal_allDepth_with_lowStrip_extension_uniform_in_S_of_source
  H hH hsrc
end
end
end

end MathlibNt.SieveTheory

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
noncomputable def layers : ℕ → ℝ → ℝ := Nat.rec (fun _=>0) (fun m f x=>if m=0 then (3-min x 3)/x else
    let a: ℝ:=(m:ℝ)+3
    x⁻¹*∫ t in min (max x (2+(((m+1)%2:ℕ):ℝ))) a..a,f (t-1))
noncomputable def J (n : ℕ) (s : ℝ) := ∑ i∈Icc 1 n with i%2=n%2, layers i s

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

private theorem layer_eq (n : ℕ) : ∀ s : ℝ, layers n s = suzukiLayer 1 2 n s := by
  induction n with
  | zero => intro s; rfl
  | succ k ih =>
    cases k with
    | zero =>
      intro s
      rw [suzukiLayer_one]
      norm_num [layers,baseLower,dPowDensity,intervalIntegral.integral_const,div_eq_mul_inv,mul_comm]
    | succ n =>
      intro s
      change s⁻¹*(∫ t in min (max s (2+(((n+2)%2:ℕ):ℝ))) (((n+1:ℕ):ℝ)+3)..(((n+1:ℕ):ℝ)+3),
          layers (n+1) (t-1)) = _
      rw [suzukiLayer_succ_succ]
      simp only [recursionLower,sourceEpsilon,dPowDensity,sub_self,Real.rpow_zero,Real.rpow_one,
        one_mul,mul_one,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rw [show (n:ℝ)+1+3 = 2+((n:ℝ)+2) by ring]
      apply congrArg (s⁻¹ * ·)
      exact intervalIntegral.integral_congr (fun t _ => ih (t-1))

theorem layer_sum_eq (n : ℕ) (s : ℝ) : J n s = finiteSourceLayer 1 2 n s := by
  simp only [J,finiteSourceLayer,Finset.sum_filter]
  exact Finset.sum_congr rfl (fun i _ => by rw [layer_eq])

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

end H2SieveDepth

theorem OMA.sieveParameterRange {d Δ : ℝ} (hΔ : 0<Δ) (hΔ1 : Δ<1)
    (hd : 7/(1-Δ)<d) : ∃ Θ>0, 2/d<1/Θ ∧ 2/Θ+3/d<1-Δ := by
  have hDen : 0 < 1-Δ := by linarith
  have hd0 : 0<d := (div_pos (by norm_num) hDen).trans hd
  have h7 : 7/d<1-Δ := by
    apply (div_lt_iff₀ hd0).2
    simpa [mul_comm] using (div_lt_iff₀ hDen).1 hd
  let a := 2/d
  let b := ((1-Δ)-3/d)/2
  have hab : a<b := by
    dsimp [a,b]
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).2
    linarith only [h7, show (2/d)*2+3/d=7/d by ring]
  let t := (a+b)/2
  have hat : a<t := by dsimp [t]; linarith
  have htb : t<b := by dsimp [t]; linarith
  have ht0 : 0<t := (div_pos (by norm_num) hd0).trans hat
  have hti : 1/t⁻¹ = t := by simp
  refine ⟨t⁻¹,inv_pos.mpr ht0,?_ ,?_⟩
  · rw [hti]
    exact hat
  · rw [div_eq_mul_inv,inv_inv]
    dsimp [b] at htb
    linarith

open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne

/-! The upper-coordinate range follows by applying the endpoint bound at an admissible parameter. -/
theorem OMA.sieveHighCoordinateFromEndpoint
    (endpoint : ∀ (H : Section13HatLayers) {d Δ Θ : ℝ},
      Claim145SourceParameterPacket 1 Δ d Θ →
      0<Δ → Δ<1 → 7/(1-Δ)<d → Section13HatSourceContract H →
      ∃ a B : ℝ, 0<a ∧ 0<B ∧ ∀ A≥a, ∃ C>0,
        ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
          2≤K → HasDimensionOneLocalProductBound S K → 2≤D → 2≤ s →
          (Real.log (D:ℝ)≤A*K^Θ ∨ sourceSigma (D:ℝ) d≤ s) →
          ActualClaim145BoundAt S H N D d Δ K s C)
    (H : Section13HatLayers) {d Δ Θ : ℝ} (hΔ : 0<Δ) (hΔ1 : Δ<1)
    (hd : 7/(1-Δ)<d) (hH : Section13HatSourceContract H) :
    ∃ a C : ℝ, 0<a ∧ 0<C ∧ ∀ S : BoundingSieve, Claim145CaseBClosed S H d Δ Θ a C := by
  obtain ⟨θ,hθ,ha,hb⟩ := OMA.sieveParameterRange hΔ hΔ1 hd
  have hd0 : 0<d := (div_pos (by norm_num) (by linarith : 0<1-Δ)).trans hd
  obtain ⟨A,_,_,_,hEndpoint⟩ := endpoint H ⟨le_rfl,hΔ.le,hd0,hθ,ha,hb⟩ hΔ hΔ1 hd hH
  obtain ⟨C,hC,hBound⟩ := hEndpoint A le_rfl
  refine ⟨1,C,zero_lt_one,hC,?_⟩
  intro S C1 K N D s _ hK hdV hD hs _ hsLarge
  exact hBound S K N D s hK hdV hD hs (.inr hsLarge)

open H2SieveDepth
open Filter Finset Real Set
open MathlibNt.SieveTheory MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open scoped BigOperators Classical Interval Topology

private theorem endpoint_from_ingredients
    (hB : ∀ F, R F → B F)
    (H : Section13HatLayers) {d Δ θ : ℝ} (hParams : Claim145SourceParameterPacket 1 Δ d θ)
    (hΔ : 0<Δ) (hΔ1 : Δ<1) (hd : 7/(1-Δ)<d) (hH : Section13HatSourceContract H) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ A : ℝ, a≤A → ∃ C>0,
      ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
        2 ≤ K → HasDimensionOneLocalProductBound S K → 2 ≤ D → 2 ≤ s →
        (log (D : ℝ) ≤ A*K^θ ∨ sourceSigma (D : ℝ) d ≤ s) → ActualClaim145BoundAt S H N D d Δ K s C := by
  obtain ⟨a,ha,hA⟩ := hB (signField H) (from_contract H hH) d Δ θ hΔ hΔ1 hd
    hParams.theta_pos hParams.equation14_3 hParams.equation14_4
  refine ⟨a,1,ha,zero_lt_one,?_⟩
  intro A hAa
  obtain ⟨C,hC,h⟩ := hA A hAa
  refine ⟨C,hC,?_⟩
  intro S K N D s hK hdim hD hs hDom
  exact (endpoint_iff S H N D d Δ K s C).mpr (h S K hK ((dim_iff S K).mpr hdim) N D s hD
    (by linarith) (.inl hs) (hDom.elim .inl (fun h => .inr ⟨hs,h⟩)))

private theorem odd_strip_from_ingredients
    (hB : ∀ F, R F → B F)
    (H : Section13HatLayers) {d Δ A θ : ℝ} (hH : Section13HatSourceContract H)
    (hA : 0≤A) (hθ : 0<θ) (hd : 0<d) (h14 : 2/d<1/θ)
    (hΔ : 0<Δ) (hΔ1 : Δ<1) (hd' : 7/(1-Δ)<d) (hθ' : 2/θ+3/d<1-Δ) :
    ∃ C≥(0:ℝ), ∀ (S : BoundingSieve) (K : ℝ) (N D : ℕ) (s : ℝ),
      2≤K → Odd N → HasDimensionOneLocalProductBound S K → 2≤D → 1<s → s≤2 →
      log (D:ℝ)≤A*K^θ → ActualClaim145BoundAt S H N D d Δ K s C := by
  obtain ⟨a,ha,hA'⟩ := hB (signField H) (from_contract H hH) d Δ θ hΔ hΔ1 hd' hθ h14 hθ'
  obtain ⟨C,hC,h⟩ := hA' (max A a) (le_max_right _ _)
  refine ⟨C,hC.le,?_⟩
  intro S K N D s hK hOdd hdim hD hs _ hSmall
  have hlog : log (D : ℝ) ≤ max A a*K^θ := hSmall.trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  exact (endpoint_iff S H N D d Δ K s C).mpr
    (h S K hK ((dim_iff S K).mpr hdim) N D s hD hs (.inr hOdd) (.inl hlog))

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1.H3 := by
  change (∀ F, R F → G F ∧ B F ∧ A F) → ∀ F,R F→∃ C≥3,∀ S K,2≤K→dim S K→∀ (N D : ℕ) s,1≤N→2≤D→2≤ s→s≤σ D 12→2≤z D s→
  T S N D (z D s)≤V S (z D s)*(J N s+C*exp (sqrt K)*(U D 12 s)^s*s*F (decide (Odd N)) s*(log D)^(-(1/3:ℝ)))
  intro h
  have hB : ∀ F, R F → B F := fun F hR => (h F hR).2.1
  have hEndpoint := endpoint_from_ingredients hB
  letI : H2SieveMovingCutoffGeometry := ⟨by
    intro H d Δ hH hd hΔ hΔ1
    exact (geometry_iff H hH).mpr (h (signField H) (from_contract H hH)).1 d Δ hd hΔ hΔ1⟩
  letI : H2SieveReverseRatioBound := ⟨by
    intro H hH
    exact (ratio_iff H).mpr (h (signField H) (from_contract H hH)).2.2⟩
  letI : H2SieveEndpointRangeBound := ⟨by
    intro H Δ₀ Δ d θ hp hΔ hΔ1 hd hH
    have hp' : Claim145SourceParameterPacket 1 Δ d θ := ⟨le_rfl,hp.delta_nonneg,hp.d_pos,hp.theta_pos,
      hp.equation14_3,by linarith [hp.equation14_4,hp.delta0_le_one]⟩
    exact hEndpoint H hp' hΔ hΔ1 hd hH⟩
  letI : H2SieveLargeCoordinateBound := ⟨by
    intro H d Δ θ hΔ hΔ1 hd hθ hH
    exact OMA.sieveHighCoordinateFromEndpoint hEndpoint H hΔ hΔ1 hd hH⟩
  letI : H2SieveOddLowStripBound := ⟨by
    intro H d Δ A θ hH hA hθ hd h14 hΔ hΔ1 hd' hθ'
    exact odd_strip_from_ingredients hB H hH hA hθ hd h14 hΔ hΔ1 hd' hθ'⟩
  letI : H2SievePrimeSumBound := ⟨by
    intro S D z v w s τ σ K f hD hz2 hv2 hw2 hwv hvz hz hv hw hFcont hF0 hFt hK hLocal
    exact OMA.sievePrimeSum hD hz2 hv2 hw2 hwv hvz hz hv hw hFcont hF0 hFt hK hLocal⟩
  intro F hF
  let H : Section13HatLayers := ⟨2,F true,F false⟩
  have hp : SuzukiClaim145SourceParameters 12 (1/3) 5 := by constructor <;> norm_num
  obtain ⟨a,ha,hA⟩ := MathlibNt.SieveTheory.exists_lemma14_4_movingRange_rounded_allDepth_uniform_in_S_of_source H (to_contract F hF) hp
  obtain ⟨_,_,C,_,_,hC,hDepth⟩ := hA a le_rfl
  refine ⟨C,hC,?_⟩
  intro S K hK hDim N D s hN hD hs hSigma hz
  have hpar : s∈KappaOneModel.parityDomain 2 N := by
    unfold KappaOneModel.parityDomain
    split_ifs <;> simp only [Set.mem_Ioi, Set.mem_Ici] <;> linarith
  have hh := hDepth S K hK ((dim_iff S K).mp hDim) N hN D hD hD s hpar hSigma hz
  rw [envelope_eq] at hh
  by_cases ho : Odd N
  · simpa only [actual_eq,layer_sum_eq,H,rebuild_field,volume_eq,z,mul_assoc,
      decide_eq_true ho] using hh
  · simpa only [actual_eq,layer_sum_eq,H,rebuild_field,volume_eq,z,mul_assoc,
      decide_eq_false ho] using hh
