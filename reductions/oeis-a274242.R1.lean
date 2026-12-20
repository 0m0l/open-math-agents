import OMAStatements.S_oeis_a274242
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

-- Reduction oeis-a274242.R1
-- Credit: @Qwert-ly
-- Source: https://oeis.org/A274242 (Benoit Cloitre)
-- Statement formalization: @Alienchisel
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a054639.R1.lean (via LTS Wiki)
-- The counting inversion proof is adapted from nthAsymptoticOfCounting, credit @perturbedmuffin.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a331784.R1.lean (via LTS Wiki)
-- The one-based shift also follows the approach of inverse_asymptotic.

/-!
This reduction replaces enumeration by local factorization witnesses and a counting asymptotic.
Both hypotheses remain open. No arithmetic or analytic conjecture is proved here.
The auxiliary inversion theorem applies to arbitrary natural logarithmic powers.
-/

namespace OMA.R_oeis_a274242_R1

open Filter Asymptotics
open OMA.S_oeis_a274242
open scoped Topology Classical

/-- Arbitrarily large eligible endpoints separated by 2r, with an excluded factor at each interior point. -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧
    HasOnlyGreaterTwinPrimeFactors a ∧ HasOnlyGreaterTwinPrimeFactors (a + 2 * r) ∧
    ∀ j : ℕ, 0 < j → j < 2 * r →
      ∃ p ∈ (a + j).primeFactors, ¬ (p - 2).Prime

/-- The number of eligible integers strictly below x has this asymptotic. -/
def H2 : Prop := ∃ C : ℝ, 0 < C ∧ C < 5 / 2 ∧
  (fun x : ℕ => (Nat.count HasOnlyGreaterTwinPrimeFactors x : ℝ)) ~[atTop]
    (fun x => C * (x : ℝ) / Real.log (x : ℝ) ^ 2)

lemma next_nth_of_gap {P : ℕ → Prop} (hinf : {n | P n}.Infinite)
    {a b : ℕ} (ha : P a) (hb : P b) (hab : a < b)
    (hgap : ∀ t, a < t → t < b → ¬ P t) :
    Nat.nth P (Nat.count P a + 1) = b := by
  classical
  have hleft : Nat.nth P (Nat.count P a) = a := Nat.nth_count ha
  have hgt : a < Nat.nth P (Nat.count P a + 1) := by
    calc
      a = Nat.nth P (Nat.count P a) := hleft.symm
      _ < Nat.nth P (Nat.count P a + 1) := Nat.nth_strictMono hinf (Nat.lt_succ_self _)
  apply le_antisymm
  · by_contra h
    have hlt : b < Nat.nth P (Nat.count P a + 1) := by omega
    have := Nat.le_nth_of_lt_nth_succ hlt hb
    rw [hleft] at this
    omega
  · by_contra h
    have hlt : Nat.nth P (Nat.count P a + 1) < b := by omega
    exact hgap _ hgt hlt (Nat.nth_mem_of_infinite hinf _)

lemma infinite_gaps_of_intervals
    (h : ∀ r : ℕ, 1 ≤ r → ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧
      HasOnlyGreaterTwinPrimeFactors a ∧ HasOnlyGreaterTwinPrimeFactors (a + 2 * r) ∧
      ∀ j : ℕ, 0 < j → j < 2 * r →
        ∃ p ∈ (a + j).primeFactors, ¬ (p - 2).Prime) :
    ∀ r : ℕ, 1 ≤ r →
      Set.Infinite {n : ℕ | 1 ≤ n ∧ term (n + 1) - term n = 2 * r} := by
  classical
  have hinf : {n | HasOnlyGreaterTwinPrimeFactors n}.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro B
    obtain ⟨a, ha, hp, _⟩ := h 1 (by omega) (B + 1)
    exact ⟨a, hp, by omega⟩
  intro r hr
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨a, haN, ha, hb, hg⟩ := h r hr (Nat.nth HasOnlyGreaterTwinPrimeFactors N + 1)
  have hidx : N < Nat.count HasOnlyGreaterTwinPrimeFactors a :=
    (Nat.lt_nth_iff_count_lt (p := HasOnlyGreaterTwinPrimeFactors) hinf).2
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) haN)
  have hnxt : Nat.nth HasOnlyGreaterTwinPrimeFactors
      (Nat.count HasOnlyGreaterTwinPrimeFactors a + 1) = a + 2 * r := by
    apply next_nth_of_gap hinf ha hb (by omega)
    intro t hat htb ht
    obtain ⟨p, hp, hnp⟩ := hg (t - a) (by omega) (by omega)
    have heq : a + (t - a) = t := by omega
    rw [heq] at hp
    exact hnp (ht.2 p hp)
  refine ⟨Nat.count HasOnlyGreaterTwinPrimeFactors a + 1, ?_, by omega⟩
  constructor
  · omega
  · simp only [term, Nat.add_sub_cancel]
    rw [hnxt, Nat.nth_count ha]
    omega

lemma logPow_div_tendsto_zero (k : ℕ) :
    Tendsto (fun x : ℝ => Real.log x ^ k / x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (s := 1) (by norm_num)).tendsto_div_nhds_zero
  simpa using h

theorem nthAsymptoticOfCounting {P : ℕ → Prop} [DecidablePred P] {C : ℝ} (k : ℕ) (hC : 0 < C)
    (hcount : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) ^ k / (n : ℝ))
      atTop (𝓝 C)) :
    Tendsto (fun m : ℕ => (Nat.nth P m : ℝ) / ((m : ℝ) * Real.log (m : ℝ) ^ k))
      atTop (𝓝 C⁻¹) := by
  classical
  have hlogDiv := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hinf : (Set.ofPred P).Infinite := by
    by_contra! h
    have hz' : Tendsto (fun n : ℕ => (h.toFinset.card : ℝ) * (Real.log (n : ℝ) ^ k / (n : ℝ)))
        atTop (𝓝 0) := by
      simpa using ((logPow_div_tendsto_zero k).comp hcast).const_mul (h.toFinset.card : ℝ)
    have hz : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) ^ k / (n : ℝ))
        atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hz'
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        positivity
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
        have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
        have hle : (Nat.count P n : ℝ) ≤ (h.toFinset.card : ℝ) := by
          exact_mod_cast Nat.count_le_card h n
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hle (by positivity)
    exact hC.ne' (tendsto_nhds_unique hcount hz)
  let x (m : ℕ) : ℝ := Nat.nth P m
  let u (m : ℕ) : ℝ := (m : ℝ) * Real.log (x m) ^ k / x m
  have hnth : Tendsto (Nat.nth P) atTop atTop := (Nat.nth_strictMono hinf).tendsto_atTop
  have hx : Tendsto x atTop atTop := hcast.comp hnth
  have hlogx : Tendsto (fun m : ℕ => Real.log (x m)) atTop atTop :=
    Real.tendsto_log_atTop.comp hx
  have hu : Tendsto u atTop (𝓝 C) := by
    simpa only [Function.comp_def, Nat.count_nth_of_infinite hinf, u, x] using hcount.comp hnth
  have h₁ := (hu.log hC.ne').div_atTop hlogx
  have h₂ := hlogDiv.comp hlogx
  have hratio' : Tendsto (fun m : ℕ =>
      1 + Real.log (u m) / Real.log (x m) - (k : ℝ) * (Real.log (Real.log (x m)) / Real.log (x m)))
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h₁).sub (h₂.const_mul (k : ℝ))
  have hratio : Tendsto (fun m : ℕ => Real.log (m : ℝ) / Real.log (x m)) atTop (𝓝 1) := by
    refine hratio'.congr' ?_
    filter_upwards [hcast.eventually_gt_atTop 0, hx.eventually_gt_atTop 0,
      hlogx.eventually_gt_atTop 0] with m hm hxm hmLog
    dsimp only [u]
    rw [Real.log_div (mul_pos hm (pow_pos hmLog k)).ne' hxm.ne',
      Real.log_mul hm.ne' (pow_ne_zero k hmLog.ne'), Real.log_pow]
    field_simp [hmLog.ne']
    ring
  have hmul : Tendsto (fun m : ℕ => u m * (Real.log (m : ℝ) / Real.log (x m)) ^ k)
      atTop (𝓝 C) := by simpa using hu.mul (hratio.pow k)
  refine (hmul.inv₀ hC.ne').congr' ?_
  filter_upwards [hx.eventually_gt_atTop 0, hlogx.eventually_gt_atTop 0] with m hxm hmLog
  change (u m * (Real.log (m : ℝ) / Real.log (x m)) ^ k)⁻¹ = x m / ((m : ℝ) * Real.log (m : ℝ) ^ k)
  rw [show u m * (Real.log (m : ℝ) / Real.log (x m)) ^ k = ((m : ℝ) * Real.log (m : ℝ) ^ k) / x m by
    dsimp only [u]
    rw [div_pow]
    field_simp [hxm.ne', hmLog.ne']]
  exact inv_div _ _

theorem nthEquivalentOfCounting {P : ℕ → Prop} [DecidablePred P] {C : ℝ}
    (k : ℕ) (hC : 0 < C)
    (hcount : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) ^ k / (n : ℝ))
      atTop (𝓝 C)) :
    (fun m : ℕ => (Nat.nth P m : ℝ)) ~[atTop]
      (fun m => C⁻¹ * (m : ℝ) * Real.log (m : ℝ) ^ k) := by
  have h := nthAsymptoticOfCounting k hC hcount
  have he : (fun m : ℕ => (Nat.nth P m : ℝ) / ((m : ℝ) * Real.log (m : ℝ) ^ k)) ~[atTop]
      (fun _ => C⁻¹) := (isEquivalent_const_iff_tendsto (inv_ne_zero hC.ne')).mpr h
  have hm := he.mul (IsEquivalent.refl (u := fun m : ℕ => (m : ℝ) * Real.log (m : ℝ) ^ k))
  apply (hm.congr_right (Eventually.of_forall fun m => by dsimp; ring)).congr_left
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hcast.eventually_gt_atTop 1] with m hm
  dsimp
  exact div_mul_cancel₀ _ (mul_ne_zero (by linarith) (pow_ne_zero k (Real.log_pos hm).ne'))

theorem nthOneBasedEquivalentOfCounting {P : ℕ → Prop} [DecidablePred P] {C : ℝ}
    (k : ℕ) (hC : 0 < C)
    (hcount : Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) ^ k / (n : ℝ))
      atTop (𝓝 C)) :
    (fun n : ℕ => (Nat.nth P (n - 1) : ℝ)) ~[atTop]
      (fun n => C⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ k) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsreal : (fun n : ℕ => (n : ℝ) - 1) ~[atTop] (fun n : ℕ => (n : ℝ)) :=
    (IsEquivalent.refl.sub_isLittleO (isLittleO_const_id_atTop (1 : ℝ))).comp_tendsto hcast
  have hs : (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
    apply hsreal.congr_left
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Nat.cast_sub hn, Nat.cast_one]
  have hscale := ((IsEquivalent.refl (u := fun _ : ℕ => C⁻¹)).mul hs).mul ((hs.log hcast).pow k)
  exact ((nthEquivalentOfCounting k hC hcount).comp_tendsto
    (tendsto_sub_atTop_nat 1)).trans hscale

theorem normalizedCountingOfEquivalent {P : ℕ → Prop} [DecidablePred P] {C : ℝ}
    (k : ℕ) (hC : 0 < C)
    (hcount : (fun n : ℕ => (Nat.count P n : ℝ)) ~[atTop]
      (fun n => C * (n : ℝ) / Real.log (n : ℝ) ^ k)) :
    Tendsto (fun n : ℕ => (Nat.count P n : ℝ) * Real.log (n : ℝ) ^ k / (n : ℝ))
      atTop (𝓝 C) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : ∀ᶠ n : ℕ in atTop, C * (n : ℝ) / Real.log (n : ℝ) ^ k ≠ 0 := by
    filter_upwards [hcast.eventually_gt_atTop 1] with n hn
    exact div_ne_zero (mul_ne_zero hC.ne' (by linarith)) (pow_ne_zero k (Real.log_pos hn).ne')
  have h := ((isEquivalent_iff_tendsto_one hz).mp hcount).mul_const C
  simp only [one_mul] at h
  apply h.congr'
  filter_upwards [hcast.eventually_gt_atTop 1] with n hn
  dsimp
  field_simp

theorem nthOneBasedEquivalentOfCountingEquivalent {P : ℕ → Prop} [DecidablePred P]
    {C : ℝ} (k : ℕ) (hC : 0 < C)
    (hcount : (fun n : ℕ => (Nat.count P n : ℝ)) ~[atTop]
      (fun n => C * (n : ℝ) / Real.log (n : ℝ) ^ k)) :
    (fun n : ℕ => (Nat.nth P (n - 1) : ℝ)) ~[atTop]
      (fun n => C⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ k) :=
  nthOneBasedEquivalentOfCounting k hC (normalizedCountingOfEquivalent k hC hcount)

theorem analytic_of_H2 (h : H2) :
    ∃ D : ℝ, 2 / 5 < D ∧
      (fun n : ℕ => (term n : ℝ)) ~[atTop]
        (fun n : ℕ => D * (n : ℝ) * Real.log (n : ℝ) ^ 2) := by
  classical
  obtain ⟨C, hC, hCupper, hcount⟩ := h
  refine ⟨C⁻¹, ?_, nthOneBasedEquivalentOfCountingEquivalent 2 hC hcount⟩
  rw [← one_div]
  apply (lt_div_iff₀ hC).mpr
  linarith

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a274242.main := by
  intro h1 h2
  exact ⟨infinite_gaps_of_intervals h1, analytic_of_H2 h2⟩

end OMA.R_oeis_a274242_R1
