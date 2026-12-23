import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H1_R2
import Mathlib.Analysis.Complex.ExponentialBounds

-- Reduction Erdos312.erdos_312.R1.H1.R1.H1.R2.H1.R1 of step Erdos312.erdos_312.R1.H1.R1.H1.R2.H1
-- Credit: @TheBeems
-- Based on S. Korsky, https://arxiv.org/abs/2607.04157v2, Lemma 2 and Section 4.1.
-- Use weights m_p/p rather than denominator sizes. The cube cap makes x*m_p/p
-- at most one. At scale t the analytic cost is C*(1+D*x*t), so halving t
-- incurs a geometric loss for the second term and only ceil(x) constant terms.

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R2_H1_R1

open OMA.R_Erdos312_erdos_312_R1_H1_R1 (mass_add)

/-- Comparable-weight estimate. In Korsky's notation take α=t²/x and D(E)≤D*x.
The term t+t² is at most 2t. B may use fewer copies than the whole weight class.
Bounded x can be absorbed in C using the support cutoff and the weight cap. -/
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ x D : ℝ, 1 ≤ x → 1 ≤ D → ∀ A : Multiset ℕ,
    (∀ p ∈ A, Nat.Prime p ∧ (p : ℝ) < Real.exp x) →
    (∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp (3 * x) →
      ((A.toFinset.filter (fun p => p ∣ q)).card : ℝ) ≤ D * x) →
    (¬ ∃ S ≤ A, 1 - Real.exp (-x) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1) →
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ B ≤ A,
      (∀ p ∈ B, (t / 2) ^ 2 < x * ((A.count p : ℝ) * (p : ℝ)⁻¹) ∧
        x * ((A.count p : ℝ) * (p : ℝ)⁻¹) ≤ t ^ 2) →
      (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ C * (1 + D * x * t)

/-- Distinct prime divisors have product at least two to their number.
Only the linear bound is needed here, without a logarithmic saving. -/
def H2 : Prop :=
  ∃ D : ℝ, 1 ≤ D ∧ ∀ x : ℝ, 1 ≤ x → ∀ E : Finset ℕ,
    (∀ p ∈ E, Nat.Prime p) → ∀ q : ℕ, 0 < q → (q : ℝ) ≤ Real.exp (3 * x) →
      ((E.filter (fun p => p ∣ q)).card : ℝ) ≤ D * x

lemma weight_cap (x K : ℝ) (p m : ℕ) (hx : 0 < x) (hxK : x ≤ K)
    (hp : K ^ 2 < (p : ℝ)) (hm : m ^ 3 ≤ p) :
    x * ((m : ℝ) * (p : ℝ)⁻¹) ≤ 1 := by
  have hpR : 0 < (p : ℝ) := (sq_nonneg K).trans_lt hp
  have hx2 : x ^ 2 ≤ (p : ℝ) := by
    have hK : 0 ≤ K := hx.le.trans hxK
    have h := mul_nonneg (sub_nonneg.mpr hxK) (add_nonneg hK hx.le)
    nlinarith only [h, hp]
  have hm2 : m ^ 2 ≤ p := by
    cases m with
    | zero => simp
    | succ m =>
      exact (Nat.pow_le_pow_right (Nat.succ_pos m) (by decide : 2 ≤ 3)).trans hm
  have hm2R : (m : ℝ) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hm2
  have hxm : x * (m : ℝ) ≤ (p : ℝ) := by
    nlinarith only [hx2, hm2R, sq_nonneg (x - (m : ℝ))]
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ hpR).mpr (by simpa only [one_mul] using hxm)

lemma scales_cover (x : ℝ) (hx : 1 ≤ x) :
    1 ≤ (4 : ℝ) ^ ⌈x⌉₊ * (x * Real.exp (-x)) := by
  have he : Real.exp x ≤ (4 : ℝ) ^ ⌈x⌉₊ := by
    calc
      Real.exp x ≤ Real.exp ((⌈x⌉₊ : ℝ) * 1) :=
        Real.exp_le_exp.mpr (by rw [mul_one]; exact Nat.le_ceil x)
      _ = Real.exp 1 ^ ⌈x⌉₊ := by rw [Real.exp_nat_mul]
      _ ≤ (4 : ℝ) ^ ⌈x⌉₊ :=
        pow_le_pow_left₀ (Real.exp_pos 1).le
          (by linarith [Real.exp_one_lt_d9]) _
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos x)).2
  rw [one_mul]
  exact he.trans (le_mul_of_one_le_right (by positivity) hx)

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R2.H1 := by
  classical
  rintro ⟨C, hC, hband⟩ ⟨D, hD, hdiv⟩
  have hCp : 0 < C := by linarith
  have hDp : 0 < D := by linarith
  let L := C * (2 + 2 * D)
  have hL : 1 ≤ L := by
    dsimp [L]
    nlinarith
  have hLp : 0 < L := by linarith
  refine ⟨L⁻¹, by positivity, ?_⟩
  intro K hK A hA hm hmass
  let x := L⁻¹ * K
  have hKp : 0 < K := by linarith
  have hxK : x ≤ K := by
    dsimp [x]
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hLp).mpr (le_mul_of_one_le_right hKp.le hL)
  have hAx : ∀ p ∈ A, Nat.Prime p ∧ (p : ℝ) < Real.exp x :=
    fun p hp => ⟨(hA p hp).1, (hA p hp).2.2⟩
  have hx : 1 ≤ x := by
    by_contra! h
    have hzero : A = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro p hp
      have hmp : 3 ^ 3 ≤ p :=
        (Nat.pow_le_pow_left (hm p hp).1 3).trans (hm p hp).2
      have hpr : (3 : ℝ) ^ 3 ≤ (p : ℝ) := by exact_mod_cast hmp
      linarith [(hAx p hp).2, Real.exp_lt_exp.mpr h, Real.exp_one_lt_d9]
    simp [hzero] at hmass
    linarith
  have hxp : 0 < x := by linarith
  by_contra hbad
  have hd := hdiv x hx A.toFinset
    (fun p hp => (hAx p (Multiset.mem_toFinset.mp hp)).1)
  have hb := hband x D hx hD A hAx hd hbad
  have hsum : ∀ n : ℕ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      t ^ 2 ≤ (4 : ℝ) ^ n * (x * Real.exp (-x)) →
      ∀ B ≤ A, (∀ p ∈ B, x * ((A.count p : ℝ) * (p : ℝ)⁻¹) ≤ t ^ 2) →
        (B.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ C * ((n : ℝ) + 2 * D * x * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht _ hs B hB hw
      rw [pow_zero, one_mul] at hs
      have hzero : B = 0 := by
        apply Multiset.eq_zero_of_forall_notMem
        intro p hp
        have ha := Multiset.mem_of_le hB hp
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hAx p ha).1.pos
        have hi : Real.exp (-x) < (p : ℝ)⁻¹ := by
          rw [Real.exp_neg]
          simpa only [one_div] using one_div_lt_one_div_of_lt hp0 (hAx p ha).2
        have hc : (3 : ℝ) ≤ A.count p := by exact_mod_cast (hm p ha).1
        have hlo := mul_lt_mul_of_pos_left
          (hi.trans_le (le_mul_of_one_le_left (inv_pos.mpr hp0).le
            (show (1 : ℝ) ≤ A.count p by linarith))) hxp
        exact (not_lt_of_ge ((hw p hp).trans hs)) hlo
      rw [hzero]
      rw [OMA.R_Erdos312_erdos_312_R1_H1_R1.mass_zero]
      positivity
    | succ n ih =>
      intro t ht ht1 hs B hB hw
      let P := fun p : ℕ => (t / 2) ^ 2 < x * ((A.count p : ℝ) * (p : ℝ)⁻¹)
      have hhi := hb t ht ht1 (B.filter P) ((Multiset.filter_le _ _).trans hB)
        (fun p hp => ⟨(Multiset.mem_filter.mp hp).2, hw p (Multiset.mem_filter.mp hp).1⟩)
      have hs' : (t / 2) ^ 2 ≤ (4 : ℝ) ^ n * (x * Real.exp (-x)) := by
        rw [pow_succ (4 : ℝ) n] at hs
        linarith only [hs]
      have hlo := ih (t / 2) (by positivity) (by linarith) hs'
        (B.filter (fun p => ¬ P p)) ((Multiset.filter_le _ _).trans hB)
        (fun p hp => le_of_not_gt (Multiset.mem_filter.mp hp).2)
      have hh := add_le_add hhi hlo
      rw [← mass_add, Multiset.filter_add_not] at hh
      rw [Nat.cast_succ]
      exact hh.trans (le_of_eq (by ring))
  have hh := hsum ⌈x⌉₊ 1 one_pos le_rfl (by simpa using scales_cover x hx)
    A le_rfl (fun p hp => by
      rw [one_pow]
      exact weight_cap x K p (A.count p) hxp hxK (hA p hp).2.1 (hm p hp).2)
  have hn : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    linarith [Nat.ceil_lt_add_one hxp.le]
  apply (not_le_of_gt hmass)
  calc
    _ ≤ C * ((⌈x⌉₊ : ℝ) + 2 * D * x * 1) := hh
    _ ≤ C * (2 * x + 2 * D * x * 1) := mul_le_mul_of_nonneg_left (by linarith) hCp.le
    _ = L * x := by dsimp [L]; ring
    _ = K := by dsimp [x]; rw [← mul_assoc, mul_inv_cancel₀ hLp.ne', one_mul]

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R2_H1_R1
