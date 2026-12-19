import OMAReductions.R_mo_507347_R1
import Mathlib

-- Reduction mo-507347.R1.H1.R1 of step mo-507347.R1.H1
-- Credit: @adammcarter

/-!
# Splitting the small-argument step of MathOverflow 507347

Step H1 of mo-507347.R1 asks for a real-analytic continuation of the Hermite-moment series
together with its nonnegativity on [0, (1/5)^k * sqrt((2k)!)]. This reduction proves the
nonnegativity part in Lean, so the step reduces to:

* H1: existence of the analytic continuation alone (the open core of the MathOverflow
  question: the series has a finite radius of convergence).
* H2: the moment bound |E[H_(2k)(G)^(n+2)]| <= (n+1)^(k(n+2)), which is the Gaussian
  hypercontractivity inequality (Nelson; see Janson, Gaussian Hilbert Spaces, ch. 5):
  a degree-d Wiener chaos variable X satisfies ||X||_q <= (q-1)^(d/2) ||X||_2 for q >= 2,
  applied with d = 2k, q = n + 2 and ||H_(2k)(G)||_2 = 1.

From H2, a Stirling bound and a geometric series, every term of the series at
0 <= t <= (1/5)^k * sqrt((2k)!) is at most q^(n+2) in absolute value with
4 k q^2 <= 16 k^2 (4/25)^k <= 1, so the series is summable there and 1 + 2k * sum >= 0.
-/

namespace OMA.R_mo_507347_R1_H1_R1

/-- Existence of a real-analytic continuation on [0, oo) of the Hermite-moment series. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ F : ℝ → ℝ, AnalyticOnNhd ℝ F (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → Summable (fun n => OMA.S_mo_507347.term k n t) →
        F t = 1 + 2 * (k : ℝ) * ∑' n, OMA.S_mo_507347.term k n t

/-- Gaussian hypercontractivity for the normalized Hermite polynomial of degree 2k. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ,
    |∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(ProbabilityTheory.gaussianReal 0 1)| ≤
      ((n : ℝ) + 1) ^ (k * (n + 2))

lemma factorial_le_stirling (m : ℕ) :
    ((m + 1).factorial : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) * Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) *
        (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
  have h := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  have hpos : 0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  unfold Stirling.stirlingSeq at h
  rw [div_le_iff₀ hpos] at h
  calc ((m + 1).factorial : ℝ) ≤ Real.exp 1 / Real.sqrt 2 *
      (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
        exact_mod_cast h
    _ = _ := by ring

lemma nat_ineq : ∀ k : ℕ, 3 ≤ k → 16 * k ^ 2 * 4 ^ k ≤ 25 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 4 * (k + 1) ^ 2 ≤ 25 * k ^ 2 := by nlinarith
    calc 16 * (k + 1) ^ 2 * 4 ^ (k + 1) = 4 * (k + 1) ^ 2 * (16 * 4 ^ k) := by ring
      _ ≤ 25 * k ^ 2 * (16 * 4 ^ k) := Nat.mul_le_mul_right _ h1
      _ = 25 * (16 * k ^ 2 * 4 ^ k) := by ring
      _ ≤ 25 * 25 ^ k := Nat.mul_le_mul_left _ ih
      _ = 25 ^ (k + 1) := by ring

lemma term_bound (k n : ℕ) (hk : 1 ≤ k) (t T : ℝ) (ht : 0 ≤ t) (htT : t ≤ T)
    (hb : |∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(ProbabilityTheory.gaussianReal 0 1)| ≤
      ((n : ℝ) + 1) ^ (k * (n + 2))) :
    |OMA.S_mo_507347.term k n t| ≤ (Real.exp 1 ^ k * T / (k : ℝ) ^ k) ^ (n + 2) := by
  set I := ∫ x, (OMA.S_mo_507347.H (2 * k) x) ^ (n + 2) ∂(ProbabilityTheory.gaussianReal 0 1)
    with hI
  have hN : k * n + 2 * k = k * (n + 2) := by ring
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hT0 : 0 ≤ T := le_trans ht htT
  have hc : |OMA.S_mo_507347.c k n| ≤ ((n : ℝ) + 2) ^ (k * (n + 2)) := by
    unfold OMA.S_mo_507347.c
    rw [← hI, abs_mul]
    have h1 : |1 / ((n : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h2 : ((n : ℝ) + 1) ^ (k * (n + 2)) ≤ ((n : ℝ) + 2) ^ (k * (n + 2)) := by
      apply pow_le_pow_left₀ (by positivity); linarith
    calc |1 / ((n : ℝ) + 1)| * |I| ≤ 1 * |I| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ ((n : ℝ) + 2) ^ (k * (n + 2)) := by rw [one_mul]; exact le_trans hb h2
  set N := k * (n + 2) with hNdef
  have hNpos : 0 < N := by positivity
  have hNr : ((N : ℕ) : ℝ) = (k : ℝ) * ((n : ℝ) + 2) := by rw [hNdef]; push_cast; ring
  have hfac : ((N : ℝ)) ^ N / (N.factorial : ℝ) ≤ Real.exp 1 ^ N := by
    rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp (N : ℝ) (by positivity) N
  have hfpos : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  have hNNpos : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have hinv : 1 / (N.factorial : ℝ) ≤ Real.exp 1 ^ N / (N : ℝ) ^ N := by
    rw [div_le_div_iff₀ hfpos hNNpos]
    rw [div_le_iff₀ hfpos] at hfac
    linarith
  unfold OMA.S_mo_507347.term
  rw [hN]
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (pow_nonneg ht _), abs_of_pos hfpos]
  have htp : t ^ (n + 2) ≤ T ^ (n + 2) := pow_le_pow_left₀ ht htT _
  calc |OMA.S_mo_507347.c k n| * t ^ (n + 2) / (N.factorial : ℝ)
      = |OMA.S_mo_507347.c k n| * t ^ (n + 2) * (1 / (N.factorial : ℝ)) := by ring
    _ ≤ ((n : ℝ) + 2) ^ N * T ^ (n + 2) * (Real.exp 1 ^ N / (N : ℝ) ^ N) := by
        apply mul_le_mul _ hinv (by positivity) (by positivity)
        exact mul_le_mul hc htp (by positivity) (by positivity)
    _ = (Real.exp 1 ^ k * T / (k : ℝ) ^ k) ^ (n + 2) := by
        have e1 : (Real.exp 1 ^ k * T / (k : ℝ) ^ k) ^ (n + 2) =
            Real.exp 1 ^ N * T ^ (n + 2) / (k : ℝ) ^ N := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
        have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
        have hn0 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [e1, hNr, mul_pow]
        field_simp

lemma q_bound (k : ℕ) (hk : 3 ≤ k) :
    4 * (k : ℝ) * (Real.exp 1 ^ k * ((1 / 5 : ℝ) ^ k * Real.sqrt ((2 * k).factorial : ℝ)) /
      (k : ℝ) ^ k) ^ 2 ≤ 1 := by
  have hS := factorial_le_stirling (2 * k - 1)
  have hm : 2 * k - 1 + 1 = 2 * k := by omega
  rw [hm] at hS
  push_cast at hS
  set a := Real.exp 1 with ha
  set kr := (k : ℝ) with hkr
  have hk3 : (3 : ℝ) ≤ kr := by rw [hkr]; exact_mod_cast hk
  have ha0 : 0 < a := Real.exp_pos 1
  have ha1 : a < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : a / Real.sqrt 2 * Real.sqrt (2 * (2 * kr)) ≤ 4 * kr := by
    have e1 : Real.sqrt (2 * (2 * kr)) = Real.sqrt 2 * Real.sqrt (2 * kr) :=
      Real.sqrt_mul (by norm_num) _
    have h2 : 0 < Real.sqrt 2 := by positivity
    rw [e1, div_mul_eq_mul_div, mul_comm (Real.sqrt 2), ← mul_assoc, mul_div_assoc,
      div_self h2.ne', mul_one]
    set s := Real.sqrt (2 * kr) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs2 : s ^ 2 = 2 * kr := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (a * s - 4 * kr), mul_nonneg ha0.le hs0]
  have hF : ((2 * k).factorial : ℝ) ≤ 4 * kr * (2 * kr / a) ^ (2 * k) := by
    calc ((2 * k).factorial : ℝ) ≤ a / Real.sqrt 2 * Real.sqrt (2 * (2 * kr)) *
        (2 * kr / a) ^ (2 * k) := hS
      _ ≤ 4 * kr * (2 * kr / a) ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
  have hpow : (2 * kr / a) ^ (2 * k) = ((2 : ℝ) ^ k) ^ 2 * (kr ^ k) ^ 2 / (a ^ k) ^ 2 := by
    rw [mul_comm 2 k, pow_mul, div_pow, mul_pow]; ring
  have hk0 : 0 < kr := by linarith
  have hq : 4 * kr * (a ^ k * ((1 / 5 : ℝ) ^ k * Real.sqrt ((2 * k).factorial : ℝ)) /
      kr ^ k) ^ 2 = 4 * kr * (a ^ k) ^ 2 * ((1 / 5 : ℝ) ^ k) ^ 2 * ((2 * k).factorial : ℝ) /
      (kr ^ k) ^ 2 := by
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  rw [hq]
  have hnat := nat_ineq k hk
  have hnat' : (16 : ℝ) * kr ^ 2 * 4 ^ k ≤ 25 ^ k := by rw [hkr]; exact_mod_cast hnat
  have h4 : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
  have h25 : ((1 / 5 : ℝ) ^ k) ^ 2 * 25 ^ k = 1 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
  have hkk : 0 < kr ^ k := by positivity
  have hak : 0 < a ^ k := by positivity
  calc 4 * kr * (a ^ k) ^ 2 * ((1 / 5 : ℝ) ^ k) ^ 2 * ((2 * k).factorial : ℝ) / (kr ^ k) ^ 2
      ≤ 4 * kr * (a ^ k) ^ 2 * ((1 / 5 : ℝ) ^ k) ^ 2 * (4 * kr * (2 * kr / a) ^ (2 * k)) /
        (kr ^ k) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hF (by positivity)
    _ = 16 * kr ^ 2 * 4 ^ k * ((1 / 5 : ℝ) ^ k) ^ 2 := by
        rw [hpow, ← h4]; field_simp; ring
    _ ≤ 25 ^ k * ((1 / 5 : ℝ) ^ k) ^ 2 := mul_le_mul_of_nonneg_right hnat' (by positivity)
    _ = 1 := by rw [mul_comm]; exact h25

theorem main : H1 → H2 → OMA.R_mo_507347_R1.H1 := by
  intro h1 h2 k hk
  obtain ⟨F, hFan, hFeq⟩ := h1 k hk
  refine ⟨F, hFan, hFeq, ?_⟩
  intro t ht htT
  set T := (1 / 5 : ℝ) ^ k * Real.sqrt ((2 * k).factorial : ℝ) with hTdef
  set q := Real.exp 1 ^ k * T / (k : ℝ) ^ k with hqdef
  have hk1 : 1 ≤ k := by omega
  have hterm : ∀ n, |OMA.S_mo_507347.term k n t| ≤ q ^ (n + 2) :=
    fun n => term_bound k n hk1 t T ht htT (h2 k hk n)
  have hq0 : 0 ≤ q := by positivity
  have hq2 : 4 * (k : ℝ) * q ^ 2 ≤ 1 := q_bound k hk
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hqhalf : q ≤ 1 / 2 := by nlinarith
  have hq1 : q < 1 := by linarith
  have hg : Summable (fun n : ℕ => q ^ (n + 2)) := by
    simp_rw [pow_add]; exact (summable_geometric_of_lt_one hq0 hq1).mul_right _
  have hs : Summable (fun n => OMA.S_mo_507347.term k n t) :=
    hg.of_norm_bounded (fun n => by rw [Real.norm_eq_abs]; exact hterm n)
  rw [hFeq t ht hs]
  have hlow : ∑' n, (-(q ^ (n + 2))) ≤ ∑' n, OMA.S_mo_507347.term k n t :=
    hg.neg.tsum_le_tsum (fun n => (abs_le.mp (hterm n)).1) hs
  rw [tsum_neg] at hlow
  have hsum : ∑' n : ℕ, q ^ (n + 2) = q ^ 2 * (1 - q)⁻¹ := by
    simp_rw [pow_add]; rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]; ring
  rw [hsum] at hlow
  have h1q : 0 < 1 - q := by linarith
  have hfrac : 2 * (k : ℝ) * (q ^ 2 * (1 - q)⁻¹) ≤ 1 := by
    have : 2 * (k : ℝ) * q ^ 2 ≤ 1 - q := by nlinarith
    calc 2 * (k : ℝ) * (q ^ 2 * (1 - q)⁻¹) = (2 * (k : ℝ) * q ^ 2) / (1 - q) := by ring
      _ ≤ 1 := by rw [div_le_one h1q]; exact this
  have hk0 : (0 : ℝ) ≤ 2 * (k : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlow hk0]

end OMA.R_mo_507347_R1_H1_R1
