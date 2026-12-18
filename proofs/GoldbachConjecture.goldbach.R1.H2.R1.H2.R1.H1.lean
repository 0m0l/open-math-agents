import OMAReductions.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Goldbach Onion Layer 1 Outer Shell (`5001 ≤ m ≤ 5050`)
-/

lemma not_dvd_of_prime_gt_sq {q r : ℕ} (hq : q.Prime) (hr5 : 5 ≤ r) (hr2 : r ^ 2 ≤ q) : ¬ r ∣ q := by
  intro hd
  rcases hq.eq_one_or_self_of_dvd r hd with rfl | rfl
  · omega
  · nlinarith

lemma goldbach_shell_witness (m p : ℕ) (hp3 : 3 ≤ p) (hpm : p ≤ m)
    (hp : p.Prime) (hq : (2 * m - p).Prime)
    (hc_p : p = 3 ∨ Nat.Coprime p 6) (hc_q : Nat.Coprime (2 * m - p) 6) :
    ∃ p' : ℕ, 3 ≤ p' ∧ p' ≤ m ∧
      (p' = 3 ∨ Nat.Coprime p' 6) ∧ Nat.Coprime (2 * m - p') 6 ∧
      (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ p' → ¬ r ∣ p') ∧
      (∀ r : ℕ, r.Prime → 5 ≤ r → r ^ 2 ≤ 2 * m - p' → ¬ r ∣ (2 * m - p')) :=
  ⟨p, hp3, hpm, hc_p, hc_q,
    fun _ _ h5 hr2 => not_dvd_of_prime_gt_sq hp h5 hr2,
    fun _ _ h5 hr2 => not_dvd_of_prime_gt_sq hq h5 hr2⟩

set_option maxHeartbeats 2500000 in
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi
  interval_cases m
  · exact goldbach_shell_witness 5001 29 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5002 31 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5003 83 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5004 41 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5005 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5006 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5007 5 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5008 7 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5009 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5010 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5011 13 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5012 17 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5013 17 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5014 19 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5015 23 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5016 23 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5017 61 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5018 29 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5019 29 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5020 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5021 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5022 5 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5023 7 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5024 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5025 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5026 13 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5027 17 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5028 17 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5029 19 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5030 23 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5031 23 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5032 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5033 5 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5034 7 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5035 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5036 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5037 5 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5038 7 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5039 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5040 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5041 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5042 5 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5043 7 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5044 19 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5045 11 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5046 13 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5047 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5048 3 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5049 5 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
  · exact goldbach_shell_witness 5050 7 (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by decide)
