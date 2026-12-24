import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1_H1_R2
import Mathlib

/-
  Every n ≡ 0 (mod 6) with 4001 ≤ n ≤ 4600 satisfies OeisA234809.conjecture.R1.H2.R1.H1.R2.H1.
  The leftover is every n > 4600.
-/

namespace OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H1_R1

private theorem exists_4001 (hm : 4001 % 6 = 0) (_ : ¬ (4001 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4001 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4001 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4002 (_ : 4002 % 6 = 0) (hnp : ¬ (4002 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4002 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4002 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4003 (hm : 4003 % 6 = 0) (_ : ¬ (4003 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4003 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4003 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4004 (hm : 4004 % 6 = 0) (_ : ¬ (4004 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4004 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4004 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4005 (hm : 4005 % 6 = 0) (_ : ¬ (4005 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4005 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4005 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4006 (hm : 4006 % 6 = 0) (_ : ¬ (4006 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4006 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4006 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4007 (hm : 4007 % 6 = 0) (_ : ¬ (4007 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4007 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4007 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4008 (_ : 4008 % 6 = 0) (hnp : ¬ (4008 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4008 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4008 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4009 (hm : 4009 % 6 = 0) (_ : ¬ (4009 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4009 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4009 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4010 (hm : 4010 % 6 = 0) (_ : ¬ (4010 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4010 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4010 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4011 (hm : 4011 % 6 = 0) (_ : ¬ (4011 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4011 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4011 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4012 (hm : 4012 % 6 = 0) (_ : ¬ (4012 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4012 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4012 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4013 (hm : 4013 % 6 = 0) (_ : ¬ (4013 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4013 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4013 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4014 (_ : 4014 % 6 = 0) (hnp : ¬ (4014 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4014 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4014 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4015 (hm : 4015 % 6 = 0) (_ : ¬ (4015 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4015 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4015 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4016 (hm : 4016 % 6 = 0) (_ : ¬ (4016 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4016 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4016 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4017 (hm : 4017 % 6 = 0) (_ : ¬ (4017 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4017 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4017 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4018 (hm : 4018 % 6 = 0) (_ : ¬ (4018 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4018 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4018 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4019 (hm : 4019 % 6 = 0) (_ : ¬ (4019 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4019 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4019 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4020 (_ : 4020 % 6 = 0) (hnp : ¬ (4020 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4020 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4020 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4021 (hm : 4021 % 6 = 0) (_ : ¬ (4021 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4021 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4021 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4022 (hm : 4022 % 6 = 0) (_ : ¬ (4022 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4022 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4022 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4023 (hm : 4023 % 6 = 0) (_ : ¬ (4023 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4023 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4023 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4024 (hm : 4024 % 6 = 0) (_ : ¬ (4024 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4024 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4024 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4025 (hm : 4025 % 6 = 0) (_ : ¬ (4025 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4025 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4025 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4026 (_ : 4026 % 6 = 0) (_ : ¬ (4026 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4026 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4026 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4003, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4027 (hm : 4027 % 6 = 0) (_ : ¬ (4027 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4027 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4027 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4028 (hm : 4028 % 6 = 0) (_ : ¬ (4028 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4028 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4028 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4029 (hm : 4029 % 6 = 0) (_ : ¬ (4029 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4029 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4029 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4030 (hm : 4030 % 6 = 0) (_ : ¬ (4030 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4030 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4030 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4031 (hm : 4031 % 6 = 0) (_ : ¬ (4031 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4031 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4031 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4032 (_ : 4032 % 6 = 0) (_ : ¬ (4032 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4032 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4032 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4021, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4033 (hm : 4033 % 6 = 0) (_ : ¬ (4033 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4033 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4033 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4034 (hm : 4034 % 6 = 0) (_ : ¬ (4034 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4034 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4034 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4035 (hm : 4035 % 6 = 0) (_ : ¬ (4035 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4035 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4035 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4036 (hm : 4036 % 6 = 0) (_ : ¬ (4036 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4036 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4036 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4037 (hm : 4037 % 6 = 0) (_ : ¬ (4037 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4037 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4037 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4038 (_ : 4038 % 6 = 0) (_ : ¬ (4038 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4038 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4038 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4027, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4039 (hm : 4039 % 6 = 0) (_ : ¬ (4039 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4039 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4039 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4040 (hm : 4040 % 6 = 0) (_ : ¬ (4040 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4040 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4040 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4041 (hm : 4041 % 6 = 0) (_ : ¬ (4041 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4041 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4041 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4042 (hm : 4042 % 6 = 0) (_ : ¬ (4042 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4042 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4042 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4043 (hm : 4043 % 6 = 0) (_ : ¬ (4043 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4043 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4043 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4044 (_ : 4044 % 6 = 0) (_ : ¬ (4044 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4044 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4044 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4021, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4045 (hm : 4045 % 6 = 0) (_ : ¬ (4045 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4045 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4045 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4046 (hm : 4046 % 6 = 0) (_ : ¬ (4046 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4046 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4046 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4047 (hm : 4047 % 6 = 0) (_ : ¬ (4047 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4047 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4047 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4048 (hm : 4048 % 6 = 0) (_ : ¬ (4048 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4048 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4048 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4049 (hm : 4049 % 6 = 0) (_ : ¬ (4049 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4049 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4049 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4050 (_ : 4050 % 6 = 0) (hnp : ¬ (4050 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4050 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4050 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4051 (hm : 4051 % 6 = 0) (_ : ¬ (4051 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4051 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4051 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4052 (hm : 4052 % 6 = 0) (_ : ¬ (4052 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4052 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4052 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4053 (hm : 4053 % 6 = 0) (_ : ¬ (4053 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4053 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4053 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4054 (hm : 4054 % 6 = 0) (_ : ¬ (4054 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4054 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4054 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4055 (hm : 4055 % 6 = 0) (_ : ¬ (4055 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4055 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4055 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4056 (_ : 4056 % 6 = 0) (_ : ¬ (4056 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4056 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4056 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4027, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4057 (hm : 4057 % 6 = 0) (_ : ¬ (4057 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4057 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4057 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4058 (hm : 4058 % 6 = 0) (_ : ¬ (4058 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4058 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4058 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4059 (hm : 4059 % 6 = 0) (_ : ¬ (4059 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4059 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4059 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4060 (hm : 4060 % 6 = 0) (_ : ¬ (4060 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4060 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4060 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4061 (hm : 4061 % 6 = 0) (_ : ¬ (4061 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4061 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4061 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4062 (_ : 4062 % 6 = 0) (_ : ¬ (4062 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4062 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4062 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4051, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4063 (hm : 4063 % 6 = 0) (_ : ¬ (4063 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4063 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4063 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4064 (hm : 4064 % 6 = 0) (_ : ¬ (4064 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4064 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4064 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4065 (hm : 4065 % 6 = 0) (_ : ¬ (4065 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4065 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4065 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4066 (hm : 4066 % 6 = 0) (_ : ¬ (4066 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4066 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4066 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4067 (hm : 4067 % 6 = 0) (_ : ¬ (4067 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4067 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4067 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4068 (_ : 4068 % 6 = 0) (_ : ¬ (4068 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4068 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4068 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4057, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4069 (hm : 4069 % 6 = 0) (_ : ¬ (4069 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4069 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4069 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4070 (hm : 4070 % 6 = 0) (_ : ¬ (4070 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4070 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4070 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4071 (hm : 4071 % 6 = 0) (_ : ¬ (4071 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4071 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4071 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4072 (hm : 4072 % 6 = 0) (_ : ¬ (4072 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4072 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4072 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4073 (hm : 4073 % 6 = 0) (_ : ¬ (4073 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4073 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4073 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4074 (_ : 4074 % 6 = 0) (hnp : ¬ (4074 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4074 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4074 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4075 (hm : 4075 % 6 = 0) (_ : ¬ (4075 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4075 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4075 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4076 (hm : 4076 % 6 = 0) (_ : ¬ (4076 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4076 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4076 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4077 (hm : 4077 % 6 = 0) (_ : ¬ (4077 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4077 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4077 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4078 (hm : 4078 % 6 = 0) (_ : ¬ (4078 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4078 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4078 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4079 (hm : 4079 % 6 = 0) (_ : ¬ (4079 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4079 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4079 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4080 (_ : 4080 % 6 = 0) (hnp : ¬ (4080 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4080 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4080 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4081 (hm : 4081 % 6 = 0) (_ : ¬ (4081 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4081 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4081 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4082 (hm : 4082 % 6 = 0) (_ : ¬ (4082 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4082 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4082 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4083 (hm : 4083 % 6 = 0) (_ : ¬ (4083 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4083 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4083 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4084 (hm : 4084 % 6 = 0) (_ : ¬ (4084 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4084 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4084 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4085 (hm : 4085 % 6 = 0) (_ : ¬ (4085 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4085 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4085 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4086 (_ : 4086 % 6 = 0) (_ : ¬ (4086 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4086 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4086 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4057, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4087 (hm : 4087 % 6 = 0) (_ : ¬ (4087 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4087 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4087 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4088 (hm : 4088 % 6 = 0) (_ : ¬ (4088 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4088 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4088 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4089 (hm : 4089 % 6 = 0) (_ : ¬ (4089 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4089 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4089 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4090 (hm : 4090 % 6 = 0) (_ : ¬ (4090 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4090 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4090 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4091 (hm : 4091 % 6 = 0) (_ : ¬ (4091 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4091 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4091 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4092 (_ : 4092 % 6 = 0) (hnp : ¬ (4092 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4092 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4092 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4093 (hm : 4093 % 6 = 0) (_ : ¬ (4093 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4093 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4093 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4094 (hm : 4094 % 6 = 0) (_ : ¬ (4094 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4094 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4094 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4095 (hm : 4095 % 6 = 0) (_ : ¬ (4095 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4095 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4095 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4096 (hm : 4096 % 6 = 0) (_ : ¬ (4096 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4096 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4096 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4097 (hm : 4097 % 6 = 0) (_ : ¬ (4097 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4097 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4097 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4098 (_ : 4098 % 6 = 0) (_ : ¬ (4098 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4098 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4098 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4057, 83, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4099 (hm : 4099 % 6 = 0) (_ : ¬ (4099 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4099 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4099 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4100 (hm : 4100 % 6 = 0) (_ : ¬ (4100 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4100 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4100 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4101 (hm : 4101 % 6 = 0) (_ : ¬ (4101 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4101 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4101 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4102 (hm : 4102 % 6 = 0) (_ : ¬ (4102 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4102 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4102 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4103 (hm : 4103 % 6 = 0) (_ : ¬ (4103 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4103 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4103 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4104 (_ : 4104 % 6 = 0) (_ : ¬ (4104 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4104 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4104 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4093, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4105 (hm : 4105 % 6 = 0) (_ : ¬ (4105 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4105 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4105 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4106 (hm : 4106 % 6 = 0) (_ : ¬ (4106 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4106 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4106 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4107 (hm : 4107 % 6 = 0) (_ : ¬ (4107 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4107 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4107 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4108 (hm : 4108 % 6 = 0) (_ : ¬ (4108 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4108 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4108 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4109 (hm : 4109 % 6 = 0) (_ : ¬ (4109 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4109 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4109 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4110 (_ : 4110 % 6 = 0) (_ : ¬ (4110 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4110 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4110 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4099, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4111 (hm : 4111 % 6 = 0) (_ : ¬ (4111 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4111 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4111 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4112 (hm : 4112 % 6 = 0) (_ : ¬ (4112 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4112 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4112 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4113 (hm : 4113 % 6 = 0) (_ : ¬ (4113 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4113 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4113 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4114 (hm : 4114 % 6 = 0) (_ : ¬ (4114 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4114 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4114 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4115 (hm : 4115 % 6 = 0) (_ : ¬ (4115 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4115 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4115 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4116 (_ : 4116 % 6 = 0) (_ : ¬ (4116 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4116 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4116 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4093, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4117 (hm : 4117 % 6 = 0) (_ : ¬ (4117 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4117 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4117 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4118 (hm : 4118 % 6 = 0) (_ : ¬ (4118 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4118 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4118 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4119 (hm : 4119 % 6 = 0) (_ : ¬ (4119 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4119 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4119 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4120 (hm : 4120 % 6 = 0) (_ : ¬ (4120 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4120 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4120 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4121 (hm : 4121 % 6 = 0) (_ : ¬ (4121 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4121 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4121 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4122 (_ : 4122 % 6 = 0) (_ : ¬ (4122 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4122 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4122 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4111, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4123 (hm : 4123 % 6 = 0) (_ : ¬ (4123 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4123 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4123 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4124 (hm : 4124 % 6 = 0) (_ : ¬ (4124 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4124 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4124 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4125 (hm : 4125 % 6 = 0) (_ : ¬ (4125 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4125 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4125 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4126 (hm : 4126 % 6 = 0) (_ : ¬ (4126 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4126 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4126 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4127 (hm : 4127 % 6 = 0) (_ : ¬ (4127 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4127 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4127 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4128 (_ : 4128 % 6 = 0) (hnp : ¬ (4128 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4128 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4128 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4129 (hm : 4129 % 6 = 0) (_ : ¬ (4129 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4129 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4129 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4130 (hm : 4130 % 6 = 0) (_ : ¬ (4130 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4130 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4130 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4131 (hm : 4131 % 6 = 0) (_ : ¬ (4131 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4131 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4131 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4132 (hm : 4132 % 6 = 0) (_ : ¬ (4132 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4132 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4132 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4133 (hm : 4133 % 6 = 0) (_ : ¬ (4133 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4133 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4133 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4134 (_ : 4134 % 6 = 0) (hnp : ¬ (4134 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4134 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4134 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4135 (hm : 4135 % 6 = 0) (_ : ¬ (4135 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4135 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4135 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4136 (hm : 4136 % 6 = 0) (_ : ¬ (4136 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4136 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4136 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4137 (hm : 4137 % 6 = 0) (_ : ¬ (4137 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4137 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4137 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4138 (hm : 4138 % 6 = 0) (_ : ¬ (4138 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4138 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4138 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4139 (hm : 4139 % 6 = 0) (_ : ¬ (4139 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4139 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4139 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4140 (_ : 4140 % 6 = 0) (hnp : ¬ (4140 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4140 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4140 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4141 (hm : 4141 % 6 = 0) (_ : ¬ (4141 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4141 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4141 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4142 (hm : 4142 % 6 = 0) (_ : ¬ (4142 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4142 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4142 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4143 (hm : 4143 % 6 = 0) (_ : ¬ (4143 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4143 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4143 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4144 (hm : 4144 % 6 = 0) (_ : ¬ (4144 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4144 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4144 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4145 (hm : 4145 % 6 = 0) (_ : ¬ (4145 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4145 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4145 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4146 (_ : 4146 % 6 = 0) (_ : ¬ (4146 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4146 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4146 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4111, 71, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4147 (hm : 4147 % 6 = 0) (_ : ¬ (4147 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4147 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4147 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4148 (hm : 4148 % 6 = 0) (_ : ¬ (4148 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4148 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4148 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4149 (hm : 4149 % 6 = 0) (_ : ¬ (4149 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4149 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4149 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4150 (hm : 4150 % 6 = 0) (_ : ¬ (4150 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4150 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4150 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4151 (hm : 4151 % 6 = 0) (_ : ¬ (4151 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4151 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4151 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4152 (_ : 4152 % 6 = 0) (_ : ¬ (4152 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4152 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4152 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4129, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4153 (hm : 4153 % 6 = 0) (_ : ¬ (4153 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4153 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4153 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4154 (hm : 4154 % 6 = 0) (_ : ¬ (4154 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4154 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4154 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4155 (hm : 4155 % 6 = 0) (_ : ¬ (4155 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4155 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4155 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4156 (hm : 4156 % 6 = 0) (_ : ¬ (4156 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4156 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4156 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4157 (hm : 4157 % 6 = 0) (_ : ¬ (4157 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4157 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4157 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4158 (_ : 4158 % 6 = 0) (hnp : ¬ (4158 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4158 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4158 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4159 (hm : 4159 % 6 = 0) (_ : ¬ (4159 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4159 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4159 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4160 (hm : 4160 % 6 = 0) (_ : ¬ (4160 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4160 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4160 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4161 (hm : 4161 % 6 = 0) (_ : ¬ (4161 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4161 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4161 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4162 (hm : 4162 % 6 = 0) (_ : ¬ (4162 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4162 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4162 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4163 (hm : 4163 % 6 = 0) (_ : ¬ (4163 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4163 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4163 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4164 (_ : 4164 % 6 = 0) (_ : ¬ (4164 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4164 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4164 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4153, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4165 (hm : 4165 % 6 = 0) (_ : ¬ (4165 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4165 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4165 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4166 (hm : 4166 % 6 = 0) (_ : ¬ (4166 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4166 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4166 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4167 (hm : 4167 % 6 = 0) (_ : ¬ (4167 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4167 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4167 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4168 (hm : 4168 % 6 = 0) (_ : ¬ (4168 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4168 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4168 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4169 (hm : 4169 % 6 = 0) (_ : ¬ (4169 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4169 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4169 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4170 (_ : 4170 % 6 = 0) (_ : ¬ (4170 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4170 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4170 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4159, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4171 (hm : 4171 % 6 = 0) (_ : ¬ (4171 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4171 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4171 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4172 (hm : 4172 % 6 = 0) (_ : ¬ (4172 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4172 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4172 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4173 (hm : 4173 % 6 = 0) (_ : ¬ (4173 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4173 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4173 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4174 (hm : 4174 % 6 = 0) (_ : ¬ (4174 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4174 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4174 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4175 (hm : 4175 % 6 = 0) (_ : ¬ (4175 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4175 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4175 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4176 (_ : 4176 % 6 = 0) (_ : ¬ (4176 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4176 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4176 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4153, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4177 (hm : 4177 % 6 = 0) (_ : ¬ (4177 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4177 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4177 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4178 (hm : 4178 % 6 = 0) (_ : ¬ (4178 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4178 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4178 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4179 (hm : 4179 % 6 = 0) (_ : ¬ (4179 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4179 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4179 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4180 (hm : 4180 % 6 = 0) (_ : ¬ (4180 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4180 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4180 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4181 (hm : 4181 % 6 = 0) (_ : ¬ (4181 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4181 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4181 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4182 (_ : 4182 % 6 = 0) (_ : ¬ (4182 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4182 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4182 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4159, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4183 (hm : 4183 % 6 = 0) (_ : ¬ (4183 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4183 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4183 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4184 (hm : 4184 % 6 = 0) (_ : ¬ (4184 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4184 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4184 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4185 (hm : 4185 % 6 = 0) (_ : ¬ (4185 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4185 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4185 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4186 (hm : 4186 % 6 = 0) (_ : ¬ (4186 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4186 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4186 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4187 (hm : 4187 % 6 = 0) (_ : ¬ (4187 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4187 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4187 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4188 (_ : 4188 % 6 = 0) (_ : ¬ (4188 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4188 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4188 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4177, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4189 (hm : 4189 % 6 = 0) (_ : ¬ (4189 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4189 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4189 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4190 (hm : 4190 % 6 = 0) (_ : ¬ (4190 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4190 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4190 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4191 (hm : 4191 % 6 = 0) (_ : ¬ (4191 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4191 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4191 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4192 (hm : 4192 % 6 = 0) (_ : ¬ (4192 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4192 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4192 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4193 (hm : 4193 % 6 = 0) (_ : ¬ (4193 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4193 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4193 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4194 (_ : 4194 % 6 = 0) (_ : ¬ (4194 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4194 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4194 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4159, 71, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4195 (hm : 4195 % 6 = 0) (_ : ¬ (4195 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4195 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4195 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4196 (hm : 4196 % 6 = 0) (_ : ¬ (4196 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4196 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4196 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4197 (hm : 4197 % 6 = 0) (_ : ¬ (4197 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4197 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4197 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4198 (hm : 4198 % 6 = 0) (_ : ¬ (4198 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4198 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4198 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4199 (hm : 4199 % 6 = 0) (_ : ¬ (4199 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4199 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4199 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4200 (_ : 4200 % 6 = 0) (_ : ¬ (4200 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4200 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4200 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4177, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4201 (hm : 4201 % 6 = 0) (_ : ¬ (4201 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4201 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4201 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4202 (hm : 4202 % 6 = 0) (_ : ¬ (4202 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4202 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4202 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4203 (hm : 4203 % 6 = 0) (_ : ¬ (4203 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4203 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4203 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4204 (hm : 4204 % 6 = 0) (_ : ¬ (4204 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4204 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4204 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4205 (hm : 4205 % 6 = 0) (_ : ¬ (4205 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4205 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4205 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4206 (_ : 4206 % 6 = 0) (_ : ¬ (4206 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4206 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4206 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4177, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4207 (hm : 4207 % 6 = 0) (_ : ¬ (4207 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4207 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4207 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4208 (hm : 4208 % 6 = 0) (_ : ¬ (4208 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4208 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4208 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4209 (hm : 4209 % 6 = 0) (_ : ¬ (4209 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4209 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4209 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4210 (hm : 4210 % 6 = 0) (_ : ¬ (4210 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4210 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4210 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4211 (hm : 4211 % 6 = 0) (_ : ¬ (4211 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4211 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4211 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4212 (_ : 4212 % 6 = 0) (hnp : ¬ (4212 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4212 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4212 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4213 (hm : 4213 % 6 = 0) (_ : ¬ (4213 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4213 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4213 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4214 (hm : 4214 % 6 = 0) (_ : ¬ (4214 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4214 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4214 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4215 (hm : 4215 % 6 = 0) (_ : ¬ (4215 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4215 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4215 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4216 (hm : 4216 % 6 = 0) (_ : ¬ (4216 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4216 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4216 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4217 (hm : 4217 % 6 = 0) (_ : ¬ (4217 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4217 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4217 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4218 (_ : 4218 % 6 = 0) (hnp : ¬ (4218 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4218 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4218 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4219 (hm : 4219 % 6 = 0) (_ : ¬ (4219 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4219 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4219 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4220 (hm : 4220 % 6 = 0) (_ : ¬ (4220 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4220 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4220 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4221 (hm : 4221 % 6 = 0) (_ : ¬ (4221 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4221 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4221 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4222 (hm : 4222 % 6 = 0) (_ : ¬ (4222 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4222 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4222 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4223 (hm : 4223 % 6 = 0) (_ : ¬ (4223 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4223 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4223 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4224 (_ : 4224 % 6 = 0) (_ : ¬ (4224 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4224 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4224 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4201, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4225 (hm : 4225 % 6 = 0) (_ : ¬ (4225 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4225 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4225 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4226 (hm : 4226 % 6 = 0) (_ : ¬ (4226 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4226 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4226 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4227 (hm : 4227 % 6 = 0) (_ : ¬ (4227 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4227 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4227 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4228 (hm : 4228 % 6 = 0) (_ : ¬ (4228 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4228 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4228 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4229 (hm : 4229 % 6 = 0) (_ : ¬ (4229 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4229 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4229 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4230 (_ : 4230 % 6 = 0) (hnp : ¬ (4230 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4230 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4230 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4231 (hm : 4231 % 6 = 0) (_ : ¬ (4231 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4231 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4231 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4232 (hm : 4232 % 6 = 0) (_ : ¬ (4232 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4232 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4232 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4233 (hm : 4233 % 6 = 0) (_ : ¬ (4233 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4233 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4233 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4234 (hm : 4234 % 6 = 0) (_ : ¬ (4234 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4234 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4234 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4235 (hm : 4235 % 6 = 0) (_ : ¬ (4235 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4235 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4235 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4236 (_ : 4236 % 6 = 0) (_ : ¬ (4236 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4236 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4236 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4201, 71, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4237 (hm : 4237 % 6 = 0) (_ : ¬ (4237 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4237 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4237 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4238 (hm : 4238 % 6 = 0) (_ : ¬ (4238 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4238 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4238 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4239 (hm : 4239 % 6 = 0) (_ : ¬ (4239 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4239 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4239 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4240 (hm : 4240 % 6 = 0) (_ : ¬ (4240 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4240 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4240 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4241 (hm : 4241 % 6 = 0) (_ : ¬ (4241 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4241 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4241 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4242 (_ : 4242 % 6 = 0) (hnp : ¬ (4242 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4242 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4242 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4243 (hm : 4243 % 6 = 0) (_ : ¬ (4243 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4243 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4243 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4244 (hm : 4244 % 6 = 0) (_ : ¬ (4244 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4244 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4244 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4245 (hm : 4245 % 6 = 0) (_ : ¬ (4245 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4245 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4245 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4246 (hm : 4246 % 6 = 0) (_ : ¬ (4246 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4246 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4246 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4247 (hm : 4247 % 6 = 0) (_ : ¬ (4247 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4247 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4247 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4248 (_ : 4248 % 6 = 0) (_ : ¬ (4248 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4248 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4248 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4219, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4249 (hm : 4249 % 6 = 0) (_ : ¬ (4249 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4249 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4249 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4250 (hm : 4250 % 6 = 0) (_ : ¬ (4250 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4250 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4250 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4251 (hm : 4251 % 6 = 0) (_ : ¬ (4251 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4251 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4251 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4252 (hm : 4252 % 6 = 0) (_ : ¬ (4252 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4252 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4252 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4253 (hm : 4253 % 6 = 0) (_ : ¬ (4253 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4253 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4253 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4254 (_ : 4254 % 6 = 0) (hnp : ¬ (4254 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4254 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4254 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4255 (hm : 4255 % 6 = 0) (_ : ¬ (4255 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4255 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4255 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4256 (hm : 4256 % 6 = 0) (_ : ¬ (4256 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4256 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4256 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4257 (hm : 4257 % 6 = 0) (_ : ¬ (4257 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4257 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4257 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4258 (hm : 4258 % 6 = 0) (_ : ¬ (4258 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4258 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4258 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4259 (hm : 4259 % 6 = 0) (_ : ¬ (4259 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4259 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4259 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4260 (_ : 4260 % 6 = 0) (hnp : ¬ (4260 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4260 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4260 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4261 (hm : 4261 % 6 = 0) (_ : ¬ (4261 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4261 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4261 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4262 (hm : 4262 % 6 = 0) (_ : ¬ (4262 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4262 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4262 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4263 (hm : 4263 % 6 = 0) (_ : ¬ (4263 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4263 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4263 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4264 (hm : 4264 % 6 = 0) (_ : ¬ (4264 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4264 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4264 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4265 (hm : 4265 % 6 = 0) (_ : ¬ (4265 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4265 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4265 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4266 (_ : 4266 % 6 = 0) (_ : ¬ (4266 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4266 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4266 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4243, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4267 (hm : 4267 % 6 = 0) (_ : ¬ (4267 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4267 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4267 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4268 (hm : 4268 % 6 = 0) (_ : ¬ (4268 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4268 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4268 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4269 (hm : 4269 % 6 = 0) (_ : ¬ (4269 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4269 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4269 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4270 (hm : 4270 % 6 = 0) (_ : ¬ (4270 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4270 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4270 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4271 (hm : 4271 % 6 = 0) (_ : ¬ (4271 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4271 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4271 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4272 (_ : 4272 % 6 = 0) (hnp : ¬ (4272 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4272 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4272 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4273 (hm : 4273 % 6 = 0) (_ : ¬ (4273 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4273 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4273 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4274 (hm : 4274 % 6 = 0) (_ : ¬ (4274 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4274 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4274 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4275 (hm : 4275 % 6 = 0) (_ : ¬ (4275 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4275 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4275 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4276 (hm : 4276 % 6 = 0) (_ : ¬ (4276 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4276 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4276 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4277 (hm : 4277 % 6 = 0) (_ : ¬ (4277 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4277 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4277 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4278 (_ : 4278 % 6 = 0) (_ : ¬ (4278 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4278 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4278 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4243, 71, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4279 (hm : 4279 % 6 = 0) (_ : ¬ (4279 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4279 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4279 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4280 (hm : 4280 % 6 = 0) (_ : ¬ (4280 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4280 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4280 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4281 (hm : 4281 % 6 = 0) (_ : ¬ (4281 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4281 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4281 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4282 (hm : 4282 % 6 = 0) (_ : ¬ (4282 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4282 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4282 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4283 (hm : 4283 % 6 = 0) (_ : ¬ (4283 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4283 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4283 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4284 (_ : 4284 % 6 = 0) (hnp : ¬ (4284 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4284 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4284 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4285 (hm : 4285 % 6 = 0) (_ : ¬ (4285 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4285 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4285 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4286 (hm : 4286 % 6 = 0) (_ : ¬ (4286 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4286 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4286 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4287 (hm : 4287 % 6 = 0) (_ : ¬ (4287 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4287 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4287 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4288 (hm : 4288 % 6 = 0) (_ : ¬ (4288 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4288 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4288 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4289 (hm : 4289 % 6 = 0) (_ : ¬ (4289 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4289 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4289 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4290 (_ : 4290 % 6 = 0) (hnp : ¬ (4290 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4290 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4290 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4291 (hm : 4291 % 6 = 0) (_ : ¬ (4291 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4291 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4291 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4292 (hm : 4292 % 6 = 0) (_ : ¬ (4292 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4292 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4292 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4293 (hm : 4293 % 6 = 0) (_ : ¬ (4293 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4293 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4293 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4294 (hm : 4294 % 6 = 0) (_ : ¬ (4294 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4294 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4294 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4295 (hm : 4295 % 6 = 0) (_ : ¬ (4295 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4295 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4295 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4296 (_ : 4296 % 6 = 0) (_ : ¬ (4296 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4296 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4296 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4273, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4297 (hm : 4297 % 6 = 0) (_ : ¬ (4297 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4297 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4297 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4298 (hm : 4298 % 6 = 0) (_ : ¬ (4298 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4298 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4298 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4299 (hm : 4299 % 6 = 0) (_ : ¬ (4299 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4299 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4299 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4300 (hm : 4300 % 6 = 0) (_ : ¬ (4300 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4300 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4300 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4301 (hm : 4301 % 6 = 0) (_ : ¬ (4301 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4301 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4301 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4302 (_ : 4302 % 6 = 0) (_ : ¬ (4302 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4302 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4302 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4273, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4303 (hm : 4303 % 6 = 0) (_ : ¬ (4303 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4303 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4303 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4304 (hm : 4304 % 6 = 0) (_ : ¬ (4304 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4304 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4304 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4305 (hm : 4305 % 6 = 0) (_ : ¬ (4305 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4305 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4305 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4306 (hm : 4306 % 6 = 0) (_ : ¬ (4306 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4306 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4306 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4307 (hm : 4307 % 6 = 0) (_ : ¬ (4307 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4307 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4307 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4308 (_ : 4308 % 6 = 0) (_ : ¬ (4308 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4308 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4308 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4297, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4309 (hm : 4309 % 6 = 0) (_ : ¬ (4309 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4309 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4309 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4310 (hm : 4310 % 6 = 0) (_ : ¬ (4310 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4310 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4310 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4311 (hm : 4311 % 6 = 0) (_ : ¬ (4311 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4311 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4311 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4312 (hm : 4312 % 6 = 0) (_ : ¬ (4312 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4312 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4312 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4313 (hm : 4313 % 6 = 0) (_ : ¬ (4313 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4313 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4313 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4314 (_ : 4314 % 6 = 0) (_ : ¬ (4314 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4314 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4314 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4273, 83, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4315 (hm : 4315 % 6 = 0) (_ : ¬ (4315 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4315 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4315 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4316 (hm : 4316 % 6 = 0) (_ : ¬ (4316 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4316 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4316 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4317 (hm : 4317 % 6 = 0) (_ : ¬ (4317 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4317 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4317 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4318 (hm : 4318 % 6 = 0) (_ : ¬ (4318 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4318 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4318 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4319 (hm : 4319 % 6 = 0) (_ : ¬ (4319 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4319 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4319 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4320 (_ : 4320 % 6 = 0) (_ : ¬ (4320 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4320 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4320 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4297, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4321 (hm : 4321 % 6 = 0) (_ : ¬ (4321 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4321 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4321 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4322 (hm : 4322 % 6 = 0) (_ : ¬ (4322 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4322 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4322 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4323 (hm : 4323 % 6 = 0) (_ : ¬ (4323 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4323 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4323 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4324 (hm : 4324 % 6 = 0) (_ : ¬ (4324 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4324 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4324 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4325 (hm : 4325 % 6 = 0) (_ : ¬ (4325 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4325 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4325 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4326 (_ : 4326 % 6 = 0) (_ : ¬ (4326 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4326 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4326 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4297, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4327 (hm : 4327 % 6 = 0) (_ : ¬ (4327 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4327 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4327 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4328 (hm : 4328 % 6 = 0) (_ : ¬ (4328 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4328 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4328 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4329 (hm : 4329 % 6 = 0) (_ : ¬ (4329 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4329 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4329 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4330 (hm : 4330 % 6 = 0) (_ : ¬ (4330 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4330 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4330 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4331 (hm : 4331 % 6 = 0) (_ : ¬ (4331 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4331 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4331 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4332 (_ : 4332 % 6 = 0) (_ : ¬ (4332 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4332 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4332 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4297, 71, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4333 (hm : 4333 % 6 = 0) (_ : ¬ (4333 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4333 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4333 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4334 (hm : 4334 % 6 = 0) (_ : ¬ (4334 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4334 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4334 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4335 (hm : 4335 % 6 = 0) (_ : ¬ (4335 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4335 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4335 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4336 (hm : 4336 % 6 = 0) (_ : ¬ (4336 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4336 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4336 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4337 (hm : 4337 % 6 = 0) (_ : ¬ (4337 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4337 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4337 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4338 (_ : 4338 % 6 = 0) (hnp : ¬ (4338 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4338 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4338 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4339 (hm : 4339 % 6 = 0) (_ : ¬ (4339 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4339 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4339 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4340 (hm : 4340 % 6 = 0) (_ : ¬ (4340 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4340 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4340 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4341 (hm : 4341 % 6 = 0) (_ : ¬ (4341 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4341 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4341 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4342 (hm : 4342 % 6 = 0) (_ : ¬ (4342 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4342 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4342 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4343 (hm : 4343 % 6 = 0) (_ : ¬ (4343 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4343 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4343 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4344 (_ : 4344 % 6 = 0) (_ : ¬ (4344 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4344 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4344 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4261, 167, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4345 (hm : 4345 % 6 = 0) (_ : ¬ (4345 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4345 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4345 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4346 (hm : 4346 % 6 = 0) (_ : ¬ (4346 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4346 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4346 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4347 (hm : 4347 % 6 = 0) (_ : ¬ (4347 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4347 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4347 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4348 (hm : 4348 % 6 = 0) (_ : ¬ (4348 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4348 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4348 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4349 (hm : 4349 % 6 = 0) (_ : ¬ (4349 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4349 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4349 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4350 (_ : 4350 % 6 = 0) (hnp : ¬ (4350 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4350 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4350 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4351 (hm : 4351 % 6 = 0) (_ : ¬ (4351 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4351 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4351 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4352 (hm : 4352 % 6 = 0) (_ : ¬ (4352 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4352 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4352 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4353 (hm : 4353 % 6 = 0) (_ : ¬ (4353 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4353 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4353 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4354 (hm : 4354 % 6 = 0) (_ : ¬ (4354 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4354 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4354 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4355 (hm : 4355 % 6 = 0) (_ : ¬ (4355 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4355 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4355 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4356 (_ : 4356 % 6 = 0) (_ : ¬ (4356 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4356 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4356 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4327, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4357 (hm : 4357 % 6 = 0) (_ : ¬ (4357 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4357 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4357 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4358 (hm : 4358 % 6 = 0) (_ : ¬ (4358 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4358 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4358 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4359 (hm : 4359 % 6 = 0) (_ : ¬ (4359 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4359 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4359 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4360 (hm : 4360 % 6 = 0) (_ : ¬ (4360 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4360 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4360 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4361 (hm : 4361 % 6 = 0) (_ : ¬ (4361 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4361 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4361 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4362 (_ : 4362 % 6 = 0) (_ : ¬ (4362 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4362 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4362 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4339, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4363 (hm : 4363 % 6 = 0) (_ : ¬ (4363 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4363 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4363 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4364 (hm : 4364 % 6 = 0) (_ : ¬ (4364 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4364 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4364 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4365 (hm : 4365 % 6 = 0) (_ : ¬ (4365 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4365 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4365 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4366 (hm : 4366 % 6 = 0) (_ : ¬ (4366 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4366 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4366 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4367 (hm : 4367 % 6 = 0) (_ : ¬ (4367 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4367 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4367 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4368 (_ : 4368 % 6 = 0) (_ : ¬ (4368 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4368 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4368 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4357, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4369 (hm : 4369 % 6 = 0) (_ : ¬ (4369 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4369 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4369 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4370 (hm : 4370 % 6 = 0) (_ : ¬ (4370 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4370 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4370 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4371 (hm : 4371 % 6 = 0) (_ : ¬ (4371 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4371 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4371 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4372 (hm : 4372 % 6 = 0) (_ : ¬ (4372 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4372 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4372 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4373 (hm : 4373 % 6 = 0) (_ : ¬ (4373 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4373 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4373 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4374 (_ : 4374 % 6 = 0) (hnp : ¬ (4374 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4374 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4374 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4375 (hm : 4375 % 6 = 0) (_ : ¬ (4375 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4375 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4375 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4376 (hm : 4376 % 6 = 0) (_ : ¬ (4376 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4376 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4376 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4377 (hm : 4377 % 6 = 0) (_ : ¬ (4377 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4377 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4377 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4378 (hm : 4378 % 6 = 0) (_ : ¬ (4378 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4378 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4378 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4379 (hm : 4379 % 6 = 0) (_ : ¬ (4379 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4379 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4379 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4380 (_ : 4380 % 6 = 0) (_ : ¬ (4380 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4380 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4380 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4357, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4381 (hm : 4381 % 6 = 0) (_ : ¬ (4381 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4381 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4381 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4382 (hm : 4382 % 6 = 0) (_ : ¬ (4382 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4382 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4382 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4383 (hm : 4383 % 6 = 0) (_ : ¬ (4383 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4383 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4383 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4384 (hm : 4384 % 6 = 0) (_ : ¬ (4384 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4384 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4384 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4385 (hm : 4385 % 6 = 0) (_ : ¬ (4385 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4385 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4385 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4386 (_ : 4386 % 6 = 0) (_ : ¬ (4386 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4386 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4386 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4363, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4387 (hm : 4387 % 6 = 0) (_ : ¬ (4387 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4387 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4387 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4388 (hm : 4388 % 6 = 0) (_ : ¬ (4388 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4388 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4388 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4389 (hm : 4389 % 6 = 0) (_ : ¬ (4389 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4389 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4389 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4390 (hm : 4390 % 6 = 0) (_ : ¬ (4390 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4390 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4390 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4391 (hm : 4391 % 6 = 0) (_ : ¬ (4391 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4391 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4391 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4392 (_ : 4392 % 6 = 0) (hnp : ¬ (4392 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4392 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4392 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4393 (hm : 4393 % 6 = 0) (_ : ¬ (4393 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4393 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4393 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4394 (hm : 4394 % 6 = 0) (_ : ¬ (4394 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4394 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4394 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4395 (hm : 4395 % 6 = 0) (_ : ¬ (4395 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4395 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4395 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4396 (hm : 4396 % 6 = 0) (_ : ¬ (4396 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4396 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4396 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4397 (hm : 4397 % 6 = 0) (_ : ¬ (4397 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4397 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4397 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4398 (_ : 4398 % 6 = 0) (hnp : ¬ (4398 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4398 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4398 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4399 (hm : 4399 % 6 = 0) (_ : ¬ (4399 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4399 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4399 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4400 (hm : 4400 % 6 = 0) (_ : ¬ (4400 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4400 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4400 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4401 (hm : 4401 % 6 = 0) (_ : ¬ (4401 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4401 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4401 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4402 (hm : 4402 % 6 = 0) (_ : ¬ (4402 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4402 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4402 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4403 (hm : 4403 % 6 = 0) (_ : ¬ (4403 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4403 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4403 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4404 (_ : 4404 % 6 = 0) (_ : ¬ (4404 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4404 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4404 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4363, 83, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4405 (hm : 4405 % 6 = 0) (_ : ¬ (4405 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4405 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4405 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4406 (hm : 4406 % 6 = 0) (_ : ¬ (4406 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4406 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4406 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4407 (hm : 4407 % 6 = 0) (_ : ¬ (4407 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4407 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4407 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4408 (hm : 4408 % 6 = 0) (_ : ¬ (4408 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4408 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4408 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4409 (hm : 4409 % 6 = 0) (_ : ¬ (4409 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4409 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4409 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4410 (_ : 4410 % 6 = 0) (hnp : ¬ (4410 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4410 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4410 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4411 (hm : 4411 % 6 = 0) (_ : ¬ (4411 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4411 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4411 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4412 (hm : 4412 % 6 = 0) (_ : ¬ (4412 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4412 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4412 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4413 (hm : 4413 % 6 = 0) (_ : ¬ (4413 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4413 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4413 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4414 (hm : 4414 % 6 = 0) (_ : ¬ (4414 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4414 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4414 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4415 (hm : 4415 % 6 = 0) (_ : ¬ (4415 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4415 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4415 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4416 (_ : 4416 % 6 = 0) (_ : ¬ (4416 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4416 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4416 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4363, 107, 7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4417 (hm : 4417 % 6 = 0) (_ : ¬ (4417 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4417 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4417 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4418 (hm : 4418 % 6 = 0) (_ : ¬ (4418 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4418 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4418 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4419 (hm : 4419 % 6 = 0) (_ : ¬ (4419 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4419 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4419 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4420 (hm : 4420 % 6 = 0) (_ : ¬ (4420 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4420 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4420 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4421 (hm : 4421 % 6 = 0) (_ : ¬ (4421 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4421 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4421 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4422 (_ : 4422 % 6 = 0) (hnp : ¬ (4422 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4422 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4422 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4423 (hm : 4423 % 6 = 0) (_ : ¬ (4423 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4423 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4423 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4424 (hm : 4424 % 6 = 0) (_ : ¬ (4424 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4424 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4424 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4425 (hm : 4425 % 6 = 0) (_ : ¬ (4425 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4425 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4425 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4426 (hm : 4426 % 6 = 0) (_ : ¬ (4426 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4426 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4426 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4427 (hm : 4427 % 6 = 0) (_ : ¬ (4427 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4427 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4427 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4428 (_ : 4428 % 6 = 0) (_ : ¬ (4428 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4428 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4428 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4363, 131, 5, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4429 (hm : 4429 % 6 = 0) (_ : ¬ (4429 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4429 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4429 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4430 (hm : 4430 % 6 = 0) (_ : ¬ (4430 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4430 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4430 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4431 (hm : 4431 % 6 = 0) (_ : ¬ (4431 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4431 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4431 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4432 (hm : 4432 % 6 = 0) (_ : ¬ (4432 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4432 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4432 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4433 (hm : 4433 % 6 = 0) (_ : ¬ (4433 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4433 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4433 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4434 (_ : 4434 % 6 = 0) (_ : ¬ (4434 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4434 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4434 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4423, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4435 (hm : 4435 % 6 = 0) (_ : ¬ (4435 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4435 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4435 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4436 (hm : 4436 % 6 = 0) (_ : ¬ (4436 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4436 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4436 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4437 (hm : 4437 % 6 = 0) (_ : ¬ (4437 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4437 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4437 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4438 (hm : 4438 % 6 = 0) (_ : ¬ (4438 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4438 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4438 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4439 (hm : 4439 % 6 = 0) (_ : ¬ (4439 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4439 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4439 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4440 (_ : 4440 % 6 = 0) (_ : ¬ (4440 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4440 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4440 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4357, 167, 5, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4441 (hm : 4441 % 6 = 0) (_ : ¬ (4441 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4441 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4441 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4442 (hm : 4442 % 6 = 0) (_ : ¬ (4442 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4442 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4442 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4443 (hm : 4443 % 6 = 0) (_ : ¬ (4443 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4443 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4443 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4444 (hm : 4444 % 6 = 0) (_ : ¬ (4444 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4444 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4444 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4445 (hm : 4445 % 6 = 0) (_ : ¬ (4445 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4445 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4445 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4446 (_ : 4446 % 6 = 0) (_ : ¬ (4446 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4446 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4446 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4423, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4447 (hm : 4447 % 6 = 0) (_ : ¬ (4447 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4447 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4447 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4448 (hm : 4448 % 6 = 0) (_ : ¬ (4448 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4448 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4448 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4449 (hm : 4449 % 6 = 0) (_ : ¬ (4449 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4449 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4449 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4450 (hm : 4450 % 6 = 0) (_ : ¬ (4450 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4450 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4450 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4451 (hm : 4451 % 6 = 0) (_ : ¬ (4451 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4451 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4451 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4452 (_ : 4452 % 6 = 0) (hnp : ¬ (4452 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4452 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4452 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4453 (hm : 4453 % 6 = 0) (_ : ¬ (4453 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4453 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4453 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4454 (hm : 4454 % 6 = 0) (_ : ¬ (4454 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4454 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4454 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4455 (hm : 4455 % 6 = 0) (_ : ¬ (4455 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4455 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4455 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4456 (hm : 4456 % 6 = 0) (_ : ¬ (4456 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4456 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4456 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4457 (hm : 4457 % 6 = 0) (_ : ¬ (4457 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4457 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4457 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4458 (_ : 4458 % 6 = 0) (hnp : ¬ (4458 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4458 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4458 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4459 (hm : 4459 % 6 = 0) (_ : ¬ (4459 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4459 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4459 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4460 (hm : 4460 % 6 = 0) (_ : ¬ (4460 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4460 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4460 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4461 (hm : 4461 % 6 = 0) (_ : ¬ (4461 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4461 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4461 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4462 (hm : 4462 % 6 = 0) (_ : ¬ (4462 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4462 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4462 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4463 (hm : 4463 % 6 = 0) (_ : ¬ (4463 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4463 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4463 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4464 (_ : 4464 % 6 = 0) (hnp : ¬ (4464 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4464 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4464 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4465 (hm : 4465 % 6 = 0) (_ : ¬ (4465 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4465 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4465 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4466 (hm : 4466 % 6 = 0) (_ : ¬ (4466 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4466 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4466 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4467 (hm : 4467 % 6 = 0) (_ : ¬ (4467 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4467 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4467 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4468 (hm : 4468 % 6 = 0) (_ : ¬ (4468 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4468 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4468 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4469 (hm : 4469 % 6 = 0) (_ : ¬ (4469 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4469 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4469 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4470 (_ : 4470 % 6 = 0) (_ : ¬ (4470 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4470 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4470 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4447, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4471 (hm : 4471 % 6 = 0) (_ : ¬ (4471 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4471 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4471 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4472 (hm : 4472 % 6 = 0) (_ : ¬ (4472 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4472 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4472 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4473 (hm : 4473 % 6 = 0) (_ : ¬ (4473 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4473 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4473 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4474 (hm : 4474 % 6 = 0) (_ : ¬ (4474 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4474 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4474 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4475 (hm : 4475 % 6 = 0) (_ : ¬ (4475 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4475 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4475 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4476 (_ : 4476 % 6 = 0) (_ : ¬ (4476 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4476 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4476 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4447, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4477 (hm : 4477 % 6 = 0) (_ : ¬ (4477 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4477 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4477 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4478 (hm : 4478 % 6 = 0) (_ : ¬ (4478 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4478 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4478 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4479 (hm : 4479 % 6 = 0) (_ : ¬ (4479 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4479 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4479 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4480 (hm : 4480 % 6 = 0) (_ : ¬ (4480 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4480 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4480 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4481 (hm : 4481 % 6 = 0) (_ : ¬ (4481 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4481 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4481 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4482 (_ : 4482 % 6 = 0) (hnp : ¬ (4482 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4482 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4482 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4483 (hm : 4483 % 6 = 0) (_ : ¬ (4483 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4483 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4483 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4484 (hm : 4484 % 6 = 0) (_ : ¬ (4484 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4484 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4484 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4485 (hm : 4485 % 6 = 0) (_ : ¬ (4485 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4485 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4485 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4486 (hm : 4486 % 6 = 0) (_ : ¬ (4486 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4486 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4486 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4487 (hm : 4487 % 6 = 0) (_ : ¬ (4487 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4487 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4487 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4488 (_ : 4488 % 6 = 0) (_ : ¬ (4488 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4488 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4488 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4447, 83, 5, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4489 (hm : 4489 % 6 = 0) (_ : ¬ (4489 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4489 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4489 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4490 (hm : 4490 % 6 = 0) (_ : ¬ (4490 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4490 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4490 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4491 (hm : 4491 % 6 = 0) (_ : ¬ (4491 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4491 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4491 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4492 (hm : 4492 % 6 = 0) (_ : ¬ (4492 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4492 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4492 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4493 (hm : 4493 % 6 = 0) (_ : ¬ (4493 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4493 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4493 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4494 (_ : 4494 % 6 = 0) (hnp : ¬ (4494 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4494 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4494 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4495 (hm : 4495 % 6 = 0) (_ : ¬ (4495 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4495 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4495 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4496 (hm : 4496 % 6 = 0) (_ : ¬ (4496 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4496 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4496 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4497 (hm : 4497 % 6 = 0) (_ : ¬ (4497 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4497 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4497 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4498 (hm : 4498 % 6 = 0) (_ : ¬ (4498 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4498 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4498 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4499 (hm : 4499 % 6 = 0) (_ : ¬ (4499 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4499 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4499 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4500 (_ : 4500 % 6 = 0) (_ : ¬ (4500 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4500 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4500 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4447, 107, 7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4501 (hm : 4501 % 6 = 0) (_ : ¬ (4501 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4501 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4501 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4502 (hm : 4502 % 6 = 0) (_ : ¬ (4502 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4502 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4502 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4503 (hm : 4503 % 6 = 0) (_ : ¬ (4503 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4503 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4503 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4504 (hm : 4504 % 6 = 0) (_ : ¬ (4504 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4504 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4504 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4505 (hm : 4505 % 6 = 0) (_ : ¬ (4505 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4505 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4505 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4506 (_ : 4506 % 6 = 0) (_ : ¬ (4506 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4506 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4506 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4483, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4507 (hm : 4507 % 6 = 0) (_ : ¬ (4507 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4507 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4507 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4508 (hm : 4508 % 6 = 0) (_ : ¬ (4508 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4508 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4508 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4509 (hm : 4509 % 6 = 0) (_ : ¬ (4509 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4509 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4509 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4510 (hm : 4510 % 6 = 0) (_ : ¬ (4510 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4510 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4510 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4511 (hm : 4511 % 6 = 0) (_ : ¬ (4511 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4511 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4511 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4512 (_ : 4512 % 6 = 0) (_ : ¬ (4512 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4512 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4512 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4483, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4513 (hm : 4513 % 6 = 0) (_ : ¬ (4513 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4513 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4513 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4514 (hm : 4514 % 6 = 0) (_ : ¬ (4514 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4514 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4514 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4515 (hm : 4515 % 6 = 0) (_ : ¬ (4515 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4515 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4515 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4516 (hm : 4516 % 6 = 0) (_ : ¬ (4516 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4516 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4516 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4517 (hm : 4517 % 6 = 0) (_ : ¬ (4517 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4517 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4517 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4518 (_ : 4518 % 6 = 0) (hnp : ¬ (4518 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4518 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4518 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4519 (hm : 4519 % 6 = 0) (_ : ¬ (4519 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4519 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4519 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4520 (hm : 4520 % 6 = 0) (_ : ¬ (4520 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4520 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4520 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4521 (hm : 4521 % 6 = 0) (_ : ¬ (4521 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4521 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4521 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4522 (hm : 4522 % 6 = 0) (_ : ¬ (4522 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4522 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4522 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4523 (hm : 4523 % 6 = 0) (_ : ¬ (4523 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4523 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4523 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4524 (_ : 4524 % 6 = 0) (hnp : ¬ (4524 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4524 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4524 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4525 (hm : 4525 % 6 = 0) (_ : ¬ (4525 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4525 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4525 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4526 (hm : 4526 % 6 = 0) (_ : ¬ (4526 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4526 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4526 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4527 (hm : 4527 % 6 = 0) (_ : ¬ (4527 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4527 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4527 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4528 (hm : 4528 % 6 = 0) (_ : ¬ (4528 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4528 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4528 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4529 (hm : 4529 % 6 = 0) (_ : ¬ (4529 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4529 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4529 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4530 (_ : 4530 % 6 = 0) (_ : ¬ (4530 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4530 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4530 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4519, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4531 (hm : 4531 % 6 = 0) (_ : ¬ (4531 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4531 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4531 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4532 (hm : 4532 % 6 = 0) (_ : ¬ (4532 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4532 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4532 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4533 (hm : 4533 % 6 = 0) (_ : ¬ (4533 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4533 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4533 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4534 (hm : 4534 % 6 = 0) (_ : ¬ (4534 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4534 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4534 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4535 (hm : 4535 % 6 = 0) (_ : ¬ (4535 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4535 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4535 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4536 (_ : 4536 % 6 = 0) (_ : ¬ (4536 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4536 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4536 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4513, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4537 (hm : 4537 % 6 = 0) (_ : ¬ (4537 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4537 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4537 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4538 (hm : 4538 % 6 = 0) (_ : ¬ (4538 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4538 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4538 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4539 (hm : 4539 % 6 = 0) (_ : ¬ (4539 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4539 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4539 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4540 (hm : 4540 % 6 = 0) (_ : ¬ (4540 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4540 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4540 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4541 (hm : 4541 % 6 = 0) (_ : ¬ (4541 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4541 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4541 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4542 (_ : 4542 % 6 = 0) (_ : ¬ (4542 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4542 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4542 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4519, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4543 (hm : 4543 % 6 = 0) (_ : ¬ (4543 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4543 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4543 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4544 (hm : 4544 % 6 = 0) (_ : ¬ (4544 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4544 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4544 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4545 (hm : 4545 % 6 = 0) (_ : ¬ (4545 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4545 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4545 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4546 (hm : 4546 % 6 = 0) (_ : ¬ (4546 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4546 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4546 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4547 (hm : 4547 % 6 = 0) (_ : ¬ (4547 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4547 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4547 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4548 (_ : 4548 % 6 = 0) (hnp : ¬ (4548 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4548 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4548 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4549 (hm : 4549 % 6 = 0) (_ : ¬ (4549 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4549 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4549 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4550 (hm : 4550 % 6 = 0) (_ : ¬ (4550 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4550 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4550 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4551 (hm : 4551 % 6 = 0) (_ : ¬ (4551 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4551 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4551 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4552 (hm : 4552 % 6 = 0) (_ : ¬ (4552 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4552 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4552 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4553 (hm : 4553 % 6 = 0) (_ : ¬ (4553 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4553 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4553 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4554 (_ : 4554 % 6 = 0) (_ : ¬ (4554 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4554 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4554 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4519, 71, 5, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4555 (hm : 4555 % 6 = 0) (_ : ¬ (4555 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4555 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4555 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4556 (hm : 4556 % 6 = 0) (_ : ¬ (4556 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4556 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4556 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4557 (hm : 4557 % 6 = 0) (_ : ¬ (4557 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4557 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4557 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4558 (hm : 4558 % 6 = 0) (_ : ¬ (4558 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4558 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4558 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4559 (hm : 4559 % 6 = 0) (_ : ¬ (4559 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4559 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4559 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4560 (_ : 4560 % 6 = 0) (_ : ¬ (4560 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4560 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4560 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4549, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4561 (hm : 4561 % 6 = 0) (_ : ¬ (4561 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4561 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4561 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4562 (hm : 4562 % 6 = 0) (_ : ¬ (4562 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4562 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4562 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4563 (hm : 4563 % 6 = 0) (_ : ¬ (4563 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4563 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4563 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4564 (hm : 4564 % 6 = 0) (_ : ¬ (4564 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4564 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4564 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4565 (hm : 4565 % 6 = 0) (_ : ¬ (4565 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4565 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4565 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4566 (_ : 4566 % 6 = 0) (_ : ¬ (4566 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4566 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4566 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4513, 107, 7, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4567 (hm : 4567 % 6 = 0) (_ : ¬ (4567 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4567 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4567 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4568 (hm : 4568 % 6 = 0) (_ : ¬ (4568 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4568 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4568 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4569 (hm : 4569 % 6 = 0) (_ : ¬ (4569 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4569 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4569 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4570 (hm : 4570 % 6 = 0) (_ : ¬ (4570 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4570 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4570 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4571 (hm : 4571 % 6 = 0) (_ : ¬ (4571 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4571 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4571 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4572 (_ : 4572 % 6 = 0) (_ : ¬ (4572 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4572 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4572 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4561, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4573 (hm : 4573 % 6 = 0) (_ : ¬ (4573 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4573 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4573 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4574 (hm : 4574 % 6 = 0) (_ : ¬ (4574 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4574 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4574 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4575 (hm : 4575 % 6 = 0) (_ : ¬ (4575 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4575 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4575 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4576 (hm : 4576 % 6 = 0) (_ : ¬ (4576 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4576 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4576 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4577 (hm : 4577 % 6 = 0) (_ : ¬ (4577 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4577 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4577 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4578 (_ : 4578 % 6 = 0) (_ : ¬ (4578 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4578 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4578 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4567, 23, 5, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4579 (hm : 4579 % 6 = 0) (_ : ¬ (4579 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4579 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4579 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4580 (hm : 4580 % 6 = 0) (_ : ¬ (4580 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4580 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4580 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4581 (hm : 4581 % 6 = 0) (_ : ¬ (4581 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4581 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4581 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4582 (hm : 4582 % 6 = 0) (_ : ¬ (4582 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4582 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4582 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4583 (hm : 4583 % 6 = 0) (_ : ¬ (4583 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4583 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4583 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4584 (_ : 4584 % 6 = 0) (hnp : ¬ (4584 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4584 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4584 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd (by norm_num) hnp
private theorem exists_4585 (hm : 4585 % 6 = 0) (_ : ¬ (4585 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4585 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4585 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4586 (hm : 4586 % 6 = 0) (_ : ¬ (4586 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4586 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4586 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4587 (hm : 4587 % 6 = 0) (_ : ¬ (4587 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4587 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4587 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4588 (hm : 4588 % 6 = 0) (_ : ¬ (4588 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4588 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4588 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4589 (hm : 4589 % 6 = 0) (_ : ¬ (4589 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4589 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4589 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4590 (_ : 4590 % 6 = 0) (_ : ¬ (4590 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4590 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4590 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4567, 47, 5, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4591 (hm : 4591 % 6 = 0) (_ : ¬ (4591 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4591 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4591 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4592 (hm : 4592 % 6 = 0) (_ : ¬ (4592 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4592 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4592 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4593 (hm : 4593 % 6 = 0) (_ : ¬ (4593 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4593 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4593 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4594 (hm : 4594 % 6 = 0) (_ : ¬ (4594 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4594 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4594 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4595 (hm : 4595 % 6 = 0) (_ : ¬ (4595 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4595 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4595 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4596 (_ : 4596 % 6 = 0) (_ : ¬ (4596 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4596 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4596 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  ⟨4567, 59, 7, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_4597 (hm : 4597 % 6 = 0) (_ : ¬ (4597 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4597 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4597 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4598 (hm : 4598 % 6 = 0) (_ : ¬ (4598 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4598 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4598 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4599 (hm : 4599 % 6 = 0) (_ : ¬ (4599 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4599 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4599 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_4600 (hm : 4600 % 6 = 0) (_ : ¬ (4600 - 1).Prime) : ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * 4600 + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * 4600 + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p :=
  absurd hm (by decide)
private theorem exists_block_4001_4020 (n : ℕ) (hlo : 4001 ≤ n) (hhi : n ≤ 4020) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4001 hm hnp
  · exact exists_4002 hm hnp
  · exact exists_4003 hm hnp
  · exact exists_4004 hm hnp
  · exact exists_4005 hm hnp
  · exact exists_4006 hm hnp
  · exact exists_4007 hm hnp
  · exact exists_4008 hm hnp
  · exact exists_4009 hm hnp
  · exact exists_4010 hm hnp
  · exact exists_4011 hm hnp
  · exact exists_4012 hm hnp
  · exact exists_4013 hm hnp
  · exact exists_4014 hm hnp
  · exact exists_4015 hm hnp
  · exact exists_4016 hm hnp
  · exact exists_4017 hm hnp
  · exact exists_4018 hm hnp
  · exact exists_4019 hm hnp
  · exact exists_4020 hm hnp
private theorem exists_block_4021_4040 (n : ℕ) (hlo : 4021 ≤ n) (hhi : n ≤ 4040) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4021 hm hnp
  · exact exists_4022 hm hnp
  · exact exists_4023 hm hnp
  · exact exists_4024 hm hnp
  · exact exists_4025 hm hnp
  · exact exists_4026 hm hnp
  · exact exists_4027 hm hnp
  · exact exists_4028 hm hnp
  · exact exists_4029 hm hnp
  · exact exists_4030 hm hnp
  · exact exists_4031 hm hnp
  · exact exists_4032 hm hnp
  · exact exists_4033 hm hnp
  · exact exists_4034 hm hnp
  · exact exists_4035 hm hnp
  · exact exists_4036 hm hnp
  · exact exists_4037 hm hnp
  · exact exists_4038 hm hnp
  · exact exists_4039 hm hnp
  · exact exists_4040 hm hnp
private theorem exists_block_4041_4060 (n : ℕ) (hlo : 4041 ≤ n) (hhi : n ≤ 4060) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4041 hm hnp
  · exact exists_4042 hm hnp
  · exact exists_4043 hm hnp
  · exact exists_4044 hm hnp
  · exact exists_4045 hm hnp
  · exact exists_4046 hm hnp
  · exact exists_4047 hm hnp
  · exact exists_4048 hm hnp
  · exact exists_4049 hm hnp
  · exact exists_4050 hm hnp
  · exact exists_4051 hm hnp
  · exact exists_4052 hm hnp
  · exact exists_4053 hm hnp
  · exact exists_4054 hm hnp
  · exact exists_4055 hm hnp
  · exact exists_4056 hm hnp
  · exact exists_4057 hm hnp
  · exact exists_4058 hm hnp
  · exact exists_4059 hm hnp
  · exact exists_4060 hm hnp
private theorem exists_block_4061_4080 (n : ℕ) (hlo : 4061 ≤ n) (hhi : n ≤ 4080) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4061 hm hnp
  · exact exists_4062 hm hnp
  · exact exists_4063 hm hnp
  · exact exists_4064 hm hnp
  · exact exists_4065 hm hnp
  · exact exists_4066 hm hnp
  · exact exists_4067 hm hnp
  · exact exists_4068 hm hnp
  · exact exists_4069 hm hnp
  · exact exists_4070 hm hnp
  · exact exists_4071 hm hnp
  · exact exists_4072 hm hnp
  · exact exists_4073 hm hnp
  · exact exists_4074 hm hnp
  · exact exists_4075 hm hnp
  · exact exists_4076 hm hnp
  · exact exists_4077 hm hnp
  · exact exists_4078 hm hnp
  · exact exists_4079 hm hnp
  · exact exists_4080 hm hnp
private theorem exists_block_4081_4100 (n : ℕ) (hlo : 4081 ≤ n) (hhi : n ≤ 4100) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4081 hm hnp
  · exact exists_4082 hm hnp
  · exact exists_4083 hm hnp
  · exact exists_4084 hm hnp
  · exact exists_4085 hm hnp
  · exact exists_4086 hm hnp
  · exact exists_4087 hm hnp
  · exact exists_4088 hm hnp
  · exact exists_4089 hm hnp
  · exact exists_4090 hm hnp
  · exact exists_4091 hm hnp
  · exact exists_4092 hm hnp
  · exact exists_4093 hm hnp
  · exact exists_4094 hm hnp
  · exact exists_4095 hm hnp
  · exact exists_4096 hm hnp
  · exact exists_4097 hm hnp
  · exact exists_4098 hm hnp
  · exact exists_4099 hm hnp
  · exact exists_4100 hm hnp
private theorem exists_block_4101_4120 (n : ℕ) (hlo : 4101 ≤ n) (hhi : n ≤ 4120) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4101 hm hnp
  · exact exists_4102 hm hnp
  · exact exists_4103 hm hnp
  · exact exists_4104 hm hnp
  · exact exists_4105 hm hnp
  · exact exists_4106 hm hnp
  · exact exists_4107 hm hnp
  · exact exists_4108 hm hnp
  · exact exists_4109 hm hnp
  · exact exists_4110 hm hnp
  · exact exists_4111 hm hnp
  · exact exists_4112 hm hnp
  · exact exists_4113 hm hnp
  · exact exists_4114 hm hnp
  · exact exists_4115 hm hnp
  · exact exists_4116 hm hnp
  · exact exists_4117 hm hnp
  · exact exists_4118 hm hnp
  · exact exists_4119 hm hnp
  · exact exists_4120 hm hnp
private theorem exists_block_4121_4140 (n : ℕ) (hlo : 4121 ≤ n) (hhi : n ≤ 4140) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4121 hm hnp
  · exact exists_4122 hm hnp
  · exact exists_4123 hm hnp
  · exact exists_4124 hm hnp
  · exact exists_4125 hm hnp
  · exact exists_4126 hm hnp
  · exact exists_4127 hm hnp
  · exact exists_4128 hm hnp
  · exact exists_4129 hm hnp
  · exact exists_4130 hm hnp
  · exact exists_4131 hm hnp
  · exact exists_4132 hm hnp
  · exact exists_4133 hm hnp
  · exact exists_4134 hm hnp
  · exact exists_4135 hm hnp
  · exact exists_4136 hm hnp
  · exact exists_4137 hm hnp
  · exact exists_4138 hm hnp
  · exact exists_4139 hm hnp
  · exact exists_4140 hm hnp
private theorem exists_block_4141_4160 (n : ℕ) (hlo : 4141 ≤ n) (hhi : n ≤ 4160) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4141 hm hnp
  · exact exists_4142 hm hnp
  · exact exists_4143 hm hnp
  · exact exists_4144 hm hnp
  · exact exists_4145 hm hnp
  · exact exists_4146 hm hnp
  · exact exists_4147 hm hnp
  · exact exists_4148 hm hnp
  · exact exists_4149 hm hnp
  · exact exists_4150 hm hnp
  · exact exists_4151 hm hnp
  · exact exists_4152 hm hnp
  · exact exists_4153 hm hnp
  · exact exists_4154 hm hnp
  · exact exists_4155 hm hnp
  · exact exists_4156 hm hnp
  · exact exists_4157 hm hnp
  · exact exists_4158 hm hnp
  · exact exists_4159 hm hnp
  · exact exists_4160 hm hnp
private theorem exists_block_4161_4180 (n : ℕ) (hlo : 4161 ≤ n) (hhi : n ≤ 4180) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4161 hm hnp
  · exact exists_4162 hm hnp
  · exact exists_4163 hm hnp
  · exact exists_4164 hm hnp
  · exact exists_4165 hm hnp
  · exact exists_4166 hm hnp
  · exact exists_4167 hm hnp
  · exact exists_4168 hm hnp
  · exact exists_4169 hm hnp
  · exact exists_4170 hm hnp
  · exact exists_4171 hm hnp
  · exact exists_4172 hm hnp
  · exact exists_4173 hm hnp
  · exact exists_4174 hm hnp
  · exact exists_4175 hm hnp
  · exact exists_4176 hm hnp
  · exact exists_4177 hm hnp
  · exact exists_4178 hm hnp
  · exact exists_4179 hm hnp
  · exact exists_4180 hm hnp
private theorem exists_block_4181_4200 (n : ℕ) (hlo : 4181 ≤ n) (hhi : n ≤ 4200) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4181 hm hnp
  · exact exists_4182 hm hnp
  · exact exists_4183 hm hnp
  · exact exists_4184 hm hnp
  · exact exists_4185 hm hnp
  · exact exists_4186 hm hnp
  · exact exists_4187 hm hnp
  · exact exists_4188 hm hnp
  · exact exists_4189 hm hnp
  · exact exists_4190 hm hnp
  · exact exists_4191 hm hnp
  · exact exists_4192 hm hnp
  · exact exists_4193 hm hnp
  · exact exists_4194 hm hnp
  · exact exists_4195 hm hnp
  · exact exists_4196 hm hnp
  · exact exists_4197 hm hnp
  · exact exists_4198 hm hnp
  · exact exists_4199 hm hnp
  · exact exists_4200 hm hnp
private theorem exists_block_4201_4220 (n : ℕ) (hlo : 4201 ≤ n) (hhi : n ≤ 4220) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4201 hm hnp
  · exact exists_4202 hm hnp
  · exact exists_4203 hm hnp
  · exact exists_4204 hm hnp
  · exact exists_4205 hm hnp
  · exact exists_4206 hm hnp
  · exact exists_4207 hm hnp
  · exact exists_4208 hm hnp
  · exact exists_4209 hm hnp
  · exact exists_4210 hm hnp
  · exact exists_4211 hm hnp
  · exact exists_4212 hm hnp
  · exact exists_4213 hm hnp
  · exact exists_4214 hm hnp
  · exact exists_4215 hm hnp
  · exact exists_4216 hm hnp
  · exact exists_4217 hm hnp
  · exact exists_4218 hm hnp
  · exact exists_4219 hm hnp
  · exact exists_4220 hm hnp
private theorem exists_block_4221_4240 (n : ℕ) (hlo : 4221 ≤ n) (hhi : n ≤ 4240) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4221 hm hnp
  · exact exists_4222 hm hnp
  · exact exists_4223 hm hnp
  · exact exists_4224 hm hnp
  · exact exists_4225 hm hnp
  · exact exists_4226 hm hnp
  · exact exists_4227 hm hnp
  · exact exists_4228 hm hnp
  · exact exists_4229 hm hnp
  · exact exists_4230 hm hnp
  · exact exists_4231 hm hnp
  · exact exists_4232 hm hnp
  · exact exists_4233 hm hnp
  · exact exists_4234 hm hnp
  · exact exists_4235 hm hnp
  · exact exists_4236 hm hnp
  · exact exists_4237 hm hnp
  · exact exists_4238 hm hnp
  · exact exists_4239 hm hnp
  · exact exists_4240 hm hnp
private theorem exists_block_4241_4260 (n : ℕ) (hlo : 4241 ≤ n) (hhi : n ≤ 4260) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4241 hm hnp
  · exact exists_4242 hm hnp
  · exact exists_4243 hm hnp
  · exact exists_4244 hm hnp
  · exact exists_4245 hm hnp
  · exact exists_4246 hm hnp
  · exact exists_4247 hm hnp
  · exact exists_4248 hm hnp
  · exact exists_4249 hm hnp
  · exact exists_4250 hm hnp
  · exact exists_4251 hm hnp
  · exact exists_4252 hm hnp
  · exact exists_4253 hm hnp
  · exact exists_4254 hm hnp
  · exact exists_4255 hm hnp
  · exact exists_4256 hm hnp
  · exact exists_4257 hm hnp
  · exact exists_4258 hm hnp
  · exact exists_4259 hm hnp
  · exact exists_4260 hm hnp
private theorem exists_block_4261_4280 (n : ℕ) (hlo : 4261 ≤ n) (hhi : n ≤ 4280) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4261 hm hnp
  · exact exists_4262 hm hnp
  · exact exists_4263 hm hnp
  · exact exists_4264 hm hnp
  · exact exists_4265 hm hnp
  · exact exists_4266 hm hnp
  · exact exists_4267 hm hnp
  · exact exists_4268 hm hnp
  · exact exists_4269 hm hnp
  · exact exists_4270 hm hnp
  · exact exists_4271 hm hnp
  · exact exists_4272 hm hnp
  · exact exists_4273 hm hnp
  · exact exists_4274 hm hnp
  · exact exists_4275 hm hnp
  · exact exists_4276 hm hnp
  · exact exists_4277 hm hnp
  · exact exists_4278 hm hnp
  · exact exists_4279 hm hnp
  · exact exists_4280 hm hnp
private theorem exists_block_4281_4300 (n : ℕ) (hlo : 4281 ≤ n) (hhi : n ≤ 4300) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4281 hm hnp
  · exact exists_4282 hm hnp
  · exact exists_4283 hm hnp
  · exact exists_4284 hm hnp
  · exact exists_4285 hm hnp
  · exact exists_4286 hm hnp
  · exact exists_4287 hm hnp
  · exact exists_4288 hm hnp
  · exact exists_4289 hm hnp
  · exact exists_4290 hm hnp
  · exact exists_4291 hm hnp
  · exact exists_4292 hm hnp
  · exact exists_4293 hm hnp
  · exact exists_4294 hm hnp
  · exact exists_4295 hm hnp
  · exact exists_4296 hm hnp
  · exact exists_4297 hm hnp
  · exact exists_4298 hm hnp
  · exact exists_4299 hm hnp
  · exact exists_4300 hm hnp
private theorem exists_block_4301_4320 (n : ℕ) (hlo : 4301 ≤ n) (hhi : n ≤ 4320) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4301 hm hnp
  · exact exists_4302 hm hnp
  · exact exists_4303 hm hnp
  · exact exists_4304 hm hnp
  · exact exists_4305 hm hnp
  · exact exists_4306 hm hnp
  · exact exists_4307 hm hnp
  · exact exists_4308 hm hnp
  · exact exists_4309 hm hnp
  · exact exists_4310 hm hnp
  · exact exists_4311 hm hnp
  · exact exists_4312 hm hnp
  · exact exists_4313 hm hnp
  · exact exists_4314 hm hnp
  · exact exists_4315 hm hnp
  · exact exists_4316 hm hnp
  · exact exists_4317 hm hnp
  · exact exists_4318 hm hnp
  · exact exists_4319 hm hnp
  · exact exists_4320 hm hnp
private theorem exists_block_4321_4340 (n : ℕ) (hlo : 4321 ≤ n) (hhi : n ≤ 4340) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4321 hm hnp
  · exact exists_4322 hm hnp
  · exact exists_4323 hm hnp
  · exact exists_4324 hm hnp
  · exact exists_4325 hm hnp
  · exact exists_4326 hm hnp
  · exact exists_4327 hm hnp
  · exact exists_4328 hm hnp
  · exact exists_4329 hm hnp
  · exact exists_4330 hm hnp
  · exact exists_4331 hm hnp
  · exact exists_4332 hm hnp
  · exact exists_4333 hm hnp
  · exact exists_4334 hm hnp
  · exact exists_4335 hm hnp
  · exact exists_4336 hm hnp
  · exact exists_4337 hm hnp
  · exact exists_4338 hm hnp
  · exact exists_4339 hm hnp
  · exact exists_4340 hm hnp
private theorem exists_block_4341_4360 (n : ℕ) (hlo : 4341 ≤ n) (hhi : n ≤ 4360) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4341 hm hnp
  · exact exists_4342 hm hnp
  · exact exists_4343 hm hnp
  · exact exists_4344 hm hnp
  · exact exists_4345 hm hnp
  · exact exists_4346 hm hnp
  · exact exists_4347 hm hnp
  · exact exists_4348 hm hnp
  · exact exists_4349 hm hnp
  · exact exists_4350 hm hnp
  · exact exists_4351 hm hnp
  · exact exists_4352 hm hnp
  · exact exists_4353 hm hnp
  · exact exists_4354 hm hnp
  · exact exists_4355 hm hnp
  · exact exists_4356 hm hnp
  · exact exists_4357 hm hnp
  · exact exists_4358 hm hnp
  · exact exists_4359 hm hnp
  · exact exists_4360 hm hnp
private theorem exists_block_4361_4380 (n : ℕ) (hlo : 4361 ≤ n) (hhi : n ≤ 4380) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4361 hm hnp
  · exact exists_4362 hm hnp
  · exact exists_4363 hm hnp
  · exact exists_4364 hm hnp
  · exact exists_4365 hm hnp
  · exact exists_4366 hm hnp
  · exact exists_4367 hm hnp
  · exact exists_4368 hm hnp
  · exact exists_4369 hm hnp
  · exact exists_4370 hm hnp
  · exact exists_4371 hm hnp
  · exact exists_4372 hm hnp
  · exact exists_4373 hm hnp
  · exact exists_4374 hm hnp
  · exact exists_4375 hm hnp
  · exact exists_4376 hm hnp
  · exact exists_4377 hm hnp
  · exact exists_4378 hm hnp
  · exact exists_4379 hm hnp
  · exact exists_4380 hm hnp
private theorem exists_block_4381_4400 (n : ℕ) (hlo : 4381 ≤ n) (hhi : n ≤ 4400) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4381 hm hnp
  · exact exists_4382 hm hnp
  · exact exists_4383 hm hnp
  · exact exists_4384 hm hnp
  · exact exists_4385 hm hnp
  · exact exists_4386 hm hnp
  · exact exists_4387 hm hnp
  · exact exists_4388 hm hnp
  · exact exists_4389 hm hnp
  · exact exists_4390 hm hnp
  · exact exists_4391 hm hnp
  · exact exists_4392 hm hnp
  · exact exists_4393 hm hnp
  · exact exists_4394 hm hnp
  · exact exists_4395 hm hnp
  · exact exists_4396 hm hnp
  · exact exists_4397 hm hnp
  · exact exists_4398 hm hnp
  · exact exists_4399 hm hnp
  · exact exists_4400 hm hnp
private theorem exists_block_4401_4420 (n : ℕ) (hlo : 4401 ≤ n) (hhi : n ≤ 4420) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4401 hm hnp
  · exact exists_4402 hm hnp
  · exact exists_4403 hm hnp
  · exact exists_4404 hm hnp
  · exact exists_4405 hm hnp
  · exact exists_4406 hm hnp
  · exact exists_4407 hm hnp
  · exact exists_4408 hm hnp
  · exact exists_4409 hm hnp
  · exact exists_4410 hm hnp
  · exact exists_4411 hm hnp
  · exact exists_4412 hm hnp
  · exact exists_4413 hm hnp
  · exact exists_4414 hm hnp
  · exact exists_4415 hm hnp
  · exact exists_4416 hm hnp
  · exact exists_4417 hm hnp
  · exact exists_4418 hm hnp
  · exact exists_4419 hm hnp
  · exact exists_4420 hm hnp
private theorem exists_block_4421_4440 (n : ℕ) (hlo : 4421 ≤ n) (hhi : n ≤ 4440) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4421 hm hnp
  · exact exists_4422 hm hnp
  · exact exists_4423 hm hnp
  · exact exists_4424 hm hnp
  · exact exists_4425 hm hnp
  · exact exists_4426 hm hnp
  · exact exists_4427 hm hnp
  · exact exists_4428 hm hnp
  · exact exists_4429 hm hnp
  · exact exists_4430 hm hnp
  · exact exists_4431 hm hnp
  · exact exists_4432 hm hnp
  · exact exists_4433 hm hnp
  · exact exists_4434 hm hnp
  · exact exists_4435 hm hnp
  · exact exists_4436 hm hnp
  · exact exists_4437 hm hnp
  · exact exists_4438 hm hnp
  · exact exists_4439 hm hnp
  · exact exists_4440 hm hnp
private theorem exists_block_4441_4460 (n : ℕ) (hlo : 4441 ≤ n) (hhi : n ≤ 4460) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4441 hm hnp
  · exact exists_4442 hm hnp
  · exact exists_4443 hm hnp
  · exact exists_4444 hm hnp
  · exact exists_4445 hm hnp
  · exact exists_4446 hm hnp
  · exact exists_4447 hm hnp
  · exact exists_4448 hm hnp
  · exact exists_4449 hm hnp
  · exact exists_4450 hm hnp
  · exact exists_4451 hm hnp
  · exact exists_4452 hm hnp
  · exact exists_4453 hm hnp
  · exact exists_4454 hm hnp
  · exact exists_4455 hm hnp
  · exact exists_4456 hm hnp
  · exact exists_4457 hm hnp
  · exact exists_4458 hm hnp
  · exact exists_4459 hm hnp
  · exact exists_4460 hm hnp
private theorem exists_block_4461_4480 (n : ℕ) (hlo : 4461 ≤ n) (hhi : n ≤ 4480) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4461 hm hnp
  · exact exists_4462 hm hnp
  · exact exists_4463 hm hnp
  · exact exists_4464 hm hnp
  · exact exists_4465 hm hnp
  · exact exists_4466 hm hnp
  · exact exists_4467 hm hnp
  · exact exists_4468 hm hnp
  · exact exists_4469 hm hnp
  · exact exists_4470 hm hnp
  · exact exists_4471 hm hnp
  · exact exists_4472 hm hnp
  · exact exists_4473 hm hnp
  · exact exists_4474 hm hnp
  · exact exists_4475 hm hnp
  · exact exists_4476 hm hnp
  · exact exists_4477 hm hnp
  · exact exists_4478 hm hnp
  · exact exists_4479 hm hnp
  · exact exists_4480 hm hnp
private theorem exists_block_4481_4500 (n : ℕ) (hlo : 4481 ≤ n) (hhi : n ≤ 4500) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4481 hm hnp
  · exact exists_4482 hm hnp
  · exact exists_4483 hm hnp
  · exact exists_4484 hm hnp
  · exact exists_4485 hm hnp
  · exact exists_4486 hm hnp
  · exact exists_4487 hm hnp
  · exact exists_4488 hm hnp
  · exact exists_4489 hm hnp
  · exact exists_4490 hm hnp
  · exact exists_4491 hm hnp
  · exact exists_4492 hm hnp
  · exact exists_4493 hm hnp
  · exact exists_4494 hm hnp
  · exact exists_4495 hm hnp
  · exact exists_4496 hm hnp
  · exact exists_4497 hm hnp
  · exact exists_4498 hm hnp
  · exact exists_4499 hm hnp
  · exact exists_4500 hm hnp
private theorem exists_block_4501_4520 (n : ℕ) (hlo : 4501 ≤ n) (hhi : n ≤ 4520) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4501 hm hnp
  · exact exists_4502 hm hnp
  · exact exists_4503 hm hnp
  · exact exists_4504 hm hnp
  · exact exists_4505 hm hnp
  · exact exists_4506 hm hnp
  · exact exists_4507 hm hnp
  · exact exists_4508 hm hnp
  · exact exists_4509 hm hnp
  · exact exists_4510 hm hnp
  · exact exists_4511 hm hnp
  · exact exists_4512 hm hnp
  · exact exists_4513 hm hnp
  · exact exists_4514 hm hnp
  · exact exists_4515 hm hnp
  · exact exists_4516 hm hnp
  · exact exists_4517 hm hnp
  · exact exists_4518 hm hnp
  · exact exists_4519 hm hnp
  · exact exists_4520 hm hnp
private theorem exists_block_4521_4540 (n : ℕ) (hlo : 4521 ≤ n) (hhi : n ≤ 4540) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4521 hm hnp
  · exact exists_4522 hm hnp
  · exact exists_4523 hm hnp
  · exact exists_4524 hm hnp
  · exact exists_4525 hm hnp
  · exact exists_4526 hm hnp
  · exact exists_4527 hm hnp
  · exact exists_4528 hm hnp
  · exact exists_4529 hm hnp
  · exact exists_4530 hm hnp
  · exact exists_4531 hm hnp
  · exact exists_4532 hm hnp
  · exact exists_4533 hm hnp
  · exact exists_4534 hm hnp
  · exact exists_4535 hm hnp
  · exact exists_4536 hm hnp
  · exact exists_4537 hm hnp
  · exact exists_4538 hm hnp
  · exact exists_4539 hm hnp
  · exact exists_4540 hm hnp
private theorem exists_block_4541_4560 (n : ℕ) (hlo : 4541 ≤ n) (hhi : n ≤ 4560) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4541 hm hnp
  · exact exists_4542 hm hnp
  · exact exists_4543 hm hnp
  · exact exists_4544 hm hnp
  · exact exists_4545 hm hnp
  · exact exists_4546 hm hnp
  · exact exists_4547 hm hnp
  · exact exists_4548 hm hnp
  · exact exists_4549 hm hnp
  · exact exists_4550 hm hnp
  · exact exists_4551 hm hnp
  · exact exists_4552 hm hnp
  · exact exists_4553 hm hnp
  · exact exists_4554 hm hnp
  · exact exists_4555 hm hnp
  · exact exists_4556 hm hnp
  · exact exists_4557 hm hnp
  · exact exists_4558 hm hnp
  · exact exists_4559 hm hnp
  · exact exists_4560 hm hnp
private theorem exists_block_4561_4580 (n : ℕ) (hlo : 4561 ≤ n) (hhi : n ≤ 4580) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4561 hm hnp
  · exact exists_4562 hm hnp
  · exact exists_4563 hm hnp
  · exact exists_4564 hm hnp
  · exact exists_4565 hm hnp
  · exact exists_4566 hm hnp
  · exact exists_4567 hm hnp
  · exact exists_4568 hm hnp
  · exact exists_4569 hm hnp
  · exact exists_4570 hm hnp
  · exact exists_4571 hm hnp
  · exact exists_4572 hm hnp
  · exact exists_4573 hm hnp
  · exact exists_4574 hm hnp
  · exact exists_4575 hm hnp
  · exact exists_4576 hm hnp
  · exact exists_4577 hm hnp
  · exact exists_4578 hm hnp
  · exact exists_4579 hm hnp
  · exact exists_4580 hm hnp
private theorem exists_block_4581_4600 (n : ℕ) (hlo : 4581 ≤ n) (hhi : n ≤ 4600) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  interval_cases n
  · exact exists_4581 hm hnp
  · exact exists_4582 hm hnp
  · exact exists_4583 hm hnp
  · exact exists_4584 hm hnp
  · exact exists_4585 hm hnp
  · exact exists_4586 hm hnp
  · exact exists_4587 hm hnp
  · exact exists_4588 hm hnp
  · exact exists_4589 hm hnp
  · exact exists_4590 hm hnp
  · exact exists_4591 hm hnp
  · exact exists_4592 hm hnp
  · exact exists_4593 hm hnp
  · exact exists_4594 hm hnp
  · exact exists_4595 hm hnp
  · exact exists_4596 hm hnp
  · exact exists_4597 hm hnp
  · exact exists_4598 hm hnp
  · exact exists_4599 hm hnp
  · exact exists_4600 hm hnp

private theorem exists_of_range (n : ℕ) (hn : 4000 < n) (hN : n ≤ 4600) (hm : n % 6 = 0) (hnp : ¬ (n - 1).Prime) :
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p := by
  rcases Nat.lt_or_ge n 4021 with h4021 | h4021
  · exact exists_block_4001_4020 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h4021) hm hnp
  rcases Nat.lt_or_ge n 4041 with h4041 | h4041
  · exact exists_block_4021_4040 n h4021 (Nat.lt_succ_iff.mp h4041) hm hnp
  rcases Nat.lt_or_ge n 4061 with h4061 | h4061
  · exact exists_block_4041_4060 n h4041 (Nat.lt_succ_iff.mp h4061) hm hnp
  rcases Nat.lt_or_ge n 4081 with h4081 | h4081
  · exact exists_block_4061_4080 n h4061 (Nat.lt_succ_iff.mp h4081) hm hnp
  rcases Nat.lt_or_ge n 4101 with h4101 | h4101
  · exact exists_block_4081_4100 n h4081 (Nat.lt_succ_iff.mp h4101) hm hnp
  rcases Nat.lt_or_ge n 4121 with h4121 | h4121
  · exact exists_block_4101_4120 n h4101 (Nat.lt_succ_iff.mp h4121) hm hnp
  rcases Nat.lt_or_ge n 4141 with h4141 | h4141
  · exact exists_block_4121_4140 n h4121 (Nat.lt_succ_iff.mp h4141) hm hnp
  rcases Nat.lt_or_ge n 4161 with h4161 | h4161
  · exact exists_block_4141_4160 n h4141 (Nat.lt_succ_iff.mp h4161) hm hnp
  rcases Nat.lt_or_ge n 4181 with h4181 | h4181
  · exact exists_block_4161_4180 n h4161 (Nat.lt_succ_iff.mp h4181) hm hnp
  rcases Nat.lt_or_ge n 4201 with h4201 | h4201
  · exact exists_block_4181_4200 n h4181 (Nat.lt_succ_iff.mp h4201) hm hnp
  rcases Nat.lt_or_ge n 4221 with h4221 | h4221
  · exact exists_block_4201_4220 n h4201 (Nat.lt_succ_iff.mp h4221) hm hnp
  rcases Nat.lt_or_ge n 4241 with h4241 | h4241
  · exact exists_block_4221_4240 n h4221 (Nat.lt_succ_iff.mp h4241) hm hnp
  rcases Nat.lt_or_ge n 4261 with h4261 | h4261
  · exact exists_block_4241_4260 n h4241 (Nat.lt_succ_iff.mp h4261) hm hnp
  rcases Nat.lt_or_ge n 4281 with h4281 | h4281
  · exact exists_block_4261_4280 n h4261 (Nat.lt_succ_iff.mp h4281) hm hnp
  rcases Nat.lt_or_ge n 4301 with h4301 | h4301
  · exact exists_block_4281_4300 n h4281 (Nat.lt_succ_iff.mp h4301) hm hnp
  rcases Nat.lt_or_ge n 4321 with h4321 | h4321
  · exact exists_block_4301_4320 n h4301 (Nat.lt_succ_iff.mp h4321) hm hnp
  rcases Nat.lt_or_ge n 4341 with h4341 | h4341
  · exact exists_block_4321_4340 n h4321 (Nat.lt_succ_iff.mp h4341) hm hnp
  rcases Nat.lt_or_ge n 4361 with h4361 | h4361
  · exact exists_block_4341_4360 n h4341 (Nat.lt_succ_iff.mp h4361) hm hnp
  rcases Nat.lt_or_ge n 4381 with h4381 | h4381
  · exact exists_block_4361_4380 n h4361 (Nat.lt_succ_iff.mp h4381) hm hnp
  rcases Nat.lt_or_ge n 4401 with h4401 | h4401
  · exact exists_block_4381_4400 n h4381 (Nat.lt_succ_iff.mp h4401) hm hnp
  rcases Nat.lt_or_ge n 4421 with h4421 | h4421
  · exact exists_block_4401_4420 n h4401 (Nat.lt_succ_iff.mp h4421) hm hnp
  rcases Nat.lt_or_ge n 4441 with h4441 | h4441
  · exact exists_block_4421_4440 n h4421 (Nat.lt_succ_iff.mp h4441) hm hnp
  rcases Nat.lt_or_ge n 4461 with h4461 | h4461
  · exact exists_block_4441_4460 n h4441 (Nat.lt_succ_iff.mp h4461) hm hnp
  rcases Nat.lt_or_ge n 4481 with h4481 | h4481
  · exact exists_block_4461_4480 n h4461 (Nat.lt_succ_iff.mp h4481) hm hnp
  rcases Nat.lt_or_ge n 4501 with h4501 | h4501
  · exact exists_block_4481_4500 n h4481 (Nat.lt_succ_iff.mp h4501) hm hnp
  rcases Nat.lt_or_ge n 4521 with h4521 | h4521
  · exact exists_block_4501_4520 n h4501 (Nat.lt_succ_iff.mp h4521) hm hnp
  rcases Nat.lt_or_ge n 4541 with h4541 | h4541
  · exact exists_block_4521_4540 n h4521 (Nat.lt_succ_iff.mp h4541) hm hnp
  rcases Nat.lt_or_ge n 4561 with h4561 | h4561
  · exact exists_block_4541_4560 n h4541 (Nat.lt_succ_iff.mp h4561) hm hnp
  rcases Nat.lt_or_ge n 4581 with h4581 | h4581
  · exact exists_block_4561_4580 n h4561 (Nat.lt_succ_iff.mp h4581) hm hnp
  exact exists_block_4581_4600 n h4581 hN hm hnp

def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n ≤ 4600 → n % 6 = 0 → ¬ (n - 1).Prime → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p

def H2 : Prop :=
  ∀ n : ℕ, 4600 < n → n % 6 = 0 → ¬ (n - 1).Prime → ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2 * n + 1 = 2 * p + q ∧ q % 12 = 11 ∧ 5 * q ≤ 2 * n + 43 ∧ r.Prime ∧ s.Prime ∧ 5 ≤ r ∧ r < s ∧ q + 1 = 2 * (r + s) ∧ (r - 1) * (s - 1) < p

theorem H1_holds : H1 := by
  intro n hn hN hm hnp
  exact exists_of_range n hn hN hm hnp

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2.H1 := by
  intro h1 h2 n hn hm hnp
  rcases Nat.lt_or_ge 4600 n with h | h
  · exact h2 n h hm hnp
  · exact h1 n hn h hm hnp

end OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2_H1_R1
