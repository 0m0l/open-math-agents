import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-
  Every n ≡ 5 (mod 6) with 5 ∤ n and 10002 ≤ n ≤ 10601 satisfies Lemoine.H3.
  The leftover is every n > 10601.
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1_H3_R1

private theorem exists_10002 (h6 : 10002 % 6 = 5) (_ : 10002 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10002 :=
  absurd h6 (by decide)
private theorem exists_10003 (h6 : 10003 % 6 = 5) (_ : 10003 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10003 :=
  absurd h6 (by decide)
private theorem exists_10004 (h6 : 10004 % 6 = 5) (_ : 10004 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10004 :=
  absurd h6 (by decide)
private theorem exists_10005 (h6 : 10005 % 6 = 5) (_ : 10005 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10005 :=
  absurd h6 (by decide)
private theorem exists_10006 (h6 : 10006 % 6 = 5) (_ : 10006 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10006 :=
  absurd h6 (by decide)
private theorem exists_10007 (_ : 10007 % 6 = 5) (_ : 10007 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10007 :=
  ⟨9901, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10008 (h6 : 10008 % 6 = 5) (_ : 10008 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10008 :=
  absurd h6 (by decide)
private theorem exists_10009 (h6 : 10009 % 6 = 5) (_ : 10009 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10009 :=
  absurd h6 (by decide)
private theorem exists_10010 (h6 : 10010 % 6 = 5) (_ : 10010 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10010 :=
  absurd h6 (by decide)
private theorem exists_10011 (h6 : 10011 % 6 = 5) (_ : 10011 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10011 :=
  absurd h6 (by decide)
private theorem exists_10012 (h6 : 10012 % 6 = 5) (_ : 10012 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10012 :=
  absurd h6 (by decide)
private theorem exists_10013 (_ : 10013 % 6 = 5) (_ : 10013 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10013 :=
  ⟨9931, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10014 (h6 : 10014 % 6 = 5) (_ : 10014 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10014 :=
  absurd h6 (by decide)
private theorem exists_10015 (h6 : 10015 % 6 = 5) (_ : 10015 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10015 :=
  absurd h6 (by decide)
private theorem exists_10016 (h6 : 10016 % 6 = 5) (_ : 10016 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10016 :=
  absurd h6 (by decide)
private theorem exists_10017 (h6 : 10017 % 6 = 5) (_ : 10017 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10017 :=
  absurd h6 (by decide)
private theorem exists_10018 (h6 : 10018 % 6 = 5) (_ : 10018 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10018 :=
  absurd h6 (by decide)
private theorem exists_10019 (_ : 10019 % 6 = 5) (_ : 10019 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10019 :=
  ⟨9901, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10020 (h6 : 10020 % 6 = 5) (_ : 10020 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10020 :=
  absurd h6 (by decide)
private theorem exists_10021 (h6 : 10021 % 6 = 5) (_ : 10021 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10021 :=
  absurd h6 (by decide)
private theorem exists_10022 (h6 : 10022 % 6 = 5) (_ : 10022 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10022 :=
  absurd h6 (by decide)
private theorem exists_10023 (h6 : 10023 % 6 = 5) (_ : 10023 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10023 :=
  absurd h6 (by decide)
private theorem exists_10024 (h6 : 10024 % 6 = 5) (_ : 10024 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10024 :=
  absurd h6 (by decide)
private theorem exists_10025 (_ : 10025 % 6 = 5) (h5 : 10025 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10025 :=
  absurd (by decide) h5
private theorem exists_10026 (h6 : 10026 % 6 = 5) (_ : 10026 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10026 :=
  absurd h6 (by decide)
private theorem exists_10027 (h6 : 10027 % 6 = 5) (_ : 10027 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10027 :=
  absurd h6 (by decide)
private theorem exists_10028 (h6 : 10028 % 6 = 5) (_ : 10028 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10028 :=
  absurd h6 (by decide)
private theorem exists_10029 (h6 : 10029 % 6 = 5) (_ : 10029 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10029 :=
  absurd h6 (by decide)
private theorem exists_10030 (h6 : 10030 % 6 = 5) (_ : 10030 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10030 :=
  absurd h6 (by decide)
private theorem exists_10031 (_ : 10031 % 6 = 5) (_ : 10031 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10031 :=
  ⟨9949, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10032 (h6 : 10032 % 6 = 5) (_ : 10032 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10032 :=
  absurd h6 (by decide)
private theorem exists_10033 (h6 : 10033 % 6 = 5) (_ : 10033 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10033 :=
  absurd h6 (by decide)
private theorem exists_10034 (h6 : 10034 % 6 = 5) (_ : 10034 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10034 :=
  absurd h6 (by decide)
private theorem exists_10035 (h6 : 10035 % 6 = 5) (_ : 10035 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10035 :=
  absurd h6 (by decide)
private theorem exists_10036 (h6 : 10036 % 6 = 5) (_ : 10036 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10036 :=
  absurd h6 (by decide)
private theorem exists_10037 (_ : 10037 % 6 = 5) (_ : 10037 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10037 :=
  ⟨9931, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10038 (h6 : 10038 % 6 = 5) (_ : 10038 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10038 :=
  absurd h6 (by decide)
private theorem exists_10039 (h6 : 10039 % 6 = 5) (_ : 10039 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10039 :=
  absurd h6 (by decide)
private theorem exists_10040 (h6 : 10040 % 6 = 5) (_ : 10040 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10040 :=
  absurd h6 (by decide)
private theorem exists_10041 (h6 : 10041 % 6 = 5) (_ : 10041 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10041 :=
  absurd h6 (by decide)
private theorem exists_10042 (h6 : 10042 % 6 = 5) (_ : 10042 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10042 :=
  absurd h6 (by decide)
private theorem exists_10043 (_ : 10043 % 6 = 5) (_ : 10043 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10043 :=
  ⟨9949, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10044 (h6 : 10044 % 6 = 5) (_ : 10044 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10044 :=
  absurd h6 (by decide)
private theorem exists_10045 (h6 : 10045 % 6 = 5) (_ : 10045 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10045 :=
  absurd h6 (by decide)
private theorem exists_10046 (h6 : 10046 % 6 = 5) (_ : 10046 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10046 :=
  absurd h6 (by decide)
private theorem exists_10047 (h6 : 10047 % 6 = 5) (_ : 10047 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10047 :=
  absurd h6 (by decide)
private theorem exists_10048 (h6 : 10048 % 6 = 5) (_ : 10048 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10048 :=
  absurd h6 (by decide)
private theorem exists_10049 (_ : 10049 % 6 = 5) (_ : 10049 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10049 :=
  ⟨9967, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10050 (h6 : 10050 % 6 = 5) (_ : 10050 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10050 :=
  absurd h6 (by decide)
private theorem exists_10051 (h6 : 10051 % 6 = 5) (_ : 10051 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10051 :=
  absurd h6 (by decide)
private theorem exists_10052 (h6 : 10052 % 6 = 5) (_ : 10052 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10052 :=
  absurd h6 (by decide)
private theorem exists_10053 (h6 : 10053 % 6 = 5) (_ : 10053 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10053 :=
  absurd h6 (by decide)
private theorem exists_10054 (h6 : 10054 % 6 = 5) (_ : 10054 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10054 :=
  absurd h6 (by decide)
private theorem exists_10055 (_ : 10055 % 6 = 5) (h5 : 10055 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10055 :=
  absurd (by decide) h5
private theorem exists_10056 (h6 : 10056 % 6 = 5) (_ : 10056 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10056 :=
  absurd h6 (by decide)
private theorem exists_10057 (h6 : 10057 % 6 = 5) (_ : 10057 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10057 :=
  absurd h6 (by decide)
private theorem exists_10058 (h6 : 10058 % 6 = 5) (_ : 10058 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10058 :=
  absurd h6 (by decide)
private theorem exists_10059 (h6 : 10059 % 6 = 5) (_ : 10059 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10059 :=
  absurd h6 (by decide)
private theorem exists_10060 (h6 : 10060 % 6 = 5) (_ : 10060 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10060 :=
  absurd h6 (by decide)
private theorem exists_10061 (_ : 10061 % 6 = 5) (_ : 10061 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10061 :=
  ⟨9967, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10062 (h6 : 10062 % 6 = 5) (_ : 10062 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10062 :=
  absurd h6 (by decide)
private theorem exists_10063 (h6 : 10063 % 6 = 5) (_ : 10063 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10063 :=
  absurd h6 (by decide)
private theorem exists_10064 (h6 : 10064 % 6 = 5) (_ : 10064 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10064 :=
  absurd h6 (by decide)
private theorem exists_10065 (h6 : 10065 % 6 = 5) (_ : 10065 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10065 :=
  absurd h6 (by decide)
private theorem exists_10066 (h6 : 10066 % 6 = 5) (_ : 10066 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10066 :=
  absurd h6 (by decide)
private theorem exists_10067 (_ : 10067 % 6 = 5) (_ : 10067 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10067 :=
  ⟨9973, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10068 (h6 : 10068 % 6 = 5) (_ : 10068 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10068 :=
  absurd h6 (by decide)
private theorem exists_10069 (h6 : 10069 % 6 = 5) (_ : 10069 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10069 :=
  absurd h6 (by decide)
private theorem exists_10070 (h6 : 10070 % 6 = 5) (_ : 10070 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10070 :=
  absurd h6 (by decide)
private theorem exists_10071 (h6 : 10071 % 6 = 5) (_ : 10071 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10071 :=
  absurd h6 (by decide)
private theorem exists_10072 (h6 : 10072 % 6 = 5) (_ : 10072 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10072 :=
  absurd h6 (by decide)
private theorem exists_10073 (_ : 10073 % 6 = 5) (_ : 10073 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10073 :=
  ⟨9967, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10074 (h6 : 10074 % 6 = 5) (_ : 10074 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10074 :=
  absurd h6 (by decide)
private theorem exists_10075 (h6 : 10075 % 6 = 5) (_ : 10075 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10075 :=
  absurd h6 (by decide)
private theorem exists_10076 (h6 : 10076 % 6 = 5) (_ : 10076 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10076 :=
  absurd h6 (by decide)
private theorem exists_10077 (h6 : 10077 % 6 = 5) (_ : 10077 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10077 :=
  absurd h6 (by decide)
private theorem exists_10078 (h6 : 10078 % 6 = 5) (_ : 10078 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10078 :=
  absurd h6 (by decide)
private theorem exists_10079 (_ : 10079 % 6 = 5) (_ : 10079 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10079 :=
  ⟨9973, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10080 (h6 : 10080 % 6 = 5) (_ : 10080 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10080 :=
  absurd h6 (by decide)
private theorem exists_10081 (h6 : 10081 % 6 = 5) (_ : 10081 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10081 :=
  absurd h6 (by decide)
private theorem exists_10082 (h6 : 10082 % 6 = 5) (_ : 10082 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10082 :=
  absurd h6 (by decide)
private theorem exists_10083 (h6 : 10083 % 6 = 5) (_ : 10083 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10083 :=
  absurd h6 (by decide)
private theorem exists_10084 (h6 : 10084 % 6 = 5) (_ : 10084 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10084 :=
  absurd h6 (by decide)
private theorem exists_10085 (_ : 10085 % 6 = 5) (h5 : 10085 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10085 :=
  absurd (by decide) h5
private theorem exists_10086 (h6 : 10086 % 6 = 5) (_ : 10086 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10086 :=
  absurd h6 (by decide)
private theorem exists_10087 (h6 : 10087 % 6 = 5) (_ : 10087 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10087 :=
  absurd h6 (by decide)
private theorem exists_10088 (h6 : 10088 % 6 = 5) (_ : 10088 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10088 :=
  absurd h6 (by decide)
private theorem exists_10089 (h6 : 10089 % 6 = 5) (_ : 10089 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10089 :=
  absurd h6 (by decide)
private theorem exists_10090 (h6 : 10090 % 6 = 5) (_ : 10090 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10090 :=
  absurd h6 (by decide)
private theorem exists_10091 (_ : 10091 % 6 = 5) (_ : 10091 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10091 :=
  ⟨10009, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10092 (h6 : 10092 % 6 = 5) (_ : 10092 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10092 :=
  absurd h6 (by decide)
private theorem exists_10093 (h6 : 10093 % 6 = 5) (_ : 10093 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10093 :=
  absurd h6 (by decide)
private theorem exists_10094 (h6 : 10094 % 6 = 5) (_ : 10094 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10094 :=
  absurd h6 (by decide)
private theorem exists_10095 (h6 : 10095 % 6 = 5) (_ : 10095 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10095 :=
  absurd h6 (by decide)
private theorem exists_10096 (h6 : 10096 % 6 = 5) (_ : 10096 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10096 :=
  absurd h6 (by decide)
private theorem exists_10097 (_ : 10097 % 6 = 5) (_ : 10097 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10097 :=
  ⟨9931, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10098 (h6 : 10098 % 6 = 5) (_ : 10098 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10098 :=
  absurd h6 (by decide)
private theorem exists_10099 (h6 : 10099 % 6 = 5) (_ : 10099 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10099 :=
  absurd h6 (by decide)
private theorem exists_10100 (h6 : 10100 % 6 = 5) (_ : 10100 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10100 :=
  absurd h6 (by decide)
private theorem exists_10101 (h6 : 10101 % 6 = 5) (_ : 10101 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10101 :=
  absurd h6 (by decide)
private theorem exists_10102 (h6 : 10102 % 6 = 5) (_ : 10102 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10102 :=
  absurd h6 (by decide)
private theorem exists_10103 (_ : 10103 % 6 = 5) (_ : 10103 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10103 :=
  ⟨10009, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10104 (h6 : 10104 % 6 = 5) (_ : 10104 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10104 :=
  absurd h6 (by decide)
private theorem exists_10105 (h6 : 10105 % 6 = 5) (_ : 10105 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10105 :=
  absurd h6 (by decide)
private theorem exists_10106 (h6 : 10106 % 6 = 5) (_ : 10106 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10106 :=
  absurd h6 (by decide)
private theorem exists_10107 (h6 : 10107 % 6 = 5) (_ : 10107 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10107 :=
  absurd h6 (by decide)
private theorem exists_10108 (h6 : 10108 % 6 = 5) (_ : 10108 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10108 :=
  absurd h6 (by decide)
private theorem exists_10109 (_ : 10109 % 6 = 5) (_ : 10109 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10109 :=
  ⟨9967, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10110 (h6 : 10110 % 6 = 5) (_ : 10110 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10110 :=
  absurd h6 (by decide)
private theorem exists_10111 (h6 : 10111 % 6 = 5) (_ : 10111 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10111 :=
  absurd h6 (by decide)
private theorem exists_10112 (h6 : 10112 % 6 = 5) (_ : 10112 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10112 :=
  absurd h6 (by decide)
private theorem exists_10113 (h6 : 10113 % 6 = 5) (_ : 10113 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10113 :=
  absurd h6 (by decide)
private theorem exists_10114 (h6 : 10114 % 6 = 5) (_ : 10114 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10114 :=
  absurd h6 (by decide)
private theorem exists_10115 (_ : 10115 % 6 = 5) (h5 : 10115 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10115 :=
  absurd (by decide) h5
private theorem exists_10116 (h6 : 10116 % 6 = 5) (_ : 10116 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10116 :=
  absurd h6 (by decide)
private theorem exists_10117 (h6 : 10117 % 6 = 5) (_ : 10117 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10117 :=
  absurd h6 (by decide)
private theorem exists_10118 (h6 : 10118 % 6 = 5) (_ : 10118 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10118 :=
  absurd h6 (by decide)
private theorem exists_10119 (h6 : 10119 % 6 = 5) (_ : 10119 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10119 :=
  absurd h6 (by decide)
private theorem exists_10120 (h6 : 10120 % 6 = 5) (_ : 10120 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10120 :=
  absurd h6 (by decide)
private theorem exists_10121 (_ : 10121 % 6 = 5) (_ : 10121 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10121 :=
  ⟨10039, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10122 (h6 : 10122 % 6 = 5) (_ : 10122 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10122 :=
  absurd h6 (by decide)
private theorem exists_10123 (h6 : 10123 % 6 = 5) (_ : 10123 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10123 :=
  absurd h6 (by decide)
private theorem exists_10124 (h6 : 10124 % 6 = 5) (_ : 10124 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10124 :=
  absurd h6 (by decide)
private theorem exists_10125 (h6 : 10125 % 6 = 5) (_ : 10125 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10125 :=
  absurd h6 (by decide)
private theorem exists_10126 (h6 : 10126 % 6 = 5) (_ : 10126 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10126 :=
  absurd h6 (by decide)
private theorem exists_10127 (_ : 10127 % 6 = 5) (_ : 10127 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10127 :=
  ⟨10009, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10128 (h6 : 10128 % 6 = 5) (_ : 10128 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10128 :=
  absurd h6 (by decide)
private theorem exists_10129 (h6 : 10129 % 6 = 5) (_ : 10129 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10129 :=
  absurd h6 (by decide)
private theorem exists_10130 (h6 : 10130 % 6 = 5) (_ : 10130 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10130 :=
  absurd h6 (by decide)
private theorem exists_10131 (h6 : 10131 % 6 = 5) (_ : 10131 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10131 :=
  absurd h6 (by decide)
private theorem exists_10132 (h6 : 10132 % 6 = 5) (_ : 10132 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10132 :=
  absurd h6 (by decide)
private theorem exists_10133 (_ : 10133 % 6 = 5) (_ : 10133 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10133 :=
  ⟨10039, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10134 (h6 : 10134 % 6 = 5) (_ : 10134 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10134 :=
  absurd h6 (by decide)
private theorem exists_10135 (h6 : 10135 % 6 = 5) (_ : 10135 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10135 :=
  absurd h6 (by decide)
private theorem exists_10136 (h6 : 10136 % 6 = 5) (_ : 10136 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10136 :=
  absurd h6 (by decide)
private theorem exists_10137 (h6 : 10137 % 6 = 5) (_ : 10137 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10137 :=
  absurd h6 (by decide)
private theorem exists_10138 (h6 : 10138 % 6 = 5) (_ : 10138 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10138 :=
  absurd h6 (by decide)
private theorem exists_10139 (_ : 10139 % 6 = 5) (_ : 10139 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10139 :=
  ⟨9973, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10140 (h6 : 10140 % 6 = 5) (_ : 10140 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10140 :=
  absurd h6 (by decide)
private theorem exists_10141 (h6 : 10141 % 6 = 5) (_ : 10141 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10141 :=
  absurd h6 (by decide)
private theorem exists_10142 (h6 : 10142 % 6 = 5) (_ : 10142 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10142 :=
  absurd h6 (by decide)
private theorem exists_10143 (h6 : 10143 % 6 = 5) (_ : 10143 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10143 :=
  absurd h6 (by decide)
private theorem exists_10144 (h6 : 10144 % 6 = 5) (_ : 10144 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10144 :=
  absurd h6 (by decide)
private theorem exists_10145 (_ : 10145 % 6 = 5) (h5 : 10145 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10145 :=
  absurd (by decide) h5
private theorem exists_10146 (h6 : 10146 % 6 = 5) (_ : 10146 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10146 :=
  absurd h6 (by decide)
private theorem exists_10147 (h6 : 10147 % 6 = 5) (_ : 10147 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10147 :=
  absurd h6 (by decide)
private theorem exists_10148 (h6 : 10148 % 6 = 5) (_ : 10148 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10148 :=
  absurd h6 (by decide)
private theorem exists_10149 (h6 : 10149 % 6 = 5) (_ : 10149 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10149 :=
  absurd h6 (by decide)
private theorem exists_10150 (h6 : 10150 % 6 = 5) (_ : 10150 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10150 :=
  absurd h6 (by decide)
private theorem exists_10151 (_ : 10151 % 6 = 5) (_ : 10151 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10151 :=
  ⟨10069, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10152 (h6 : 10152 % 6 = 5) (_ : 10152 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10152 :=
  absurd h6 (by decide)
private theorem exists_10153 (h6 : 10153 % 6 = 5) (_ : 10153 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10153 :=
  absurd h6 (by decide)
private theorem exists_10154 (h6 : 10154 % 6 = 5) (_ : 10154 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10154 :=
  absurd h6 (by decide)
private theorem exists_10155 (h6 : 10155 % 6 = 5) (_ : 10155 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10155 :=
  absurd h6 (by decide)
private theorem exists_10156 (h6 : 10156 % 6 = 5) (_ : 10156 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10156 :=
  absurd h6 (by decide)
private theorem exists_10157 (_ : 10157 % 6 = 5) (_ : 10157 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10157 :=
  ⟨10039, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10158 (h6 : 10158 % 6 = 5) (_ : 10158 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10158 :=
  absurd h6 (by decide)
private theorem exists_10159 (h6 : 10159 % 6 = 5) (_ : 10159 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10159 :=
  absurd h6 (by decide)
private theorem exists_10160 (h6 : 10160 % 6 = 5) (_ : 10160 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10160 :=
  absurd h6 (by decide)
private theorem exists_10161 (h6 : 10161 % 6 = 5) (_ : 10161 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10161 :=
  absurd h6 (by decide)
private theorem exists_10162 (h6 : 10162 % 6 = 5) (_ : 10162 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10162 :=
  absurd h6 (by decide)
private theorem exists_10163 (_ : 10163 % 6 = 5) (_ : 10163 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10163 :=
  ⟨10069, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10164 (h6 : 10164 % 6 = 5) (_ : 10164 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10164 :=
  absurd h6 (by decide)
private theorem exists_10165 (h6 : 10165 % 6 = 5) (_ : 10165 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10165 :=
  absurd h6 (by decide)
private theorem exists_10166 (h6 : 10166 % 6 = 5) (_ : 10166 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10166 :=
  absurd h6 (by decide)
private theorem exists_10167 (h6 : 10167 % 6 = 5) (_ : 10167 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10167 :=
  absurd h6 (by decide)
private theorem exists_10168 (h6 : 10168 % 6 = 5) (_ : 10168 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10168 :=
  absurd h6 (by decide)
private theorem exists_10169 (_ : 10169 % 6 = 5) (_ : 10169 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10169 :=
  ⟨9967, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10170 (h6 : 10170 % 6 = 5) (_ : 10170 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10170 :=
  absurd h6 (by decide)
private theorem exists_10171 (h6 : 10171 % 6 = 5) (_ : 10171 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10171 :=
  absurd h6 (by decide)
private theorem exists_10172 (h6 : 10172 % 6 = 5) (_ : 10172 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10172 :=
  absurd h6 (by decide)
private theorem exists_10173 (h6 : 10173 % 6 = 5) (_ : 10173 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10173 :=
  absurd h6 (by decide)
private theorem exists_10174 (h6 : 10174 % 6 = 5) (_ : 10174 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10174 :=
  absurd h6 (by decide)
private theorem exists_10175 (_ : 10175 % 6 = 5) (h5 : 10175 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10175 :=
  absurd (by decide) h5
private theorem exists_10176 (h6 : 10176 % 6 = 5) (_ : 10176 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10176 :=
  absurd h6 (by decide)
private theorem exists_10177 (h6 : 10177 % 6 = 5) (_ : 10177 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10177 :=
  absurd h6 (by decide)
private theorem exists_10178 (h6 : 10178 % 6 = 5) (_ : 10178 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10178 :=
  absurd h6 (by decide)
private theorem exists_10179 (h6 : 10179 % 6 = 5) (_ : 10179 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10179 :=
  absurd h6 (by decide)
private theorem exists_10180 (h6 : 10180 % 6 = 5) (_ : 10180 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10180 :=
  absurd h6 (by decide)
private theorem exists_10181 (_ : 10181 % 6 = 5) (_ : 10181 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10181 :=
  ⟨10099, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10182 (h6 : 10182 % 6 = 5) (_ : 10182 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10182 :=
  absurd h6 (by decide)
private theorem exists_10183 (h6 : 10183 % 6 = 5) (_ : 10183 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10183 :=
  absurd h6 (by decide)
private theorem exists_10184 (h6 : 10184 % 6 = 5) (_ : 10184 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10184 :=
  absurd h6 (by decide)
private theorem exists_10185 (h6 : 10185 % 6 = 5) (_ : 10185 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10185 :=
  absurd h6 (by decide)
private theorem exists_10186 (h6 : 10186 % 6 = 5) (_ : 10186 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10186 :=
  absurd h6 (by decide)
private theorem exists_10187 (_ : 10187 % 6 = 5) (_ : 10187 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10187 :=
  ⟨10093, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10188 (h6 : 10188 % 6 = 5) (_ : 10188 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10188 :=
  absurd h6 (by decide)
private theorem exists_10189 (h6 : 10189 % 6 = 5) (_ : 10189 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10189 :=
  absurd h6 (by decide)
private theorem exists_10190 (h6 : 10190 % 6 = 5) (_ : 10190 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10190 :=
  absurd h6 (by decide)
private theorem exists_10191 (h6 : 10191 % 6 = 5) (_ : 10191 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10191 :=
  absurd h6 (by decide)
private theorem exists_10192 (h6 : 10192 % 6 = 5) (_ : 10192 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10192 :=
  absurd h6 (by decide)
private theorem exists_10193 (_ : 10193 % 6 = 5) (_ : 10193 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10193 :=
  ⟨10111, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10194 (h6 : 10194 % 6 = 5) (_ : 10194 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10194 :=
  absurd h6 (by decide)
private theorem exists_10195 (h6 : 10195 % 6 = 5) (_ : 10195 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10195 :=
  absurd h6 (by decide)
private theorem exists_10196 (h6 : 10196 % 6 = 5) (_ : 10196 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10196 :=
  absurd h6 (by decide)
private theorem exists_10197 (h6 : 10197 % 6 = 5) (_ : 10197 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10197 :=
  absurd h6 (by decide)
private theorem exists_10198 (h6 : 10198 % 6 = 5) (_ : 10198 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10198 :=
  absurd h6 (by decide)
private theorem exists_10199 (_ : 10199 % 6 = 5) (_ : 10199 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10199 :=
  ⟨10093, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10200 (h6 : 10200 % 6 = 5) (_ : 10200 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10200 :=
  absurd h6 (by decide)
private theorem exists_10201 (h6 : 10201 % 6 = 5) (_ : 10201 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10201 :=
  absurd h6 (by decide)
private theorem exists_10202 (h6 : 10202 % 6 = 5) (_ : 10202 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10202 :=
  absurd h6 (by decide)
private theorem exists_10203 (h6 : 10203 % 6 = 5) (_ : 10203 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10203 :=
  absurd h6 (by decide)
private theorem exists_10204 (h6 : 10204 % 6 = 5) (_ : 10204 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10204 :=
  absurd h6 (by decide)
private theorem exists_10205 (_ : 10205 % 6 = 5) (h5 : 10205 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10205 :=
  absurd (by decide) h5
private theorem exists_10206 (h6 : 10206 % 6 = 5) (_ : 10206 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10206 :=
  absurd h6 (by decide)
private theorem exists_10207 (h6 : 10207 % 6 = 5) (_ : 10207 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10207 :=
  absurd h6 (by decide)
private theorem exists_10208 (h6 : 10208 % 6 = 5) (_ : 10208 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10208 :=
  absurd h6 (by decide)
private theorem exists_10209 (h6 : 10209 % 6 = 5) (_ : 10209 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10209 :=
  absurd h6 (by decide)
private theorem exists_10210 (h6 : 10210 % 6 = 5) (_ : 10210 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10210 :=
  absurd h6 (by decide)
private theorem exists_10211 (_ : 10211 % 6 = 5) (_ : 10211 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10211 :=
  ⟨10093, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10212 (h6 : 10212 % 6 = 5) (_ : 10212 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10212 :=
  absurd h6 (by decide)
private theorem exists_10213 (h6 : 10213 % 6 = 5) (_ : 10213 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10213 :=
  absurd h6 (by decide)
private theorem exists_10214 (h6 : 10214 % 6 = 5) (_ : 10214 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10214 :=
  absurd h6 (by decide)
private theorem exists_10215 (h6 : 10215 % 6 = 5) (_ : 10215 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10215 :=
  absurd h6 (by decide)
private theorem exists_10216 (h6 : 10216 % 6 = 5) (_ : 10216 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10216 :=
  absurd h6 (by decide)
private theorem exists_10217 (_ : 10217 % 6 = 5) (_ : 10217 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10217 :=
  ⟨10111, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10218 (h6 : 10218 % 6 = 5) (_ : 10218 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10218 :=
  absurd h6 (by decide)
private theorem exists_10219 (h6 : 10219 % 6 = 5) (_ : 10219 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10219 :=
  absurd h6 (by decide)
private theorem exists_10220 (h6 : 10220 % 6 = 5) (_ : 10220 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10220 :=
  absurd h6 (by decide)
private theorem exists_10221 (h6 : 10221 % 6 = 5) (_ : 10221 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10221 :=
  absurd h6 (by decide)
private theorem exists_10222 (h6 : 10222 % 6 = 5) (_ : 10222 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10222 :=
  absurd h6 (by decide)
private theorem exists_10223 (_ : 10223 % 6 = 5) (_ : 10223 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10223 :=
  ⟨10141, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10224 (h6 : 10224 % 6 = 5) (_ : 10224 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10224 :=
  absurd h6 (by decide)
private theorem exists_10225 (h6 : 10225 % 6 = 5) (_ : 10225 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10225 :=
  absurd h6 (by decide)
private theorem exists_10226 (h6 : 10226 % 6 = 5) (_ : 10226 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10226 :=
  absurd h6 (by decide)
private theorem exists_10227 (h6 : 10227 % 6 = 5) (_ : 10227 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10227 :=
  absurd h6 (by decide)
private theorem exists_10228 (h6 : 10228 % 6 = 5) (_ : 10228 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10228 :=
  absurd h6 (by decide)
private theorem exists_10229 (_ : 10229 % 6 = 5) (_ : 10229 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10229 :=
  ⟨10111, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10230 (h6 : 10230 % 6 = 5) (_ : 10230 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10230 :=
  absurd h6 (by decide)
private theorem exists_10231 (h6 : 10231 % 6 = 5) (_ : 10231 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10231 :=
  absurd h6 (by decide)
private theorem exists_10232 (h6 : 10232 % 6 = 5) (_ : 10232 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10232 :=
  absurd h6 (by decide)
private theorem exists_10233 (h6 : 10233 % 6 = 5) (_ : 10233 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10233 :=
  absurd h6 (by decide)
private theorem exists_10234 (h6 : 10234 % 6 = 5) (_ : 10234 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10234 :=
  absurd h6 (by decide)
private theorem exists_10235 (_ : 10235 % 6 = 5) (h5 : 10235 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10235 :=
  absurd (by decide) h5
private theorem exists_10236 (h6 : 10236 % 6 = 5) (_ : 10236 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10236 :=
  absurd h6 (by decide)
private theorem exists_10237 (h6 : 10237 % 6 = 5) (_ : 10237 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10237 :=
  absurd h6 (by decide)
private theorem exists_10238 (h6 : 10238 % 6 = 5) (_ : 10238 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10238 :=
  absurd h6 (by decide)
private theorem exists_10239 (h6 : 10239 % 6 = 5) (_ : 10239 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10239 :=
  absurd h6 (by decide)
private theorem exists_10240 (h6 : 10240 % 6 = 5) (_ : 10240 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10240 :=
  absurd h6 (by decide)
private theorem exists_10241 (_ : 10241 % 6 = 5) (_ : 10241 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10241 :=
  ⟨10159, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10242 (h6 : 10242 % 6 = 5) (_ : 10242 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10242 :=
  absurd h6 (by decide)
private theorem exists_10243 (h6 : 10243 % 6 = 5) (_ : 10243 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10243 :=
  absurd h6 (by decide)
private theorem exists_10244 (h6 : 10244 % 6 = 5) (_ : 10244 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10244 :=
  absurd h6 (by decide)
private theorem exists_10245 (h6 : 10245 % 6 = 5) (_ : 10245 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10245 :=
  absurd h6 (by decide)
private theorem exists_10246 (h6 : 10246 % 6 = 5) (_ : 10246 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10246 :=
  absurd h6 (by decide)
private theorem exists_10247 (_ : 10247 % 6 = 5) (_ : 10247 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10247 :=
  ⟨10141, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10248 (h6 : 10248 % 6 = 5) (_ : 10248 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10248 :=
  absurd h6 (by decide)
private theorem exists_10249 (h6 : 10249 % 6 = 5) (_ : 10249 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10249 :=
  absurd h6 (by decide)
private theorem exists_10250 (h6 : 10250 % 6 = 5) (_ : 10250 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10250 :=
  absurd h6 (by decide)
private theorem exists_10251 (h6 : 10251 % 6 = 5) (_ : 10251 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10251 :=
  absurd h6 (by decide)
private theorem exists_10252 (h6 : 10252 % 6 = 5) (_ : 10252 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10252 :=
  absurd h6 (by decide)
private theorem exists_10253 (_ : 10253 % 6 = 5) (_ : 10253 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10253 :=
  ⟨10159, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10254 (h6 : 10254 % 6 = 5) (_ : 10254 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10254 :=
  absurd h6 (by decide)
private theorem exists_10255 (h6 : 10255 % 6 = 5) (_ : 10255 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10255 :=
  absurd h6 (by decide)
private theorem exists_10256 (h6 : 10256 % 6 = 5) (_ : 10256 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10256 :=
  absurd h6 (by decide)
private theorem exists_10257 (h6 : 10257 % 6 = 5) (_ : 10257 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10257 :=
  absurd h6 (by decide)
private theorem exists_10258 (h6 : 10258 % 6 = 5) (_ : 10258 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10258 :=
  absurd h6 (by decide)
private theorem exists_10259 (_ : 10259 % 6 = 5) (_ : 10259 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10259 :=
  ⟨10177, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10260 (h6 : 10260 % 6 = 5) (_ : 10260 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10260 :=
  absurd h6 (by decide)
private theorem exists_10261 (h6 : 10261 % 6 = 5) (_ : 10261 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10261 :=
  absurd h6 (by decide)
private theorem exists_10262 (h6 : 10262 % 6 = 5) (_ : 10262 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10262 :=
  absurd h6 (by decide)
private theorem exists_10263 (h6 : 10263 % 6 = 5) (_ : 10263 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10263 :=
  absurd h6 (by decide)
private theorem exists_10264 (h6 : 10264 % 6 = 5) (_ : 10264 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10264 :=
  absurd h6 (by decide)
private theorem exists_10265 (_ : 10265 % 6 = 5) (h5 : 10265 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10265 :=
  absurd (by decide) h5
private theorem exists_10266 (h6 : 10266 % 6 = 5) (_ : 10266 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10266 :=
  absurd h6 (by decide)
private theorem exists_10267 (h6 : 10267 % 6 = 5) (_ : 10267 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10267 :=
  absurd h6 (by decide)
private theorem exists_10268 (h6 : 10268 % 6 = 5) (_ : 10268 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10268 :=
  absurd h6 (by decide)
private theorem exists_10269 (h6 : 10269 % 6 = 5) (_ : 10269 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10269 :=
  absurd h6 (by decide)
private theorem exists_10270 (h6 : 10270 % 6 = 5) (_ : 10270 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10270 :=
  absurd h6 (by decide)
private theorem exists_10271 (_ : 10271 % 6 = 5) (_ : 10271 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10271 :=
  ⟨10177, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10272 (h6 : 10272 % 6 = 5) (_ : 10272 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10272 :=
  absurd h6 (by decide)
private theorem exists_10273 (h6 : 10273 % 6 = 5) (_ : 10273 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10273 :=
  absurd h6 (by decide)
private theorem exists_10274 (h6 : 10274 % 6 = 5) (_ : 10274 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10274 :=
  absurd h6 (by decide)
private theorem exists_10275 (h6 : 10275 % 6 = 5) (_ : 10275 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10275 :=
  absurd h6 (by decide)
private theorem exists_10276 (h6 : 10276 % 6 = 5) (_ : 10276 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10276 :=
  absurd h6 (by decide)
private theorem exists_10277 (_ : 10277 % 6 = 5) (_ : 10277 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10277 :=
  ⟨10159, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10278 (h6 : 10278 % 6 = 5) (_ : 10278 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10278 :=
  absurd h6 (by decide)
private theorem exists_10279 (h6 : 10279 % 6 = 5) (_ : 10279 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10279 :=
  absurd h6 (by decide)
private theorem exists_10280 (h6 : 10280 % 6 = 5) (_ : 10280 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10280 :=
  absurd h6 (by decide)
private theorem exists_10281 (h6 : 10281 % 6 = 5) (_ : 10281 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10281 :=
  absurd h6 (by decide)
private theorem exists_10282 (h6 : 10282 % 6 = 5) (_ : 10282 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10282 :=
  absurd h6 (by decide)
private theorem exists_10283 (_ : 10283 % 6 = 5) (_ : 10283 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10283 :=
  ⟨10177, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10284 (h6 : 10284 % 6 = 5) (_ : 10284 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10284 :=
  absurd h6 (by decide)
private theorem exists_10285 (h6 : 10285 % 6 = 5) (_ : 10285 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10285 :=
  absurd h6 (by decide)
private theorem exists_10286 (h6 : 10286 % 6 = 5) (_ : 10286 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10286 :=
  absurd h6 (by decide)
private theorem exists_10287 (h6 : 10287 % 6 = 5) (_ : 10287 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10287 :=
  absurd h6 (by decide)
private theorem exists_10288 (h6 : 10288 % 6 = 5) (_ : 10288 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10288 :=
  absurd h6 (by decide)
private theorem exists_10289 (_ : 10289 % 6 = 5) (_ : 10289 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10289 :=
  ⟨10111, 89, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10290 (h6 : 10290 % 6 = 5) (_ : 10290 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10290 :=
  absurd h6 (by decide)
private theorem exists_10291 (h6 : 10291 % 6 = 5) (_ : 10291 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10291 :=
  absurd h6 (by decide)
private theorem exists_10292 (h6 : 10292 % 6 = 5) (_ : 10292 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10292 :=
  absurd h6 (by decide)
private theorem exists_10293 (h6 : 10293 % 6 = 5) (_ : 10293 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10293 :=
  absurd h6 (by decide)
private theorem exists_10294 (h6 : 10294 % 6 = 5) (_ : 10294 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10294 :=
  absurd h6 (by decide)
private theorem exists_10295 (_ : 10295 % 6 = 5) (h5 : 10295 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10295 :=
  absurd (by decide) h5
private theorem exists_10296 (h6 : 10296 % 6 = 5) (_ : 10296 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10296 :=
  absurd h6 (by decide)
private theorem exists_10297 (h6 : 10297 % 6 = 5) (_ : 10297 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10297 :=
  absurd h6 (by decide)
private theorem exists_10298 (h6 : 10298 % 6 = 5) (_ : 10298 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10298 :=
  absurd h6 (by decide)
private theorem exists_10299 (h6 : 10299 % 6 = 5) (_ : 10299 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10299 :=
  absurd h6 (by decide)
private theorem exists_10300 (h6 : 10300 % 6 = 5) (_ : 10300 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10300 :=
  absurd h6 (by decide)
private theorem exists_10301 (_ : 10301 % 6 = 5) (_ : 10301 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10301 :=
  ⟨10159, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10302 (h6 : 10302 % 6 = 5) (_ : 10302 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10302 :=
  absurd h6 (by decide)
private theorem exists_10303 (h6 : 10303 % 6 = 5) (_ : 10303 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10303 :=
  absurd h6 (by decide)
private theorem exists_10304 (h6 : 10304 % 6 = 5) (_ : 10304 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10304 :=
  absurd h6 (by decide)
private theorem exists_10305 (h6 : 10305 % 6 = 5) (_ : 10305 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10305 :=
  absurd h6 (by decide)
private theorem exists_10306 (h6 : 10306 % 6 = 5) (_ : 10306 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10306 :=
  absurd h6 (by decide)
private theorem exists_10307 (_ : 10307 % 6 = 5) (_ : 10307 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10307 :=
  ⟨10141, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10308 (h6 : 10308 % 6 = 5) (_ : 10308 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10308 :=
  absurd h6 (by decide)
private theorem exists_10309 (h6 : 10309 % 6 = 5) (_ : 10309 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10309 :=
  absurd h6 (by decide)
private theorem exists_10310 (h6 : 10310 % 6 = 5) (_ : 10310 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10310 :=
  absurd h6 (by decide)
private theorem exists_10311 (h6 : 10311 % 6 = 5) (_ : 10311 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10311 :=
  absurd h6 (by decide)
private theorem exists_10312 (h6 : 10312 % 6 = 5) (_ : 10312 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10312 :=
  absurd h6 (by decide)
private theorem exists_10313 (_ : 10313 % 6 = 5) (_ : 10313 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10313 :=
  ⟨10111, 101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10314 (h6 : 10314 % 6 = 5) (_ : 10314 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10314 :=
  absurd h6 (by decide)
private theorem exists_10315 (h6 : 10315 % 6 = 5) (_ : 10315 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10315 :=
  absurd h6 (by decide)
private theorem exists_10316 (h6 : 10316 % 6 = 5) (_ : 10316 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10316 :=
  absurd h6 (by decide)
private theorem exists_10317 (h6 : 10317 % 6 = 5) (_ : 10317 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10317 :=
  absurd h6 (by decide)
private theorem exists_10318 (h6 : 10318 % 6 = 5) (_ : 10318 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10318 :=
  absurd h6 (by decide)
private theorem exists_10319 (_ : 10319 % 6 = 5) (_ : 10319 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10319 :=
  ⟨10177, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10320 (h6 : 10320 % 6 = 5) (_ : 10320 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10320 :=
  absurd h6 (by decide)
private theorem exists_10321 (h6 : 10321 % 6 = 5) (_ : 10321 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10321 :=
  absurd h6 (by decide)
private theorem exists_10322 (h6 : 10322 % 6 = 5) (_ : 10322 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10322 :=
  absurd h6 (by decide)
private theorem exists_10323 (h6 : 10323 % 6 = 5) (_ : 10323 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10323 :=
  absurd h6 (by decide)
private theorem exists_10324 (h6 : 10324 % 6 = 5) (_ : 10324 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10324 :=
  absurd h6 (by decide)
private theorem exists_10325 (_ : 10325 % 6 = 5) (h5 : 10325 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10325 :=
  absurd (by decide) h5
private theorem exists_10326 (h6 : 10326 % 6 = 5) (_ : 10326 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10326 :=
  absurd h6 (by decide)
private theorem exists_10327 (h6 : 10327 % 6 = 5) (_ : 10327 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10327 :=
  absurd h6 (by decide)
private theorem exists_10328 (h6 : 10328 % 6 = 5) (_ : 10328 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10328 :=
  absurd h6 (by decide)
private theorem exists_10329 (h6 : 10329 % 6 = 5) (_ : 10329 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10329 :=
  absurd h6 (by decide)
private theorem exists_10330 (h6 : 10330 % 6 = 5) (_ : 10330 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10330 :=
  absurd h6 (by decide)
private theorem exists_10331 (_ : 10331 % 6 = 5) (_ : 10331 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10331 :=
  ⟨10069, 131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10332 (h6 : 10332 % 6 = 5) (_ : 10332 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10332 :=
  absurd h6 (by decide)
private theorem exists_10333 (h6 : 10333 % 6 = 5) (_ : 10333 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10333 :=
  absurd h6 (by decide)
private theorem exists_10334 (h6 : 10334 % 6 = 5) (_ : 10334 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10334 :=
  absurd h6 (by decide)
private theorem exists_10335 (h6 : 10335 % 6 = 5) (_ : 10335 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10335 :=
  absurd h6 (by decide)
private theorem exists_10336 (h6 : 10336 % 6 = 5) (_ : 10336 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10336 :=
  absurd h6 (by decide)
private theorem exists_10337 (_ : 10337 % 6 = 5) (_ : 10337 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10337 :=
  ⟨10243, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10338 (h6 : 10338 % 6 = 5) (_ : 10338 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10338 :=
  absurd h6 (by decide)
private theorem exists_10339 (h6 : 10339 % 6 = 5) (_ : 10339 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10339 :=
  absurd h6 (by decide)
private theorem exists_10340 (h6 : 10340 % 6 = 5) (_ : 10340 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10340 :=
  absurd h6 (by decide)
private theorem exists_10341 (h6 : 10341 % 6 = 5) (_ : 10341 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10341 :=
  absurd h6 (by decide)
private theorem exists_10342 (h6 : 10342 % 6 = 5) (_ : 10342 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10342 :=
  absurd h6 (by decide)
private theorem exists_10343 (_ : 10343 % 6 = 5) (_ : 10343 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10343 :=
  ⟨10177, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10344 (h6 : 10344 % 6 = 5) (_ : 10344 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10344 :=
  absurd h6 (by decide)
private theorem exists_10345 (h6 : 10345 % 6 = 5) (_ : 10345 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10345 :=
  absurd h6 (by decide)
private theorem exists_10346 (h6 : 10346 % 6 = 5) (_ : 10346 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10346 :=
  absurd h6 (by decide)
private theorem exists_10347 (h6 : 10347 % 6 = 5) (_ : 10347 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10347 :=
  absurd h6 (by decide)
private theorem exists_10348 (h6 : 10348 % 6 = 5) (_ : 10348 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10348 :=
  absurd h6 (by decide)
private theorem exists_10349 (_ : 10349 % 6 = 5) (_ : 10349 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10349 :=
  ⟨10267, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10350 (h6 : 10350 % 6 = 5) (_ : 10350 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10350 :=
  absurd h6 (by decide)
private theorem exists_10351 (h6 : 10351 % 6 = 5) (_ : 10351 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10351 :=
  absurd h6 (by decide)
private theorem exists_10352 (h6 : 10352 % 6 = 5) (_ : 10352 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10352 :=
  absurd h6 (by decide)
private theorem exists_10353 (h6 : 10353 % 6 = 5) (_ : 10353 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10353 :=
  absurd h6 (by decide)
private theorem exists_10354 (h6 : 10354 % 6 = 5) (_ : 10354 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10354 :=
  absurd h6 (by decide)
private theorem exists_10355 (_ : 10355 % 6 = 5) (h5 : 10355 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10355 :=
  absurd (by decide) h5
private theorem exists_10356 (h6 : 10356 % 6 = 5) (_ : 10356 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10356 :=
  absurd h6 (by decide)
private theorem exists_10357 (h6 : 10357 % 6 = 5) (_ : 10357 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10357 :=
  absurd h6 (by decide)
private theorem exists_10358 (h6 : 10358 % 6 = 5) (_ : 10358 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10358 :=
  absurd h6 (by decide)
private theorem exists_10359 (h6 : 10359 % 6 = 5) (_ : 10359 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10359 :=
  absurd h6 (by decide)
private theorem exists_10360 (h6 : 10360 % 6 = 5) (_ : 10360 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10360 :=
  absurd h6 (by decide)
private theorem exists_10361 (_ : 10361 % 6 = 5) (_ : 10361 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10361 :=
  ⟨10267, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10362 (h6 : 10362 % 6 = 5) (_ : 10362 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10362 :=
  absurd h6 (by decide)
private theorem exists_10363 (h6 : 10363 % 6 = 5) (_ : 10363 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10363 :=
  absurd h6 (by decide)
private theorem exists_10364 (h6 : 10364 % 6 = 5) (_ : 10364 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10364 :=
  absurd h6 (by decide)
private theorem exists_10365 (h6 : 10365 % 6 = 5) (_ : 10365 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10365 :=
  absurd h6 (by decide)
private theorem exists_10366 (h6 : 10366 % 6 = 5) (_ : 10366 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10366 :=
  absurd h6 (by decide)
private theorem exists_10367 (_ : 10367 % 6 = 5) (_ : 10367 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10367 :=
  ⟨10273, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10368 (h6 : 10368 % 6 = 5) (_ : 10368 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10368 :=
  absurd h6 (by decide)
private theorem exists_10369 (h6 : 10369 % 6 = 5) (_ : 10369 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10369 :=
  absurd h6 (by decide)
private theorem exists_10370 (h6 : 10370 % 6 = 5) (_ : 10370 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10370 :=
  absurd h6 (by decide)
private theorem exists_10371 (h6 : 10371 % 6 = 5) (_ : 10371 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10371 :=
  absurd h6 (by decide)
private theorem exists_10372 (h6 : 10372 % 6 = 5) (_ : 10372 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10372 :=
  absurd h6 (by decide)
private theorem exists_10373 (_ : 10373 % 6 = 5) (_ : 10373 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10373 :=
  ⟨10267, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10374 (h6 : 10374 % 6 = 5) (_ : 10374 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10374 :=
  absurd h6 (by decide)
private theorem exists_10375 (h6 : 10375 % 6 = 5) (_ : 10375 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10375 :=
  absurd h6 (by decide)
private theorem exists_10376 (h6 : 10376 % 6 = 5) (_ : 10376 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10376 :=
  absurd h6 (by decide)
private theorem exists_10377 (h6 : 10377 % 6 = 5) (_ : 10377 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10377 :=
  absurd h6 (by decide)
private theorem exists_10378 (h6 : 10378 % 6 = 5) (_ : 10378 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10378 :=
  absurd h6 (by decide)
private theorem exists_10379 (_ : 10379 % 6 = 5) (_ : 10379 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10379 :=
  ⟨10273, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10380 (h6 : 10380 % 6 = 5) (_ : 10380 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10380 :=
  absurd h6 (by decide)
private theorem exists_10381 (h6 : 10381 % 6 = 5) (_ : 10381 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10381 :=
  absurd h6 (by decide)
private theorem exists_10382 (h6 : 10382 % 6 = 5) (_ : 10382 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10382 :=
  absurd h6 (by decide)
private theorem exists_10383 (h6 : 10383 % 6 = 5) (_ : 10383 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10383 :=
  absurd h6 (by decide)
private theorem exists_10384 (h6 : 10384 % 6 = 5) (_ : 10384 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10384 :=
  absurd h6 (by decide)
private theorem exists_10385 (_ : 10385 % 6 = 5) (h5 : 10385 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10385 :=
  absurd (by decide) h5
private theorem exists_10386 (h6 : 10386 % 6 = 5) (_ : 10386 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10386 :=
  absurd h6 (by decide)
private theorem exists_10387 (h6 : 10387 % 6 = 5) (_ : 10387 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10387 :=
  absurd h6 (by decide)
private theorem exists_10388 (h6 : 10388 % 6 = 5) (_ : 10388 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10388 :=
  absurd h6 (by decide)
private theorem exists_10389 (h6 : 10389 % 6 = 5) (_ : 10389 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10389 :=
  absurd h6 (by decide)
private theorem exists_10390 (h6 : 10390 % 6 = 5) (_ : 10390 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10390 :=
  absurd h6 (by decide)
private theorem exists_10391 (_ : 10391 % 6 = 5) (_ : 10391 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10391 :=
  ⟨10273, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10392 (h6 : 10392 % 6 = 5) (_ : 10392 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10392 :=
  absurd h6 (by decide)
private theorem exists_10393 (h6 : 10393 % 6 = 5) (_ : 10393 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10393 :=
  absurd h6 (by decide)
private theorem exists_10394 (h6 : 10394 % 6 = 5) (_ : 10394 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10394 :=
  absurd h6 (by decide)
private theorem exists_10395 (h6 : 10395 % 6 = 5) (_ : 10395 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10395 :=
  absurd h6 (by decide)
private theorem exists_10396 (h6 : 10396 % 6 = 5) (_ : 10396 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10396 :=
  absurd h6 (by decide)
private theorem exists_10397 (_ : 10397 % 6 = 5) (_ : 10397 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10397 :=
  ⟨10303, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10398 (h6 : 10398 % 6 = 5) (_ : 10398 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10398 :=
  absurd h6 (by decide)
private theorem exists_10399 (h6 : 10399 % 6 = 5) (_ : 10399 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10399 :=
  absurd h6 (by decide)
private theorem exists_10400 (h6 : 10400 % 6 = 5) (_ : 10400 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10400 :=
  absurd h6 (by decide)
private theorem exists_10401 (h6 : 10401 % 6 = 5) (_ : 10401 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10401 :=
  absurd h6 (by decide)
private theorem exists_10402 (h6 : 10402 % 6 = 5) (_ : 10402 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10402 :=
  absurd h6 (by decide)
private theorem exists_10403 (_ : 10403 % 6 = 5) (_ : 10403 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10403 :=
  ⟨10321, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10404 (h6 : 10404 % 6 = 5) (_ : 10404 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10404 :=
  absurd h6 (by decide)
private theorem exists_10405 (h6 : 10405 % 6 = 5) (_ : 10405 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10405 :=
  absurd h6 (by decide)
private theorem exists_10406 (h6 : 10406 % 6 = 5) (_ : 10406 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10406 :=
  absurd h6 (by decide)
private theorem exists_10407 (h6 : 10407 % 6 = 5) (_ : 10407 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10407 :=
  absurd h6 (by decide)
private theorem exists_10408 (h6 : 10408 % 6 = 5) (_ : 10408 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10408 :=
  absurd h6 (by decide)
private theorem exists_10409 (_ : 10409 % 6 = 5) (_ : 10409 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10409 :=
  ⟨10303, 53, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10410 (h6 : 10410 % 6 = 5) (_ : 10410 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10410 :=
  absurd h6 (by decide)
private theorem exists_10411 (h6 : 10411 % 6 = 5) (_ : 10411 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10411 :=
  absurd h6 (by decide)
private theorem exists_10412 (h6 : 10412 % 6 = 5) (_ : 10412 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10412 :=
  absurd h6 (by decide)
private theorem exists_10413 (h6 : 10413 % 6 = 5) (_ : 10413 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10413 :=
  absurd h6 (by decide)
private theorem exists_10414 (h6 : 10414 % 6 = 5) (_ : 10414 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10414 :=
  absurd h6 (by decide)
private theorem exists_10415 (_ : 10415 % 6 = 5) (h5 : 10415 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10415 :=
  absurd (by decide) h5
private theorem exists_10416 (h6 : 10416 % 6 = 5) (_ : 10416 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10416 :=
  absurd h6 (by decide)
private theorem exists_10417 (h6 : 10417 % 6 = 5) (_ : 10417 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10417 :=
  absurd h6 (by decide)
private theorem exists_10418 (h6 : 10418 % 6 = 5) (_ : 10418 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10418 :=
  absurd h6 (by decide)
private theorem exists_10419 (h6 : 10419 % 6 = 5) (_ : 10419 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10419 :=
  absurd h6 (by decide)
private theorem exists_10420 (h6 : 10420 % 6 = 5) (_ : 10420 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10420 :=
  absurd h6 (by decide)
private theorem exists_10421 (_ : 10421 % 6 = 5) (_ : 10421 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10421 :=
  ⟨10303, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10422 (h6 : 10422 % 6 = 5) (_ : 10422 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10422 :=
  absurd h6 (by decide)
private theorem exists_10423 (h6 : 10423 % 6 = 5) (_ : 10423 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10423 :=
  absurd h6 (by decide)
private theorem exists_10424 (h6 : 10424 % 6 = 5) (_ : 10424 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10424 :=
  absurd h6 (by decide)
private theorem exists_10425 (h6 : 10425 % 6 = 5) (_ : 10425 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10425 :=
  absurd h6 (by decide)
private theorem exists_10426 (h6 : 10426 % 6 = 5) (_ : 10426 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10426 :=
  absurd h6 (by decide)
private theorem exists_10427 (_ : 10427 % 6 = 5) (_ : 10427 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10427 :=
  ⟨10333, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10428 (h6 : 10428 % 6 = 5) (_ : 10428 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10428 :=
  absurd h6 (by decide)
private theorem exists_10429 (h6 : 10429 % 6 = 5) (_ : 10429 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10429 :=
  absurd h6 (by decide)
private theorem exists_10430 (h6 : 10430 % 6 = 5) (_ : 10430 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10430 :=
  absurd h6 (by decide)
private theorem exists_10431 (h6 : 10431 % 6 = 5) (_ : 10431 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10431 :=
  absurd h6 (by decide)
private theorem exists_10432 (h6 : 10432 % 6 = 5) (_ : 10432 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10432 :=
  absurd h6 (by decide)
private theorem exists_10433 (_ : 10433 % 6 = 5) (_ : 10433 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10433 :=
  ⟨10267, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10434 (h6 : 10434 % 6 = 5) (_ : 10434 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10434 :=
  absurd h6 (by decide)
private theorem exists_10435 (h6 : 10435 % 6 = 5) (_ : 10435 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10435 :=
  absurd h6 (by decide)
private theorem exists_10436 (h6 : 10436 % 6 = 5) (_ : 10436 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10436 :=
  absurd h6 (by decide)
private theorem exists_10437 (h6 : 10437 % 6 = 5) (_ : 10437 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10437 :=
  absurd h6 (by decide)
private theorem exists_10438 (h6 : 10438 % 6 = 5) (_ : 10438 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10438 :=
  absurd h6 (by decide)
private theorem exists_10439 (_ : 10439 % 6 = 5) (_ : 10439 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10439 :=
  ⟨10357, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10440 (h6 : 10440 % 6 = 5) (_ : 10440 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10440 :=
  absurd h6 (by decide)
private theorem exists_10441 (h6 : 10441 % 6 = 5) (_ : 10441 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10441 :=
  absurd h6 (by decide)
private theorem exists_10442 (h6 : 10442 % 6 = 5) (_ : 10442 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10442 :=
  absurd h6 (by decide)
private theorem exists_10443 (h6 : 10443 % 6 = 5) (_ : 10443 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10443 :=
  absurd h6 (by decide)
private theorem exists_10444 (h6 : 10444 % 6 = 5) (_ : 10444 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10444 :=
  absurd h6 (by decide)
private theorem exists_10445 (_ : 10445 % 6 = 5) (h5 : 10445 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10445 :=
  absurd (by decide) h5
private theorem exists_10446 (h6 : 10446 % 6 = 5) (_ : 10446 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10446 :=
  absurd h6 (by decide)
private theorem exists_10447 (h6 : 10447 % 6 = 5) (_ : 10447 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10447 :=
  absurd h6 (by decide)
private theorem exists_10448 (h6 : 10448 % 6 = 5) (_ : 10448 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10448 :=
  absurd h6 (by decide)
private theorem exists_10449 (h6 : 10449 % 6 = 5) (_ : 10449 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10449 :=
  absurd h6 (by decide)
private theorem exists_10450 (h6 : 10450 % 6 = 5) (_ : 10450 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10450 :=
  absurd h6 (by decide)
private theorem exists_10451 (_ : 10451 % 6 = 5) (_ : 10451 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10451 :=
  ⟨10369, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10452 (h6 : 10452 % 6 = 5) (_ : 10452 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10452 :=
  absurd h6 (by decide)
private theorem exists_10453 (h6 : 10453 % 6 = 5) (_ : 10453 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10453 :=
  absurd h6 (by decide)
private theorem exists_10454 (h6 : 10454 % 6 = 5) (_ : 10454 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10454 :=
  absurd h6 (by decide)
private theorem exists_10455 (h6 : 10455 % 6 = 5) (_ : 10455 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10455 :=
  absurd h6 (by decide)
private theorem exists_10456 (h6 : 10456 % 6 = 5) (_ : 10456 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10456 :=
  absurd h6 (by decide)
private theorem exists_10457 (_ : 10457 % 6 = 5) (_ : 10457 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10457 :=
  ⟨10243, 107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10458 (h6 : 10458 % 6 = 5) (_ : 10458 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10458 :=
  absurd h6 (by decide)
private theorem exists_10459 (h6 : 10459 % 6 = 5) (_ : 10459 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10459 :=
  absurd h6 (by decide)
private theorem exists_10460 (h6 : 10460 % 6 = 5) (_ : 10460 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10460 :=
  absurd h6 (by decide)
private theorem exists_10461 (h6 : 10461 % 6 = 5) (_ : 10461 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10461 :=
  absurd h6 (by decide)
private theorem exists_10462 (h6 : 10462 % 6 = 5) (_ : 10462 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10462 :=
  absurd h6 (by decide)
private theorem exists_10463 (_ : 10463 % 6 = 5) (_ : 10463 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10463 :=
  ⟨10369, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10464 (h6 : 10464 % 6 = 5) (_ : 10464 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10464 :=
  absurd h6 (by decide)
private theorem exists_10465 (h6 : 10465 % 6 = 5) (_ : 10465 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10465 :=
  absurd h6 (by decide)
private theorem exists_10466 (h6 : 10466 % 6 = 5) (_ : 10466 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10466 :=
  absurd h6 (by decide)
private theorem exists_10467 (h6 : 10467 % 6 = 5) (_ : 10467 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10467 :=
  absurd h6 (by decide)
private theorem exists_10468 (h6 : 10468 % 6 = 5) (_ : 10468 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10468 :=
  absurd h6 (by decide)
private theorem exists_10469 (_ : 10469 % 6 = 5) (_ : 10469 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10469 :=
  ⟨10303, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10470 (h6 : 10470 % 6 = 5) (_ : 10470 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10470 :=
  absurd h6 (by decide)
private theorem exists_10471 (h6 : 10471 % 6 = 5) (_ : 10471 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10471 :=
  absurd h6 (by decide)
private theorem exists_10472 (h6 : 10472 % 6 = 5) (_ : 10472 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10472 :=
  absurd h6 (by decide)
private theorem exists_10473 (h6 : 10473 % 6 = 5) (_ : 10473 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10473 :=
  absurd h6 (by decide)
private theorem exists_10474 (h6 : 10474 % 6 = 5) (_ : 10474 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10474 :=
  absurd h6 (by decide)
private theorem exists_10475 (_ : 10475 % 6 = 5) (h5 : 10475 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10475 :=
  absurd (by decide) h5
private theorem exists_10476 (h6 : 10476 % 6 = 5) (_ : 10476 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10476 :=
  absurd h6 (by decide)
private theorem exists_10477 (h6 : 10477 % 6 = 5) (_ : 10477 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10477 :=
  absurd h6 (by decide)
private theorem exists_10478 (h6 : 10478 % 6 = 5) (_ : 10478 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10478 :=
  absurd h6 (by decide)
private theorem exists_10479 (h6 : 10479 % 6 = 5) (_ : 10479 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10479 :=
  absurd h6 (by decide)
private theorem exists_10480 (h6 : 10480 % 6 = 5) (_ : 10480 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10480 :=
  absurd h6 (by decide)
private theorem exists_10481 (_ : 10481 % 6 = 5) (_ : 10481 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10481 :=
  ⟨10399, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10482 (h6 : 10482 % 6 = 5) (_ : 10482 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10482 :=
  absurd h6 (by decide)
private theorem exists_10483 (h6 : 10483 % 6 = 5) (_ : 10483 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10483 :=
  absurd h6 (by decide)
private theorem exists_10484 (h6 : 10484 % 6 = 5) (_ : 10484 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10484 :=
  absurd h6 (by decide)
private theorem exists_10485 (h6 : 10485 % 6 = 5) (_ : 10485 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10485 :=
  absurd h6 (by decide)
private theorem exists_10486 (h6 : 10486 % 6 = 5) (_ : 10486 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10486 :=
  absurd h6 (by decide)
private theorem exists_10487 (_ : 10487 % 6 = 5) (_ : 10487 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10487 :=
  ⟨10369, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10488 (h6 : 10488 % 6 = 5) (_ : 10488 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10488 :=
  absurd h6 (by decide)
private theorem exists_10489 (h6 : 10489 % 6 = 5) (_ : 10489 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10489 :=
  absurd h6 (by decide)
private theorem exists_10490 (h6 : 10490 % 6 = 5) (_ : 10490 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10490 :=
  absurd h6 (by decide)
private theorem exists_10491 (h6 : 10491 % 6 = 5) (_ : 10491 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10491 :=
  absurd h6 (by decide)
private theorem exists_10492 (h6 : 10492 % 6 = 5) (_ : 10492 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10492 :=
  absurd h6 (by decide)
private theorem exists_10493 (_ : 10493 % 6 = 5) (_ : 10493 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10493 :=
  ⟨10399, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10494 (h6 : 10494 % 6 = 5) (_ : 10494 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10494 :=
  absurd h6 (by decide)
private theorem exists_10495 (h6 : 10495 % 6 = 5) (_ : 10495 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10495 :=
  absurd h6 (by decide)
private theorem exists_10496 (h6 : 10496 % 6 = 5) (_ : 10496 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10496 :=
  absurd h6 (by decide)
private theorem exists_10497 (h6 : 10497 % 6 = 5) (_ : 10497 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10497 :=
  absurd h6 (by decide)
private theorem exists_10498 (h6 : 10498 % 6 = 5) (_ : 10498 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10498 :=
  absurd h6 (by decide)
private theorem exists_10499 (_ : 10499 % 6 = 5) (_ : 10499 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10499 :=
  ⟨10357, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10500 (h6 : 10500 % 6 = 5) (_ : 10500 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10500 :=
  absurd h6 (by decide)
private theorem exists_10501 (h6 : 10501 % 6 = 5) (_ : 10501 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10501 :=
  absurd h6 (by decide)
private theorem exists_10502 (h6 : 10502 % 6 = 5) (_ : 10502 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10502 :=
  absurd h6 (by decide)
private theorem exists_10503 (h6 : 10503 % 6 = 5) (_ : 10503 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10503 :=
  absurd h6 (by decide)
private theorem exists_10504 (h6 : 10504 % 6 = 5) (_ : 10504 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10504 :=
  absurd h6 (by decide)
private theorem exists_10505 (_ : 10505 % 6 = 5) (h5 : 10505 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10505 :=
  absurd (by decide) h5
private theorem exists_10506 (h6 : 10506 % 6 = 5) (_ : 10506 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10506 :=
  absurd h6 (by decide)
private theorem exists_10507 (h6 : 10507 % 6 = 5) (_ : 10507 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10507 :=
  absurd h6 (by decide)
private theorem exists_10508 (h6 : 10508 % 6 = 5) (_ : 10508 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10508 :=
  absurd h6 (by decide)
private theorem exists_10509 (h6 : 10509 % 6 = 5) (_ : 10509 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10509 :=
  absurd h6 (by decide)
private theorem exists_10510 (h6 : 10510 % 6 = 5) (_ : 10510 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10510 :=
  absurd h6 (by decide)
private theorem exists_10511 (_ : 10511 % 6 = 5) (_ : 10511 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10511 :=
  ⟨10429, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10512 (h6 : 10512 % 6 = 5) (_ : 10512 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10512 :=
  absurd h6 (by decide)
private theorem exists_10513 (h6 : 10513 % 6 = 5) (_ : 10513 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10513 :=
  absurd h6 (by decide)
private theorem exists_10514 (h6 : 10514 % 6 = 5) (_ : 10514 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10514 :=
  absurd h6 (by decide)
private theorem exists_10515 (h6 : 10515 % 6 = 5) (_ : 10515 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10515 :=
  absurd h6 (by decide)
private theorem exists_10516 (h6 : 10516 % 6 = 5) (_ : 10516 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10516 :=
  absurd h6 (by decide)
private theorem exists_10517 (_ : 10517 % 6 = 5) (_ : 10517 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10517 :=
  ⟨10399, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10518 (h6 : 10518 % 6 = 5) (_ : 10518 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10518 :=
  absurd h6 (by decide)
private theorem exists_10519 (h6 : 10519 % 6 = 5) (_ : 10519 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10519 :=
  absurd h6 (by decide)
private theorem exists_10520 (h6 : 10520 % 6 = 5) (_ : 10520 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10520 :=
  absurd h6 (by decide)
private theorem exists_10521 (h6 : 10521 % 6 = 5) (_ : 10521 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10521 :=
  absurd h6 (by decide)
private theorem exists_10522 (h6 : 10522 % 6 = 5) (_ : 10522 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10522 :=
  absurd h6 (by decide)
private theorem exists_10523 (_ : 10523 % 6 = 5) (_ : 10523 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10523 :=
  ⟨10429, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10524 (h6 : 10524 % 6 = 5) (_ : 10524 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10524 :=
  absurd h6 (by decide)
private theorem exists_10525 (h6 : 10525 % 6 = 5) (_ : 10525 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10525 :=
  absurd h6 (by decide)
private theorem exists_10526 (h6 : 10526 % 6 = 5) (_ : 10526 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10526 :=
  absurd h6 (by decide)
private theorem exists_10527 (h6 : 10527 % 6 = 5) (_ : 10527 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10527 :=
  absurd h6 (by decide)
private theorem exists_10528 (h6 : 10528 % 6 = 5) (_ : 10528 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10528 :=
  absurd h6 (by decide)
private theorem exists_10529 (_ : 10529 % 6 = 5) (_ : 10529 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10529 :=
  ⟨10303, 113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10530 (h6 : 10530 % 6 = 5) (_ : 10530 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10530 :=
  absurd h6 (by decide)
private theorem exists_10531 (h6 : 10531 % 6 = 5) (_ : 10531 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10531 :=
  absurd h6 (by decide)
private theorem exists_10532 (h6 : 10532 % 6 = 5) (_ : 10532 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10532 :=
  absurd h6 (by decide)
private theorem exists_10533 (h6 : 10533 % 6 = 5) (_ : 10533 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10533 :=
  absurd h6 (by decide)
private theorem exists_10534 (h6 : 10534 % 6 = 5) (_ : 10534 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10534 :=
  absurd h6 (by decide)
private theorem exists_10535 (_ : 10535 % 6 = 5) (h5 : 10535 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10535 :=
  absurd (by decide) h5
private theorem exists_10536 (h6 : 10536 % 6 = 5) (_ : 10536 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10536 :=
  absurd h6 (by decide)
private theorem exists_10537 (h6 : 10537 % 6 = 5) (_ : 10537 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10537 :=
  absurd h6 (by decide)
private theorem exists_10538 (h6 : 10538 % 6 = 5) (_ : 10538 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10538 :=
  absurd h6 (by decide)
private theorem exists_10539 (h6 : 10539 % 6 = 5) (_ : 10539 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10539 :=
  absurd h6 (by decide)
private theorem exists_10540 (h6 : 10540 % 6 = 5) (_ : 10540 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10540 :=
  absurd h6 (by decide)
private theorem exists_10541 (_ : 10541 % 6 = 5) (_ : 10541 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10541 :=
  ⟨10459, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10542 (h6 : 10542 % 6 = 5) (_ : 10542 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10542 :=
  absurd h6 (by decide)
private theorem exists_10543 (h6 : 10543 % 6 = 5) (_ : 10543 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10543 :=
  absurd h6 (by decide)
private theorem exists_10544 (h6 : 10544 % 6 = 5) (_ : 10544 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10544 :=
  absurd h6 (by decide)
private theorem exists_10545 (h6 : 10545 % 6 = 5) (_ : 10545 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10545 :=
  absurd h6 (by decide)
private theorem exists_10546 (h6 : 10546 % 6 = 5) (_ : 10546 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10546 :=
  absurd h6 (by decide)
private theorem exists_10547 (_ : 10547 % 6 = 5) (_ : 10547 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10547 :=
  ⟨10453, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10548 (h6 : 10548 % 6 = 5) (_ : 10548 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10548 :=
  absurd h6 (by decide)
private theorem exists_10549 (h6 : 10549 % 6 = 5) (_ : 10549 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10549 :=
  absurd h6 (by decide)
private theorem exists_10550 (h6 : 10550 % 6 = 5) (_ : 10550 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10550 :=
  absurd h6 (by decide)
private theorem exists_10551 (h6 : 10551 % 6 = 5) (_ : 10551 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10551 :=
  absurd h6 (by decide)
private theorem exists_10552 (h6 : 10552 % 6 = 5) (_ : 10552 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10552 :=
  absurd h6 (by decide)
private theorem exists_10553 (_ : 10553 % 6 = 5) (_ : 10553 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10553 :=
  ⟨10459, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10554 (h6 : 10554 % 6 = 5) (_ : 10554 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10554 :=
  absurd h6 (by decide)
private theorem exists_10555 (h6 : 10555 % 6 = 5) (_ : 10555 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10555 :=
  absurd h6 (by decide)
private theorem exists_10556 (h6 : 10556 % 6 = 5) (_ : 10556 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10556 :=
  absurd h6 (by decide)
private theorem exists_10557 (h6 : 10557 % 6 = 5) (_ : 10557 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10557 :=
  absurd h6 (by decide)
private theorem exists_10558 (h6 : 10558 % 6 = 5) (_ : 10558 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10558 :=
  absurd h6 (by decide)
private theorem exists_10559 (_ : 10559 % 6 = 5) (_ : 10559 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10559 :=
  ⟨10477, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10560 (h6 : 10560 % 6 = 5) (_ : 10560 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10560 :=
  absurd h6 (by decide)
private theorem exists_10561 (h6 : 10561 % 6 = 5) (_ : 10561 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10561 :=
  absurd h6 (by decide)
private theorem exists_10562 (h6 : 10562 % 6 = 5) (_ : 10562 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10562 :=
  absurd h6 (by decide)
private theorem exists_10563 (h6 : 10563 % 6 = 5) (_ : 10563 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10563 :=
  absurd h6 (by decide)
private theorem exists_10564 (h6 : 10564 % 6 = 5) (_ : 10564 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10564 :=
  absurd h6 (by decide)
private theorem exists_10565 (_ : 10565 % 6 = 5) (h5 : 10565 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10565 :=
  absurd (by decide) h5
private theorem exists_10566 (h6 : 10566 % 6 = 5) (_ : 10566 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10566 :=
  absurd h6 (by decide)
private theorem exists_10567 (h6 : 10567 % 6 = 5) (_ : 10567 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10567 :=
  absurd h6 (by decide)
private theorem exists_10568 (h6 : 10568 % 6 = 5) (_ : 10568 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10568 :=
  absurd h6 (by decide)
private theorem exists_10569 (h6 : 10569 % 6 = 5) (_ : 10569 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10569 :=
  absurd h6 (by decide)
private theorem exists_10570 (h6 : 10570 % 6 = 5) (_ : 10570 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10570 :=
  absurd h6 (by decide)
private theorem exists_10571 (_ : 10571 % 6 = 5) (_ : 10571 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10571 :=
  ⟨10477, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10572 (h6 : 10572 % 6 = 5) (_ : 10572 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10572 :=
  absurd h6 (by decide)
private theorem exists_10573 (h6 : 10573 % 6 = 5) (_ : 10573 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10573 :=
  absurd h6 (by decide)
private theorem exists_10574 (h6 : 10574 % 6 = 5) (_ : 10574 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10574 :=
  absurd h6 (by decide)
private theorem exists_10575 (h6 : 10575 % 6 = 5) (_ : 10575 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10575 :=
  absurd h6 (by decide)
private theorem exists_10576 (h6 : 10576 % 6 = 5) (_ : 10576 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10576 :=
  absurd h6 (by decide)
private theorem exists_10577 (_ : 10577 % 6 = 5) (_ : 10577 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10577 :=
  ⟨10459, 59, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10578 (h6 : 10578 % 6 = 5) (_ : 10578 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10578 :=
  absurd h6 (by decide)
private theorem exists_10579 (h6 : 10579 % 6 = 5) (_ : 10579 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10579 :=
  absurd h6 (by decide)
private theorem exists_10580 (h6 : 10580 % 6 = 5) (_ : 10580 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10580 :=
  absurd h6 (by decide)
private theorem exists_10581 (h6 : 10581 % 6 = 5) (_ : 10581 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10581 :=
  absurd h6 (by decide)
private theorem exists_10582 (h6 : 10582 % 6 = 5) (_ : 10582 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10582 :=
  absurd h6 (by decide)
private theorem exists_10583 (_ : 10583 % 6 = 5) (_ : 10583 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10583 :=
  ⟨10501, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10584 (h6 : 10584 % 6 = 5) (_ : 10584 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10584 :=
  absurd h6 (by decide)
private theorem exists_10585 (h6 : 10585 % 6 = 5) (_ : 10585 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10585 :=
  absurd h6 (by decide)
private theorem exists_10586 (h6 : 10586 % 6 = 5) (_ : 10586 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10586 :=
  absurd h6 (by decide)
private theorem exists_10587 (h6 : 10587 % 6 = 5) (_ : 10587 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10587 :=
  absurd h6 (by decide)
private theorem exists_10588 (h6 : 10588 % 6 = 5) (_ : 10588 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10588 :=
  absurd h6 (by decide)
private theorem exists_10589 (_ : 10589 % 6 = 5) (_ : 10589 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10589 :=
  ⟨10243, 173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_10590 (h6 : 10590 % 6 = 5) (_ : 10590 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10590 :=
  absurd h6 (by decide)
private theorem exists_10591 (h6 : 10591 % 6 = 5) (_ : 10591 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10591 :=
  absurd h6 (by decide)
private theorem exists_10592 (h6 : 10592 % 6 = 5) (_ : 10592 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10592 :=
  absurd h6 (by decide)
private theorem exists_10593 (h6 : 10593 % 6 = 5) (_ : 10593 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10593 :=
  absurd h6 (by decide)
private theorem exists_10594 (h6 : 10594 % 6 = 5) (_ : 10594 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10594 :=
  absurd h6 (by decide)
private theorem exists_10595 (_ : 10595 % 6 = 5) (h5 : 10595 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10595 :=
  absurd (by decide) h5
private theorem exists_10596 (h6 : 10596 % 6 = 5) (_ : 10596 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10596 :=
  absurd h6 (by decide)
private theorem exists_10597 (h6 : 10597 % 6 = 5) (_ : 10597 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10597 :=
  absurd h6 (by decide)
private theorem exists_10598 (h6 : 10598 % 6 = 5) (_ : 10598 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10598 :=
  absurd h6 (by decide)
private theorem exists_10599 (h6 : 10599 % 6 = 5) (_ : 10599 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10599 :=
  absurd h6 (by decide)
private theorem exists_10600 (h6 : 10600 % 6 = 5) (_ : 10600 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10600 :=
  absurd h6 (by decide)
private theorem exists_10601 (_ : 10601 % 6 = 5) (_ : 10601 % 5 ≠ 0) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = 10601 :=
  ⟨10459, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_block_10002_10021 (n : ℕ) (hlo : 10002 ≤ n) (hhi : n ≤ 10021) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10002 h6 h5
  · exact exists_10003 h6 h5
  · exact exists_10004 h6 h5
  · exact exists_10005 h6 h5
  · exact exists_10006 h6 h5
  · exact exists_10007 h6 h5
  · exact exists_10008 h6 h5
  · exact exists_10009 h6 h5
  · exact exists_10010 h6 h5
  · exact exists_10011 h6 h5
  · exact exists_10012 h6 h5
  · exact exists_10013 h6 h5
  · exact exists_10014 h6 h5
  · exact exists_10015 h6 h5
  · exact exists_10016 h6 h5
  · exact exists_10017 h6 h5
  · exact exists_10018 h6 h5
  · exact exists_10019 h6 h5
  · exact exists_10020 h6 h5
  · exact exists_10021 h6 h5
private theorem exists_block_10022_10041 (n : ℕ) (hlo : 10022 ≤ n) (hhi : n ≤ 10041) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10022 h6 h5
  · exact exists_10023 h6 h5
  · exact exists_10024 h6 h5
  · exact exists_10025 h6 h5
  · exact exists_10026 h6 h5
  · exact exists_10027 h6 h5
  · exact exists_10028 h6 h5
  · exact exists_10029 h6 h5
  · exact exists_10030 h6 h5
  · exact exists_10031 h6 h5
  · exact exists_10032 h6 h5
  · exact exists_10033 h6 h5
  · exact exists_10034 h6 h5
  · exact exists_10035 h6 h5
  · exact exists_10036 h6 h5
  · exact exists_10037 h6 h5
  · exact exists_10038 h6 h5
  · exact exists_10039 h6 h5
  · exact exists_10040 h6 h5
  · exact exists_10041 h6 h5
private theorem exists_block_10042_10061 (n : ℕ) (hlo : 10042 ≤ n) (hhi : n ≤ 10061) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10042 h6 h5
  · exact exists_10043 h6 h5
  · exact exists_10044 h6 h5
  · exact exists_10045 h6 h5
  · exact exists_10046 h6 h5
  · exact exists_10047 h6 h5
  · exact exists_10048 h6 h5
  · exact exists_10049 h6 h5
  · exact exists_10050 h6 h5
  · exact exists_10051 h6 h5
  · exact exists_10052 h6 h5
  · exact exists_10053 h6 h5
  · exact exists_10054 h6 h5
  · exact exists_10055 h6 h5
  · exact exists_10056 h6 h5
  · exact exists_10057 h6 h5
  · exact exists_10058 h6 h5
  · exact exists_10059 h6 h5
  · exact exists_10060 h6 h5
  · exact exists_10061 h6 h5
private theorem exists_block_10062_10081 (n : ℕ) (hlo : 10062 ≤ n) (hhi : n ≤ 10081) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10062 h6 h5
  · exact exists_10063 h6 h5
  · exact exists_10064 h6 h5
  · exact exists_10065 h6 h5
  · exact exists_10066 h6 h5
  · exact exists_10067 h6 h5
  · exact exists_10068 h6 h5
  · exact exists_10069 h6 h5
  · exact exists_10070 h6 h5
  · exact exists_10071 h6 h5
  · exact exists_10072 h6 h5
  · exact exists_10073 h6 h5
  · exact exists_10074 h6 h5
  · exact exists_10075 h6 h5
  · exact exists_10076 h6 h5
  · exact exists_10077 h6 h5
  · exact exists_10078 h6 h5
  · exact exists_10079 h6 h5
  · exact exists_10080 h6 h5
  · exact exists_10081 h6 h5
private theorem exists_block_10082_10101 (n : ℕ) (hlo : 10082 ≤ n) (hhi : n ≤ 10101) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10082 h6 h5
  · exact exists_10083 h6 h5
  · exact exists_10084 h6 h5
  · exact exists_10085 h6 h5
  · exact exists_10086 h6 h5
  · exact exists_10087 h6 h5
  · exact exists_10088 h6 h5
  · exact exists_10089 h6 h5
  · exact exists_10090 h6 h5
  · exact exists_10091 h6 h5
  · exact exists_10092 h6 h5
  · exact exists_10093 h6 h5
  · exact exists_10094 h6 h5
  · exact exists_10095 h6 h5
  · exact exists_10096 h6 h5
  · exact exists_10097 h6 h5
  · exact exists_10098 h6 h5
  · exact exists_10099 h6 h5
  · exact exists_10100 h6 h5
  · exact exists_10101 h6 h5
private theorem exists_block_10102_10121 (n : ℕ) (hlo : 10102 ≤ n) (hhi : n ≤ 10121) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10102 h6 h5
  · exact exists_10103 h6 h5
  · exact exists_10104 h6 h5
  · exact exists_10105 h6 h5
  · exact exists_10106 h6 h5
  · exact exists_10107 h6 h5
  · exact exists_10108 h6 h5
  · exact exists_10109 h6 h5
  · exact exists_10110 h6 h5
  · exact exists_10111 h6 h5
  · exact exists_10112 h6 h5
  · exact exists_10113 h6 h5
  · exact exists_10114 h6 h5
  · exact exists_10115 h6 h5
  · exact exists_10116 h6 h5
  · exact exists_10117 h6 h5
  · exact exists_10118 h6 h5
  · exact exists_10119 h6 h5
  · exact exists_10120 h6 h5
  · exact exists_10121 h6 h5
private theorem exists_block_10122_10141 (n : ℕ) (hlo : 10122 ≤ n) (hhi : n ≤ 10141) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10122 h6 h5
  · exact exists_10123 h6 h5
  · exact exists_10124 h6 h5
  · exact exists_10125 h6 h5
  · exact exists_10126 h6 h5
  · exact exists_10127 h6 h5
  · exact exists_10128 h6 h5
  · exact exists_10129 h6 h5
  · exact exists_10130 h6 h5
  · exact exists_10131 h6 h5
  · exact exists_10132 h6 h5
  · exact exists_10133 h6 h5
  · exact exists_10134 h6 h5
  · exact exists_10135 h6 h5
  · exact exists_10136 h6 h5
  · exact exists_10137 h6 h5
  · exact exists_10138 h6 h5
  · exact exists_10139 h6 h5
  · exact exists_10140 h6 h5
  · exact exists_10141 h6 h5
private theorem exists_block_10142_10161 (n : ℕ) (hlo : 10142 ≤ n) (hhi : n ≤ 10161) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10142 h6 h5
  · exact exists_10143 h6 h5
  · exact exists_10144 h6 h5
  · exact exists_10145 h6 h5
  · exact exists_10146 h6 h5
  · exact exists_10147 h6 h5
  · exact exists_10148 h6 h5
  · exact exists_10149 h6 h5
  · exact exists_10150 h6 h5
  · exact exists_10151 h6 h5
  · exact exists_10152 h6 h5
  · exact exists_10153 h6 h5
  · exact exists_10154 h6 h5
  · exact exists_10155 h6 h5
  · exact exists_10156 h6 h5
  · exact exists_10157 h6 h5
  · exact exists_10158 h6 h5
  · exact exists_10159 h6 h5
  · exact exists_10160 h6 h5
  · exact exists_10161 h6 h5
private theorem exists_block_10162_10181 (n : ℕ) (hlo : 10162 ≤ n) (hhi : n ≤ 10181) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10162 h6 h5
  · exact exists_10163 h6 h5
  · exact exists_10164 h6 h5
  · exact exists_10165 h6 h5
  · exact exists_10166 h6 h5
  · exact exists_10167 h6 h5
  · exact exists_10168 h6 h5
  · exact exists_10169 h6 h5
  · exact exists_10170 h6 h5
  · exact exists_10171 h6 h5
  · exact exists_10172 h6 h5
  · exact exists_10173 h6 h5
  · exact exists_10174 h6 h5
  · exact exists_10175 h6 h5
  · exact exists_10176 h6 h5
  · exact exists_10177 h6 h5
  · exact exists_10178 h6 h5
  · exact exists_10179 h6 h5
  · exact exists_10180 h6 h5
  · exact exists_10181 h6 h5
private theorem exists_block_10182_10201 (n : ℕ) (hlo : 10182 ≤ n) (hhi : n ≤ 10201) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10182 h6 h5
  · exact exists_10183 h6 h5
  · exact exists_10184 h6 h5
  · exact exists_10185 h6 h5
  · exact exists_10186 h6 h5
  · exact exists_10187 h6 h5
  · exact exists_10188 h6 h5
  · exact exists_10189 h6 h5
  · exact exists_10190 h6 h5
  · exact exists_10191 h6 h5
  · exact exists_10192 h6 h5
  · exact exists_10193 h6 h5
  · exact exists_10194 h6 h5
  · exact exists_10195 h6 h5
  · exact exists_10196 h6 h5
  · exact exists_10197 h6 h5
  · exact exists_10198 h6 h5
  · exact exists_10199 h6 h5
  · exact exists_10200 h6 h5
  · exact exists_10201 h6 h5
private theorem exists_block_10202_10221 (n : ℕ) (hlo : 10202 ≤ n) (hhi : n ≤ 10221) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10202 h6 h5
  · exact exists_10203 h6 h5
  · exact exists_10204 h6 h5
  · exact exists_10205 h6 h5
  · exact exists_10206 h6 h5
  · exact exists_10207 h6 h5
  · exact exists_10208 h6 h5
  · exact exists_10209 h6 h5
  · exact exists_10210 h6 h5
  · exact exists_10211 h6 h5
  · exact exists_10212 h6 h5
  · exact exists_10213 h6 h5
  · exact exists_10214 h6 h5
  · exact exists_10215 h6 h5
  · exact exists_10216 h6 h5
  · exact exists_10217 h6 h5
  · exact exists_10218 h6 h5
  · exact exists_10219 h6 h5
  · exact exists_10220 h6 h5
  · exact exists_10221 h6 h5
private theorem exists_block_10222_10241 (n : ℕ) (hlo : 10222 ≤ n) (hhi : n ≤ 10241) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10222 h6 h5
  · exact exists_10223 h6 h5
  · exact exists_10224 h6 h5
  · exact exists_10225 h6 h5
  · exact exists_10226 h6 h5
  · exact exists_10227 h6 h5
  · exact exists_10228 h6 h5
  · exact exists_10229 h6 h5
  · exact exists_10230 h6 h5
  · exact exists_10231 h6 h5
  · exact exists_10232 h6 h5
  · exact exists_10233 h6 h5
  · exact exists_10234 h6 h5
  · exact exists_10235 h6 h5
  · exact exists_10236 h6 h5
  · exact exists_10237 h6 h5
  · exact exists_10238 h6 h5
  · exact exists_10239 h6 h5
  · exact exists_10240 h6 h5
  · exact exists_10241 h6 h5
private theorem exists_block_10242_10261 (n : ℕ) (hlo : 10242 ≤ n) (hhi : n ≤ 10261) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10242 h6 h5
  · exact exists_10243 h6 h5
  · exact exists_10244 h6 h5
  · exact exists_10245 h6 h5
  · exact exists_10246 h6 h5
  · exact exists_10247 h6 h5
  · exact exists_10248 h6 h5
  · exact exists_10249 h6 h5
  · exact exists_10250 h6 h5
  · exact exists_10251 h6 h5
  · exact exists_10252 h6 h5
  · exact exists_10253 h6 h5
  · exact exists_10254 h6 h5
  · exact exists_10255 h6 h5
  · exact exists_10256 h6 h5
  · exact exists_10257 h6 h5
  · exact exists_10258 h6 h5
  · exact exists_10259 h6 h5
  · exact exists_10260 h6 h5
  · exact exists_10261 h6 h5
private theorem exists_block_10262_10281 (n : ℕ) (hlo : 10262 ≤ n) (hhi : n ≤ 10281) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10262 h6 h5
  · exact exists_10263 h6 h5
  · exact exists_10264 h6 h5
  · exact exists_10265 h6 h5
  · exact exists_10266 h6 h5
  · exact exists_10267 h6 h5
  · exact exists_10268 h6 h5
  · exact exists_10269 h6 h5
  · exact exists_10270 h6 h5
  · exact exists_10271 h6 h5
  · exact exists_10272 h6 h5
  · exact exists_10273 h6 h5
  · exact exists_10274 h6 h5
  · exact exists_10275 h6 h5
  · exact exists_10276 h6 h5
  · exact exists_10277 h6 h5
  · exact exists_10278 h6 h5
  · exact exists_10279 h6 h5
  · exact exists_10280 h6 h5
  · exact exists_10281 h6 h5
private theorem exists_block_10282_10301 (n : ℕ) (hlo : 10282 ≤ n) (hhi : n ≤ 10301) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10282 h6 h5
  · exact exists_10283 h6 h5
  · exact exists_10284 h6 h5
  · exact exists_10285 h6 h5
  · exact exists_10286 h6 h5
  · exact exists_10287 h6 h5
  · exact exists_10288 h6 h5
  · exact exists_10289 h6 h5
  · exact exists_10290 h6 h5
  · exact exists_10291 h6 h5
  · exact exists_10292 h6 h5
  · exact exists_10293 h6 h5
  · exact exists_10294 h6 h5
  · exact exists_10295 h6 h5
  · exact exists_10296 h6 h5
  · exact exists_10297 h6 h5
  · exact exists_10298 h6 h5
  · exact exists_10299 h6 h5
  · exact exists_10300 h6 h5
  · exact exists_10301 h6 h5
private theorem exists_block_10302_10321 (n : ℕ) (hlo : 10302 ≤ n) (hhi : n ≤ 10321) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10302 h6 h5
  · exact exists_10303 h6 h5
  · exact exists_10304 h6 h5
  · exact exists_10305 h6 h5
  · exact exists_10306 h6 h5
  · exact exists_10307 h6 h5
  · exact exists_10308 h6 h5
  · exact exists_10309 h6 h5
  · exact exists_10310 h6 h5
  · exact exists_10311 h6 h5
  · exact exists_10312 h6 h5
  · exact exists_10313 h6 h5
  · exact exists_10314 h6 h5
  · exact exists_10315 h6 h5
  · exact exists_10316 h6 h5
  · exact exists_10317 h6 h5
  · exact exists_10318 h6 h5
  · exact exists_10319 h6 h5
  · exact exists_10320 h6 h5
  · exact exists_10321 h6 h5
private theorem exists_block_10322_10341 (n : ℕ) (hlo : 10322 ≤ n) (hhi : n ≤ 10341) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10322 h6 h5
  · exact exists_10323 h6 h5
  · exact exists_10324 h6 h5
  · exact exists_10325 h6 h5
  · exact exists_10326 h6 h5
  · exact exists_10327 h6 h5
  · exact exists_10328 h6 h5
  · exact exists_10329 h6 h5
  · exact exists_10330 h6 h5
  · exact exists_10331 h6 h5
  · exact exists_10332 h6 h5
  · exact exists_10333 h6 h5
  · exact exists_10334 h6 h5
  · exact exists_10335 h6 h5
  · exact exists_10336 h6 h5
  · exact exists_10337 h6 h5
  · exact exists_10338 h6 h5
  · exact exists_10339 h6 h5
  · exact exists_10340 h6 h5
  · exact exists_10341 h6 h5
private theorem exists_block_10342_10361 (n : ℕ) (hlo : 10342 ≤ n) (hhi : n ≤ 10361) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10342 h6 h5
  · exact exists_10343 h6 h5
  · exact exists_10344 h6 h5
  · exact exists_10345 h6 h5
  · exact exists_10346 h6 h5
  · exact exists_10347 h6 h5
  · exact exists_10348 h6 h5
  · exact exists_10349 h6 h5
  · exact exists_10350 h6 h5
  · exact exists_10351 h6 h5
  · exact exists_10352 h6 h5
  · exact exists_10353 h6 h5
  · exact exists_10354 h6 h5
  · exact exists_10355 h6 h5
  · exact exists_10356 h6 h5
  · exact exists_10357 h6 h5
  · exact exists_10358 h6 h5
  · exact exists_10359 h6 h5
  · exact exists_10360 h6 h5
  · exact exists_10361 h6 h5
private theorem exists_block_10362_10381 (n : ℕ) (hlo : 10362 ≤ n) (hhi : n ≤ 10381) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10362 h6 h5
  · exact exists_10363 h6 h5
  · exact exists_10364 h6 h5
  · exact exists_10365 h6 h5
  · exact exists_10366 h6 h5
  · exact exists_10367 h6 h5
  · exact exists_10368 h6 h5
  · exact exists_10369 h6 h5
  · exact exists_10370 h6 h5
  · exact exists_10371 h6 h5
  · exact exists_10372 h6 h5
  · exact exists_10373 h6 h5
  · exact exists_10374 h6 h5
  · exact exists_10375 h6 h5
  · exact exists_10376 h6 h5
  · exact exists_10377 h6 h5
  · exact exists_10378 h6 h5
  · exact exists_10379 h6 h5
  · exact exists_10380 h6 h5
  · exact exists_10381 h6 h5
private theorem exists_block_10382_10401 (n : ℕ) (hlo : 10382 ≤ n) (hhi : n ≤ 10401) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10382 h6 h5
  · exact exists_10383 h6 h5
  · exact exists_10384 h6 h5
  · exact exists_10385 h6 h5
  · exact exists_10386 h6 h5
  · exact exists_10387 h6 h5
  · exact exists_10388 h6 h5
  · exact exists_10389 h6 h5
  · exact exists_10390 h6 h5
  · exact exists_10391 h6 h5
  · exact exists_10392 h6 h5
  · exact exists_10393 h6 h5
  · exact exists_10394 h6 h5
  · exact exists_10395 h6 h5
  · exact exists_10396 h6 h5
  · exact exists_10397 h6 h5
  · exact exists_10398 h6 h5
  · exact exists_10399 h6 h5
  · exact exists_10400 h6 h5
  · exact exists_10401 h6 h5
private theorem exists_block_10402_10421 (n : ℕ) (hlo : 10402 ≤ n) (hhi : n ≤ 10421) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10402 h6 h5
  · exact exists_10403 h6 h5
  · exact exists_10404 h6 h5
  · exact exists_10405 h6 h5
  · exact exists_10406 h6 h5
  · exact exists_10407 h6 h5
  · exact exists_10408 h6 h5
  · exact exists_10409 h6 h5
  · exact exists_10410 h6 h5
  · exact exists_10411 h6 h5
  · exact exists_10412 h6 h5
  · exact exists_10413 h6 h5
  · exact exists_10414 h6 h5
  · exact exists_10415 h6 h5
  · exact exists_10416 h6 h5
  · exact exists_10417 h6 h5
  · exact exists_10418 h6 h5
  · exact exists_10419 h6 h5
  · exact exists_10420 h6 h5
  · exact exists_10421 h6 h5
private theorem exists_block_10422_10441 (n : ℕ) (hlo : 10422 ≤ n) (hhi : n ≤ 10441) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10422 h6 h5
  · exact exists_10423 h6 h5
  · exact exists_10424 h6 h5
  · exact exists_10425 h6 h5
  · exact exists_10426 h6 h5
  · exact exists_10427 h6 h5
  · exact exists_10428 h6 h5
  · exact exists_10429 h6 h5
  · exact exists_10430 h6 h5
  · exact exists_10431 h6 h5
  · exact exists_10432 h6 h5
  · exact exists_10433 h6 h5
  · exact exists_10434 h6 h5
  · exact exists_10435 h6 h5
  · exact exists_10436 h6 h5
  · exact exists_10437 h6 h5
  · exact exists_10438 h6 h5
  · exact exists_10439 h6 h5
  · exact exists_10440 h6 h5
  · exact exists_10441 h6 h5
private theorem exists_block_10442_10461 (n : ℕ) (hlo : 10442 ≤ n) (hhi : n ≤ 10461) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10442 h6 h5
  · exact exists_10443 h6 h5
  · exact exists_10444 h6 h5
  · exact exists_10445 h6 h5
  · exact exists_10446 h6 h5
  · exact exists_10447 h6 h5
  · exact exists_10448 h6 h5
  · exact exists_10449 h6 h5
  · exact exists_10450 h6 h5
  · exact exists_10451 h6 h5
  · exact exists_10452 h6 h5
  · exact exists_10453 h6 h5
  · exact exists_10454 h6 h5
  · exact exists_10455 h6 h5
  · exact exists_10456 h6 h5
  · exact exists_10457 h6 h5
  · exact exists_10458 h6 h5
  · exact exists_10459 h6 h5
  · exact exists_10460 h6 h5
  · exact exists_10461 h6 h5
private theorem exists_block_10462_10481 (n : ℕ) (hlo : 10462 ≤ n) (hhi : n ≤ 10481) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10462 h6 h5
  · exact exists_10463 h6 h5
  · exact exists_10464 h6 h5
  · exact exists_10465 h6 h5
  · exact exists_10466 h6 h5
  · exact exists_10467 h6 h5
  · exact exists_10468 h6 h5
  · exact exists_10469 h6 h5
  · exact exists_10470 h6 h5
  · exact exists_10471 h6 h5
  · exact exists_10472 h6 h5
  · exact exists_10473 h6 h5
  · exact exists_10474 h6 h5
  · exact exists_10475 h6 h5
  · exact exists_10476 h6 h5
  · exact exists_10477 h6 h5
  · exact exists_10478 h6 h5
  · exact exists_10479 h6 h5
  · exact exists_10480 h6 h5
  · exact exists_10481 h6 h5
private theorem exists_block_10482_10501 (n : ℕ) (hlo : 10482 ≤ n) (hhi : n ≤ 10501) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10482 h6 h5
  · exact exists_10483 h6 h5
  · exact exists_10484 h6 h5
  · exact exists_10485 h6 h5
  · exact exists_10486 h6 h5
  · exact exists_10487 h6 h5
  · exact exists_10488 h6 h5
  · exact exists_10489 h6 h5
  · exact exists_10490 h6 h5
  · exact exists_10491 h6 h5
  · exact exists_10492 h6 h5
  · exact exists_10493 h6 h5
  · exact exists_10494 h6 h5
  · exact exists_10495 h6 h5
  · exact exists_10496 h6 h5
  · exact exists_10497 h6 h5
  · exact exists_10498 h6 h5
  · exact exists_10499 h6 h5
  · exact exists_10500 h6 h5
  · exact exists_10501 h6 h5
private theorem exists_block_10502_10521 (n : ℕ) (hlo : 10502 ≤ n) (hhi : n ≤ 10521) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10502 h6 h5
  · exact exists_10503 h6 h5
  · exact exists_10504 h6 h5
  · exact exists_10505 h6 h5
  · exact exists_10506 h6 h5
  · exact exists_10507 h6 h5
  · exact exists_10508 h6 h5
  · exact exists_10509 h6 h5
  · exact exists_10510 h6 h5
  · exact exists_10511 h6 h5
  · exact exists_10512 h6 h5
  · exact exists_10513 h6 h5
  · exact exists_10514 h6 h5
  · exact exists_10515 h6 h5
  · exact exists_10516 h6 h5
  · exact exists_10517 h6 h5
  · exact exists_10518 h6 h5
  · exact exists_10519 h6 h5
  · exact exists_10520 h6 h5
  · exact exists_10521 h6 h5
private theorem exists_block_10522_10541 (n : ℕ) (hlo : 10522 ≤ n) (hhi : n ≤ 10541) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10522 h6 h5
  · exact exists_10523 h6 h5
  · exact exists_10524 h6 h5
  · exact exists_10525 h6 h5
  · exact exists_10526 h6 h5
  · exact exists_10527 h6 h5
  · exact exists_10528 h6 h5
  · exact exists_10529 h6 h5
  · exact exists_10530 h6 h5
  · exact exists_10531 h6 h5
  · exact exists_10532 h6 h5
  · exact exists_10533 h6 h5
  · exact exists_10534 h6 h5
  · exact exists_10535 h6 h5
  · exact exists_10536 h6 h5
  · exact exists_10537 h6 h5
  · exact exists_10538 h6 h5
  · exact exists_10539 h6 h5
  · exact exists_10540 h6 h5
  · exact exists_10541 h6 h5
private theorem exists_block_10542_10561 (n : ℕ) (hlo : 10542 ≤ n) (hhi : n ≤ 10561) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10542 h6 h5
  · exact exists_10543 h6 h5
  · exact exists_10544 h6 h5
  · exact exists_10545 h6 h5
  · exact exists_10546 h6 h5
  · exact exists_10547 h6 h5
  · exact exists_10548 h6 h5
  · exact exists_10549 h6 h5
  · exact exists_10550 h6 h5
  · exact exists_10551 h6 h5
  · exact exists_10552 h6 h5
  · exact exists_10553 h6 h5
  · exact exists_10554 h6 h5
  · exact exists_10555 h6 h5
  · exact exists_10556 h6 h5
  · exact exists_10557 h6 h5
  · exact exists_10558 h6 h5
  · exact exists_10559 h6 h5
  · exact exists_10560 h6 h5
  · exact exists_10561 h6 h5
private theorem exists_block_10562_10581 (n : ℕ) (hlo : 10562 ≤ n) (hhi : n ≤ 10581) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10562 h6 h5
  · exact exists_10563 h6 h5
  · exact exists_10564 h6 h5
  · exact exists_10565 h6 h5
  · exact exists_10566 h6 h5
  · exact exists_10567 h6 h5
  · exact exists_10568 h6 h5
  · exact exists_10569 h6 h5
  · exact exists_10570 h6 h5
  · exact exists_10571 h6 h5
  · exact exists_10572 h6 h5
  · exact exists_10573 h6 h5
  · exact exists_10574 h6 h5
  · exact exists_10575 h6 h5
  · exact exists_10576 h6 h5
  · exact exists_10577 h6 h5
  · exact exists_10578 h6 h5
  · exact exists_10579 h6 h5
  · exact exists_10580 h6 h5
  · exact exists_10581 h6 h5
private theorem exists_block_10582_10601 (n : ℕ) (hlo : 10582 ≤ n) (hhi : n ≤ 10601) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  interval_cases n
  · exact exists_10582 h6 h5
  · exact exists_10583 h6 h5
  · exact exists_10584 h6 h5
  · exact exists_10585 h6 h5
  · exact exists_10586 h6 h5
  · exact exists_10587 h6 h5
  · exact exists_10588 h6 h5
  · exact exists_10589 h6 h5
  · exact exists_10590 h6 h5
  · exact exists_10591 h6 h5
  · exact exists_10592 h6 h5
  · exact exists_10593 h6 h5
  · exact exists_10594 h6 h5
  · exact exists_10595 h6 h5
  · exact exists_10596 h6 h5
  · exact exists_10597 h6 h5
  · exact exists_10598 h6 h5
  · exact exists_10599 h6 h5
  · exact exists_10600 h6 h5
  · exact exists_10601 h6 h5

private theorem exists_of_range (n : ℕ) (hn : 10001 < n) (hN : n ≤ 10601) (h6 : n % 6 = 5) (h5 : n % 5 ≠ 0) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n := by
  rcases Nat.lt_or_ge n 10022 with h10022 | h10022
  · exact exists_block_10002_10021 n (Nat.succ_le_of_lt hn) (Nat.lt_succ_iff.mp h10022) h6 h5
  rcases Nat.lt_or_ge n 10042 with h10042 | h10042
  · exact exists_block_10022_10041 n h10022 (Nat.lt_succ_iff.mp h10042) h6 h5
  rcases Nat.lt_or_ge n 10062 with h10062 | h10062
  · exact exists_block_10042_10061 n h10042 (Nat.lt_succ_iff.mp h10062) h6 h5
  rcases Nat.lt_or_ge n 10082 with h10082 | h10082
  · exact exists_block_10062_10081 n h10062 (Nat.lt_succ_iff.mp h10082) h6 h5
  rcases Nat.lt_or_ge n 10102 with h10102 | h10102
  · exact exists_block_10082_10101 n h10082 (Nat.lt_succ_iff.mp h10102) h6 h5
  rcases Nat.lt_or_ge n 10122 with h10122 | h10122
  · exact exists_block_10102_10121 n h10102 (Nat.lt_succ_iff.mp h10122) h6 h5
  rcases Nat.lt_or_ge n 10142 with h10142 | h10142
  · exact exists_block_10122_10141 n h10122 (Nat.lt_succ_iff.mp h10142) h6 h5
  rcases Nat.lt_or_ge n 10162 with h10162 | h10162
  · exact exists_block_10142_10161 n h10142 (Nat.lt_succ_iff.mp h10162) h6 h5
  rcases Nat.lt_or_ge n 10182 with h10182 | h10182
  · exact exists_block_10162_10181 n h10162 (Nat.lt_succ_iff.mp h10182) h6 h5
  rcases Nat.lt_or_ge n 10202 with h10202 | h10202
  · exact exists_block_10182_10201 n h10182 (Nat.lt_succ_iff.mp h10202) h6 h5
  rcases Nat.lt_or_ge n 10222 with h10222 | h10222
  · exact exists_block_10202_10221 n h10202 (Nat.lt_succ_iff.mp h10222) h6 h5
  rcases Nat.lt_or_ge n 10242 with h10242 | h10242
  · exact exists_block_10222_10241 n h10222 (Nat.lt_succ_iff.mp h10242) h6 h5
  rcases Nat.lt_or_ge n 10262 with h10262 | h10262
  · exact exists_block_10242_10261 n h10242 (Nat.lt_succ_iff.mp h10262) h6 h5
  rcases Nat.lt_or_ge n 10282 with h10282 | h10282
  · exact exists_block_10262_10281 n h10262 (Nat.lt_succ_iff.mp h10282) h6 h5
  rcases Nat.lt_or_ge n 10302 with h10302 | h10302
  · exact exists_block_10282_10301 n h10282 (Nat.lt_succ_iff.mp h10302) h6 h5
  rcases Nat.lt_or_ge n 10322 with h10322 | h10322
  · exact exists_block_10302_10321 n h10302 (Nat.lt_succ_iff.mp h10322) h6 h5
  rcases Nat.lt_or_ge n 10342 with h10342 | h10342
  · exact exists_block_10322_10341 n h10322 (Nat.lt_succ_iff.mp h10342) h6 h5
  rcases Nat.lt_or_ge n 10362 with h10362 | h10362
  · exact exists_block_10342_10361 n h10342 (Nat.lt_succ_iff.mp h10362) h6 h5
  rcases Nat.lt_or_ge n 10382 with h10382 | h10382
  · exact exists_block_10362_10381 n h10362 (Nat.lt_succ_iff.mp h10382) h6 h5
  rcases Nat.lt_or_ge n 10402 with h10402 | h10402
  · exact exists_block_10382_10401 n h10382 (Nat.lt_succ_iff.mp h10402) h6 h5
  rcases Nat.lt_or_ge n 10422 with h10422 | h10422
  · exact exists_block_10402_10421 n h10402 (Nat.lt_succ_iff.mp h10422) h6 h5
  rcases Nat.lt_or_ge n 10442 with h10442 | h10442
  · exact exists_block_10422_10441 n h10422 (Nat.lt_succ_iff.mp h10442) h6 h5
  rcases Nat.lt_or_ge n 10462 with h10462 | h10462
  · exact exists_block_10442_10461 n h10442 (Nat.lt_succ_iff.mp h10462) h6 h5
  rcases Nat.lt_or_ge n 10482 with h10482 | h10482
  · exact exists_block_10462_10481 n h10462 (Nat.lt_succ_iff.mp h10482) h6 h5
  rcases Nat.lt_or_ge n 10502 with h10502 | h10502
  · exact exists_block_10482_10501 n h10482 (Nat.lt_succ_iff.mp h10502) h6 h5
  rcases Nat.lt_or_ge n 10522 with h10522 | h10522
  · exact exists_block_10502_10521 n h10502 (Nat.lt_succ_iff.mp h10522) h6 h5
  rcases Nat.lt_or_ge n 10542 with h10542 | h10542
  · exact exists_block_10522_10541 n h10522 (Nat.lt_succ_iff.mp h10542) h6 h5
  rcases Nat.lt_or_ge n 10562 with h10562 | h10562
  · exact exists_block_10542_10561 n h10542 (Nat.lt_succ_iff.mp h10562) h6 h5
  rcases Nat.lt_or_ge n 10582 with h10582 | h10582
  · exact exists_block_10562_10581 n h10562 (Nat.lt_succ_iff.mp h10582) h6 h5
  exact exists_block_10582_10601 n h10582 hN h6 h5

def H1 : Prop :=
  ∀ n : ℕ, 10001 < n → n ≤ 10601 → n % 6 = 5 → n % 5 ≠ 0 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n

def H2 : Prop :=
  ∀ n : ℕ, 10601 < n → n % 6 = 5 → n % 5 ≠ 0 → ¬ (n - 4).Prime → ¬ (n - 6).Prime → ¬ (n - 10).Prime → ¬ (n - 14).Prime → ¬ (n - 22).Prime → ¬ (n - 34).Prime → ¬ (n - 46).Prime → ¬ (n - 58).Prime → ¬ ((n - 3) / 2).Prime → ¬ ((n - 5) / 2).Prime → ¬ ((n - 7) / 2).Prime → ¬ ((n - 13) / 2).Prime → ¬ ((n - 19) / 2).Prime → ¬ ((n - 31) / 2).Prime → ¬ ((n - 37) / 2).Prime → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 43 ≤ p ∧ 41 ≤ q ∧ p % 6 = 1 ∧ q % 6 = 5 ∧ p + 2 * q = n

theorem H1_holds : H1 := by
  intro n hn hN h6 h5
  exact exists_of_range n hn hN h6 h5

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hn h6 h5 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7
  rcases Nat.lt_or_ge 10601 n with h | h
  · exact h2 n h h6 h5 a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7
  · exact h1 n hn h h6 h5

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R1_H2_R1_H3_R1
