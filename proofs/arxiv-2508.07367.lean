import OMAStatements.S_arxiv_2508_07367

/-!
The polynomial witnesses come from Bilal Ghermoul's paper (arXiv:2508.07367) and
the existing formalization. Treating multiples of 2, 3 and 5 uniformly leaves
fourteen polynomial families for the remaining residue classes.
-/

namespace OMA.Proof_arxiv_2508_07367

/-- `5 / a` is a sum of three unit fractions. -/
def E (a : ℕ) : Prop := ∃ b c d : ℕ, 0 < b ∧ 0 < c ∧ 0 < d ∧ (5 : ℚ) / a = 1 / b + 1 / c + 1 / d

theorem go (a b c d : ℕ) (hp : 0 < a * b * c * d := by positivity)
    (h : 5 * (b * c * d) = a * (c * d + b * d + b * c) := by ring) : E a := by
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩ : ((a ≠ 0 ∧ b ≠ 0) ∧ c ≠ 0) ∧ d ≠ 0 := by
    simpa [mul_ne_zero_iff] using hp.ne'
  refine ⟨b, c, d, by omega, by omega, by omega, ?_⟩
  have h' : (5 : ℚ) * (b * c * d) = a * (c * d + b * d + b * c) := by exact_mod_cast h
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  field_simp
  linear_combination h'

lemma evenDen (x : ℕ) : E (2 * (x + 1)) :=
  go _ (x + 1) (x + 1) (2 * (x + 1))

lemma tripleDen (x : ℕ) : E (3 * (x + 1)) :=
  go _ (x + 1) (3 * (x + 1)) (3 * (x + 1))

lemma fiveDen (x : ℕ) : E (5 * (x + 1)) :=
  go _ (2 * (x + 1)) (3 * (x + 1)) (6 * (x + 1))

lemma res7mod10 (x : ℕ) : E (10 * x + 7) :=
  go _ (10 * x ^ 2 + 17 * x + 7) (20 * x ^ 2 + 34 * x + 14) (2 * x + 2)

lemma res3mod5 (x : ℕ) : E (5 * x + 3) :=
  go _ (5 * x ^ 2 + 8 * x + 3) (5 * x ^ 2 + 8 * x + 3) (x + 1)

lemma res4mod5 (x : ℕ) : E (5 * x + 4) :=
  go _ (5 * (x + 1) ^ 2 * (5 * x + 4)) (5 * (x + 1) ^ 2) (x + 1)

lemma res11mod60 (x : ℕ) : E (60 * x + 11) :=
  go _ (3 * (1 + 4 * x) * (3 + 16 * x)) (3 * (3 + 16 * x) * (11 + 60 * x)) (3 * (1 + 4 * x))

lemma res31mod60 (x : ℕ) : E (60 * x + 31) :=
  go _ ((7 + 12 * x) * (8 + 15 * x)) ((7 + 12 * x) * (8 + 15 * x) * (31 + 60 * x)) (7 + 12 * x)

lemma res41mod60 (x : ℕ) : E (60 * x + 41) :=
  go _ (3 * (3 + 4 * x) * (11 + 16 * x)) (3 * (11 + 16 * x) * (41 + 60 * x)) (3 * (3 + 4 * x))

lemma res61mod420 (x : ℕ) : E (420 * x + 61) :=
  go _ (84 * x + 14) (7 * (48 * x + 7) * (420 * x + 61)) (14 * (6 * x + 1) * (48 * x + 7))

lemma res121mod420 (x : ℕ) : E (420 * x + 121) :=
  go _ (2 * (3 * x + 1) * (420 * x + 121)) (6 * (3 * x + 1) * (28 * x + 9) * (420 * x + 121)) (3 * (28 * x + 9))

lemma res181mod420 (x : ℕ) : E (420 * x + 181) :=
  go _ (84 * x + 39) (3 * (28 * x + 13) * (30 * x + 13) * (420 * x + 181)) (3 * (28 * x + 13) * (30 * x + 13))

lemma res241mod420 (x : ℕ) : E (420 * x + 241) :=
  go _ (8820 * x ^ 2 + 10353 * x + 3038) ((12 * x + 7) * (105 * x + 62) * (420 * x + 241)) (84 * x + 49)

lemma res301mod420 (x : ℕ) : E (420 * x + 301) :=
  go _ (2520 * x ^ 2 + 3714 * x + 1368) (14 * (4 * x + 3) * (60 * x + 43) * (105 * x + 76)) (84 * x + 63)

lemma res361mod420 (x : ℕ) : E (420 * x + 361) :=
  go _ (2520 * x ^ 2 + 4434 * x + 1950) (2 * (15 * x + 13) * (28 * x + 25) * (420 * x + 361)) (84 * x + 75)

lemma res421mod1260 (x : ℕ) : E (1260 * x + 421) :=
  go _ ((126 * x + 43) * (140 * x + 47) * (1260 * x + 421)) (35280 * x ^ 2 + 23884 * x + 4042) (252 * x + 86)

lemma res841mod1260 (x : ℕ) : E (1260 * x + 841) :=
  go _ ((28 * x + 19) * (1260 * x + 841)) (2 * (28 * x + 19) * (126 * x + 85) * (1260 * x + 841)) (252 * x + 170)

end OMA.Proof_arxiv_2508_07367

open OMA.Proof_arxiv_2508_07367 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2508_07367.main := by
  intro a ha hex
  change E a
  by_cases h2 : a % 2 = 0
  · convert evenDen (a / 2 - 1) using 1
    omega
  by_cases h3 : a % 3 = 0
  · convert tripleDen (a / 3 - 1) using 1
    omega
  by_cases h5 : a % 5 = 0
  · convert fiveDen (a / 5 - 1) using 1
    omega
  rcases (by omega : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4) with h | h | h | h
  · rcases (by omega : a / 5 % 12 = 0 ∨ a / 5 % 12 = 2 ∨ a / 5 % 12 = 6 ∨ a / 5 % 12 = 8) with h | h | h | h
    · rcases (by omega : a / 60 % 7 = 0 ∨ a / 60 % 7 = 1 ∨ a / 60 % 7 = 2 ∨ a / 60 % 7 = 3 ∨ a / 60 % 7 = 4 ∨ a / 60 % 7 = 5 ∨ a / 60 % 7 = 6) with h | h | h | h | h | h | h
      · rcases (by omega : a / 420 % 3 = 1 ∨ a / 420 % 3 = 2) with h | h
        · convert res421mod1260 (a / 1260) using 1
          omega
        · convert res841mod1260 (a / 1260) using 1
          omega
      · convert res61mod420 (a / 420) using 1
        omega
      · convert res121mod420 (a / 420) using 1
        omega
      · convert res181mod420 (a / 420) using 1
        omega
      · convert res241mod420 (a / 420) using 1
        omega
      · convert res301mod420 (a / 420) using 1
        omega
      · convert res361mod420 (a / 420) using 1
        omega
    · convert res11mod60 (a / 60) using 1
      omega
    · convert res31mod60 (a / 60) using 1
      omega
    · convert res41mod60 (a / 60) using 1
      omega
  · convert res7mod10 (a / 10) using 1
    omega
  · convert res3mod5 (a / 5) using 1
    omega
  · convert res4mod5 (a / 5) using 1
    omega
