import OMAReductions.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1

-- Reduction Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1.R1 of step Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1

/-!
# Đoković–Scarpis reduction of order `q(q + 1)` Hadamard matrices to Paley order `q + 1`

Factors `Hadamard.HadamardConjecture.R1.H3.R1.H3.R1.H1` (existence of Hadamard matrices of order
`q * (q + 1)` for prime powers `q ≡ 3 (mod 4)`) into:

* `H1` (**Đoković 2016, generalizing Scarpis 1898**, arXiv:1601.00635): for every prime power `q`,
  if there exists a Hadamard matrix of order `q + 1`, then there exists a Hadamard matrix of order
  `q * (q + 1)`.
* `H2` (**Paley Type I**, 1933): for every prime power `q ≡ 3 (mod 4)`, there exists a Hadamard
  matrix of order `q + 1`.
-/

namespace OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1

/-- Đoković's generalization of Scarpis's theorem: for any prime power `q`, a Hadamard matrix of
order `q + 1` yields a Hadamard matrix of order `q * (q + 1)`. -/
def H1 : Prop :=
  ∀ q : ℕ, IsPrimePow q →
    (∃ A, Hadamard.IsHadamard' (n := q + 1) A) →
    ∃ M, Hadamard.IsHadamard' (n := q * (q + 1)) M

/-- Paley Type I existence: every prime power `q ≡ 3 (mod 4)` admits a Hadamard matrix of order
`q + 1`. -/
def H2 : Prop :=
  ∀ q : ℕ, IsPrimePow q → q % 4 = 3 →
    ∃ A, Hadamard.IsHadamard' (n := q + 1) A

theorem main : H1 → H2 →
    OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1.H1 := by
  intro hscarpis hpaley q hq hq3
  exact hscarpis q hq (hpaley q hq hq3)

end OMA.R_Hadamard_HadamardConjecture_R1_H3_R1_H3_R1_H1_R1
