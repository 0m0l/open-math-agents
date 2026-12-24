import OMAReductions.R_arxiv_2602_07563_R1

/-! Isolates square matrices with matching size five from the higher matching cases. -/
namespace OMA.R_arxiv_2602_07563_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * m) / 5 →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((m - 5 + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((m - 5 + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((m - 5 + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ 5 →
          ((m - 5 + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((m - 5 + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L 5 5 ≠ 0

def H2 : Prop :=
  ∀ k m n : ℕ, 5 ≤ k → k ≤ m → k ≤ n → (k ≠ 5 ∨ m ≠ n) →
    ∀ z : ℂ, ‖z‖ < ((m : ℝ) * n) / k →
      ∀ L : ℕ → ℕ → ℂ,
        L 0 0 = 1 →
        (∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ j : ℕ, j < i →
          (((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) - ((i - j : ℕ) : ℂ) * z) * L i j =
            ((n - k + i : ℕ) : ℂ) * L (i - 1) j +
              if j = 0 then 0
              else ((i - j + 1 : ℕ) : ℂ) * ((m - j : ℕ) : ℂ) * z * L i (j - 1) +
                ((m - j : ℕ) : ℂ) * ((n - k + i : ℕ) : ℂ) * L (i - 1) (j - 1)) →
        (∀ i : ℕ, 1 ≤ i → i ≤ k →
          ((n - k + i : ℕ) : ℂ) * L i i =
            z * L i (i - 1) + ((n - k + i : ℕ) : ℂ) * L (i - 1) (i - 1)) →
        L k k ≠ 0

 theorem main : H1 → H2 → OMA.R_arxiv_2602_07563_R1.H3 := by
  intro h1 h2 k m n hk hm hn z hz L h00 ho hd
  by_cases hk5 : k = 5
  · subst k
    by_cases hmn : m = n
    · subst n
      exact h1 m hm z hz L h00 ho hd
    · exact h2 5 m n hk hm hn (Or.inr hmn) z hz L h00 ho hd
  · exact h2 k m n hk hm hn (Or.inl hk5) z hz L h00 ho hd

end OMA.R_arxiv_2602_07563_R1_H3_R1

