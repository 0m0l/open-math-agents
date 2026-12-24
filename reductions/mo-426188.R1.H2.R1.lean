import OMAReductions.R_mo_426188_R1

namespace OMA.R_mo_426188_R1_H2_R1

open OMA.S_mo_426188 (goldbachPrimes)

/-- Residue class `n ≡ 2 (mod 8)`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    n % 8 = 2 → (goldbachPrimes n).Nonempty →
    |((∑ p ∈ (goldbachPrimes n).filter (fun p => p % 4 = 1),
        if h : (n - p).Prime then
          letI : Fact (n - p).Prime := ⟨h⟩
          legendreSym (n - p) (p : ℤ)
        else 0 : ℤ) : ℝ) / ((goldbachPrimes n).card : ℝ)| < ε

/-- Residue class `n ≡ 6 (mod 8)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    n % 8 = 6 → (goldbachPrimes n).Nonempty →
    |((∑ p ∈ (goldbachPrimes n).filter (fun p => p % 4 = 1),
        if h : (n - p).Prime then
          letI : Fact (n - p).Prime := ⟨h⟩
          legendreSym (n - p) (p : ℤ)
        else 0 : ℤ) : ℝ) / ((goldbachPrimes n).card : ℝ)| < ε

theorem main : H1 → H2 → OMA.R_mo_426188_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨N1, hN1⟩ := h1 ε hε
  obtain ⟨N2, hN2⟩ := h2 ε hε
  refine ⟨max N1 N2, ?_⟩
  intro n hn hm4 hne
  have hm8 : n % 8 = 2 ∨ n % 8 = 6 := by omega
  rcases hm8 with h2m | h6m
  · exact hN1 n (le_trans (le_max_left N1 N2) hn) h2m hne
  · exact hN2 n (le_trans (le_max_right N1 N2) hn) h6m hne

end OMA.R_mo_426188_R1_H2_R1
