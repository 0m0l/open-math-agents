import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2

-- Credit: @ilakkmanoharan
-- Ilakkuvaselvi Manoharan, Independent Researcher, Naperville, Illinois, USA.
-- ORCID: 0009-0008-8073-5416. OpenAI Codex assisted with formalization.
-- Finite odd-window evidence: https://github.com/lefttosolve2/open-math-agents/pull/289230
-- The registered parity count and even_add_odd_eq come from @aaddbda's parent reduction.

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2

open CollatzConjecture

/-- At least 1200 even inputs per block give a margin of 15 in the parity inequality. -/
private theorem window_implies_parity_witness {n k : ℕ} (hk : 0 < k)
    (hodd : ((Finset.range (1955 * k)).filter
      (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k) :
    ∃ m : ℕ, 1 ≤ m ∧
      27 * m ≤ 44 * ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 0)).card := by
  have hcount := OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.even_add_odd_eq n (1955 * k)
  exact ⟨1955 * k, by omega, by omega⟩

/-- The fixed ordinary parity window on eligible seeds in residue 27 modulo 256. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n % 256 = 27 → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

/-- The same window on the remaining eligible residues of the registered target. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    n % 256 ∈ ([31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
      223, 231, 239, 251, 255] : List ℕ) → n % 3 ≠ 2 →
    ∃ k : ℕ, 0 < k ∧
      ((Finset.range (1955 * k)).filter (fun i => collatzStep^[i] n % 2 = 1)).card ≤ 755 * k

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2.H2 := by
  intro h1 h2 n hn hres hmod
  by_cases h27 : n % 256 = 27
  · obtain ⟨k, hk, hodd⟩ := h1 n hn h27 hmod
    exact window_implies_parity_witness hk hodd
  · have hrest : n % 256 ∈ ([31, 47, 63, 71, 91, 103, 111, 127, 155, 159,
        167, 191, 207, 223, 231, 239, 251, 255] : List ℕ) := by
      simpa only [List.mem_cons, h27, false_or] using hres
    obtain ⟨k, hk, hodd⟩ := h2 n hn hrest hmod
    exact window_implies_parity_witness hk hodd

end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2
