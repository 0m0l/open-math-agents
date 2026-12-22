import OMAReductions.R_RegularPrimes_not_isRegularPrime_37_R1
open Finset

-- Generate the table from the recurrence and verify its entries in the kernel.

def bernoulliTable : ℕ → List ℚ
  | 0 => []
  | n + 1 =>
    let row := bernoulliTable n
    row ++ [1 - ∑ k ∈ range n, n.choose k / (n - k + 1) * row[k]?.getD 0]

def entry (n : ℕ) : ℚ := (bernoulliTable 33)[n]?.getD 0

lemma recurrence : ∀ i : Fin 33, entry i = 1 -
    ∑ k ∈ range i.1, i.1.choose k / (i.1 - k + 1) * entry k := by
  decide +kernel

lemma correct (n : ℕ) (hn : n < 33) : bernoulli' n = entry n := by
  induction n using Nat.strong_induction_on
  rename_i n ih
  rw [bernoulli'_def, recurrence ⟨n, hn⟩]
  congr 1
  exact sum_congr rfl fun k hk => by
    rw [ih k (mem_range.1 hk) ((mem_range.1 hk).trans hn)]

theorem OMA.solution : OMA.R_RegularPrimes_not_isRegularPrime_37_R1.H1 := by
  change (37 : ℤ) ∣ (bernoulli' 32).num
  rw [correct 32 (by decide)]
  decide +kernel
