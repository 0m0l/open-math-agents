import OMAStatements.S_oeis_a283239

/-!
Split Zhi-Wei Sun's OEIS A283239 conjecture into universal existence (0 < a n)
and the classification of integers with unique representation (a n = 1).
-/

namespace OMA.R_oeis_a283239_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < OMA.S_oeis_a283239.a n

def H2 : Prop :=
  ∀ n : ℕ, OMA.S_oeis_a283239.a n = 1 →
    n ∈ ({0, 8, 43, 84, 133, 253, 399, 488, 523, 803, 7369} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a283239.main := by
  intro h1 h2 n
  exact ⟨h1 n, h2 n⟩

end OMA.R_oeis_a283239_R1
