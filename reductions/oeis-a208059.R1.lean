import OMAStatements.S_oeis_a208059

/-!
Digit trail subtraction. A block starts at time t and ends when
the digits waiting at t have all been read. In a zero-free orbit
the peak magnitude on every sufficiently late block exceeds any
fixed bound. It therefore suffices to find arbitrarily late quiet
blocks for the process stopped at its first zero.
-/
namespace OMA.R_oeis_a208059_R1
open OMA.S_oeis_a208059

def H1 : Prop :=
  ∀ n : ℕ, (∀ j, (state n j).1 ≠ 0) →
    ∀ M : ℕ, ∃ T : ℕ, ∀ t ≥ T,
      M < (state n t).2.length ∧
      ∃ i ≤ (state n t).2.length, M < (state n (t+i)).1.natAbs

def H2 : Prop :=
  ∀ n : ℕ, ∃ M : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    ∀ i ≤ (state n t).2.length,
      (∀ j ≤ t+i, (state n j).1 ≠ 0) → (state n (t+i)).1.natAbs ≤ M

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a208059.main := by
  intro escape quiet n
  by_contra! h
  obtain ⟨M,hm⟩ := quiet n
  obtain ⟨T,ht⟩ := escape n h M
  obtain ⟨t,le,hs⟩ := hm T
  obtain ⟨i,hi,lt⟩ := (ht t le).2
  exact lt.not_ge (hs i hi (fun j _ => h j))

end OMA.R_oeis_a208059_R1
