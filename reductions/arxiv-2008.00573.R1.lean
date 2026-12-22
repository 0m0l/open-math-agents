import OMAStatements.S_arxiv_2008_00573

-- Reduction arxiv-2008.00573.R1 of On the degree sequences of dual graphs on surfaces
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_arxiv_2008_00573_R1

open OMA.S_arxiv_2008_00573

/-- Construct the flag map with the prescribed vertex and face degrees, without
first deciding whether the resulting surface is orientable. -/
def H1 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∃ M : FlagMap e, HasDegrees M d t

/-- Change an orientable realization into a nonorientable one while preserving
both degree functions.  The nonorientable input case needs no construction. -/
def H2 : Prop :=
  ∀ (e n m : ℕ), 0 < n → 0 < m →
    ∀ (d : Fin n → ℕ) (t : Fin m → ℕ),
      (∀ i, 0 < d i) → (∀ j, 0 < t j) →
      (∑ i, d i) = 2 * e → (∑ j, t j) = 2 * e → n + m ≤ e →
        ∀ M : FlagMap e, HasDegrees M d t → IsOrientable M →
          ∃ M' : FlagMap e, HasDegrees M' d t ∧ ¬ IsOrientable M'

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2008_00573.main := by
  intro hrealize htwist e n m hn hm d t hd ht hsumd hsumt hchi
  obtain ⟨M, hM⟩ := hrealize e n m hn hm d t hd ht hsumd hsumt hchi
  by_cases ho : IsOrientable M
  · exact htwist e n m hn hm d t hd ht hsumd hsumt hchi M hM ho
  · exact ⟨M, hM, ho⟩

end OMA.R_arxiv_2008_00573_R1
