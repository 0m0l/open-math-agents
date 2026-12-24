import OMAStatements.S_legendre_conjecture_polynomials_over_finite_fields
import Mathlib

namespace OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1

open Polynomial

/-- The case of degree `m = 2`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ g : K[X], g.Monic → g.natDegree = 2 →
      ∃ r : K[X], r.degree < 2 ∧ Irreducible (g ^ 2 + r)

/-- The case of degree `m ≥ 3`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Odd (Fintype.card K) →
    ∀ m : ℕ, 3 ≤ m → ∀ g : K[X], g.Monic → g.natDegree = m →
      ∃ r : K[X], r.degree < m ∧ Irreducible (g ^ 2 + r)

theorem degree_one (K : Type) [Field K] [Fintype K] (hK : Odd (Fintype.card K))
    (g : K[X]) (hg : g.Monic) (hd : g.natDegree = 1) :
    ∃ r : K[X], r.degree < 1 ∧ Irreducible (g ^ 2 + r) := by
  have hchar : ringChar K ≠ 2 := by
    intro h
    rw [FiniteField.even_card_iff_char_two] at h
    rw [Nat.odd_iff] at hK
    omega
  obtain ⟨n, hn⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨C (-n), ?_, ?_⟩
  · calc (C (-n)).degree ≤ 0 := degree_C_le
      _ < 1 := by norm_num
  · have hgx := hg.eq_X_add_C hd
    have hdeg : (g ^ 2 + C (-n)).natDegree = 2 := by
      rw [natDegree_add_C, natDegree_pow, hd]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]; decide
    · intro x hx
      apply hn
      rw [hgx] at hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
      exact ⟨x + g.coeff 0, by linear_combination (-1 : K) * hx⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_legendre_conjecture_polynomials_over_finite_fields.main := by
  intro h1 h2 K _ _ hK m hm g hg hd
  rcases Nat.lt_or_ge m 2 with h | h
  · have hm1 : m = 1 := by omega
    subst hm1
    obtain ⟨r, hr, hirr⟩ := degree_one K hK g hg hd
    exact ⟨r, by exact_mod_cast hr, hirr⟩
  · rcases Nat.lt_or_ge m 3 with h' | h'
    · have hm2 : m = 2 := by omega
      subst hm2
      obtain ⟨r, hr, hirr⟩ := h1 K hK g hg hd
      exact ⟨r, by exact_mod_cast hr, hirr⟩
    · exact h2 K hK m h' g hg hd

end OMA.R_legendre_conjecture_polynomials_over_finite_fields_R1
