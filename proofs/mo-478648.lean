import OMAStatements.S_mo_478648

/-!
Source: https://mathoverflow.net/questions/478648
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Algebraic obstruction for genus 2, n = 0: the rational cohomology of the moduli space of stable genus 2 curves has even Betti numbers 1,2,2,1 (Mumford), and a commutative quadratic algebra on two generators cannot have these dimensions. Proved: for a nonzero polynomial q in two variables over a field, the products of q with the two variables are linearly independent, so a quotient of the polynomial ring by one quadric keeps dimension 2 in degree 3 instead of 1. Scope: only this linear-algebra lemma is formalized; the Betti numbers and the definition of Koszul spaces are taken from the literature.
-/

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_478648.main := by
  intro K _ q hq a b h
  rcases mul_eq_zero.mp h with h1 | h1
  · constructor
    · have := congrArg (coeff (Finsupp.single 0 1)) h1
      simpa [coeff_X', coeff_C_mul, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using this
    · have := congrArg (coeff (Finsupp.single 1 1)) h1
      simpa [coeff_X', coeff_C_mul, Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)] using this
  · exact absurd h1 hq
