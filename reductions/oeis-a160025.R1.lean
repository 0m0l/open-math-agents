import OMAStatements.S_oeis_a160025

-- Reduction oeis-a160025.R1 of A160025: Primes p such that p^4 + 13^4 + 3^4 is prime.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A160025 from Schinzel's hypothesis H

A160025 is the sequence of primes `p` for which `p ^ 4 + 13 ^ 4 + 3 ^ 4 = p ^ 4 + 28642` is prime,
and the entry conjectures that it is infinite. The infinitude is an instance of Schinzel's
hypothesis H: a prime `p` belongs to the sequence exactly when both `X` and `X ^ 4 + 28642` take a
prime value at `p`.

* `H1` is Schinzel's hypothesis H (the catalogue row `Schinzel.schinzel_conjecture`), with the
  Bunyakovsky and Schinzel conditions spelled out in Mathlib terms (open, and stronger than the
  target: the reduction is upward).
* `H2` is the admissibility of the pair `{X, X ^ 4 + 28642}`: the quartic satisfies the
  Bunyakovsky condition, and the pair satisfies the Schinzel condition.

`main` applies `H1` to that pair and extracts the target set as an infinite subset, using the
numerical identity `13 ^ 4 + 3 ^ 4 = 28642`.
-/

namespace OMA.R_oeis_a160025_R1

open Polynomial

/-- Schinzel's hypothesis H (the catalogue row `Schinzel.schinzel_conjecture`): if a finite set of
integer polynomials is nonconstant, irreducible and has positive leading coefficients, and for
every prime some integer avoids all of their values mod that prime, then the set takes prime
values simultaneously at infinitely many `n`. -/
def H1 : Prop :=
  ∀ fs : Finset ℤ[X], (∀ f ∈ fs, 1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ f ∈ fs, ¬(p : ℤ) ∣ f.eval (n : ℤ)) →
      Set.Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}

/-- Admissibility of the pair `{X, X ^ 4 + 28642}`: the quartic satisfies the Bunyakovsky
condition, and the pair satisfies the Schinzel condition. -/
def H2 : Prop :=
  (1 ≤ (X ^ 4 + C (28642 : ℤ)).degree ∧ Irreducible (X ^ 4 + C (28642 : ℤ)) ∧
      0 < (X ^ 4 + C (28642 : ℤ)).leadingCoeff) ∧
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ¬(p : ℤ) ∣ (n : ℤ) ∧ ¬(p : ℤ) ∣ ((n : ℤ) ^ 4 + 28642))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160025.main := by
  classical
  intro hSchinzel hAdmissible
  obtain ⟨⟨hdeg, hirr, hlc⟩, hSc⟩ := hAdmissible
  have hXdeg : 1 ≤ (X : ℤ[X]).degree := by
    simp [Polynomial.degree_X]
  have hXlc : 0 < (X : ℤ[X]).leadingCoeff := by
    simp
  have hfs : ∀ f ∈ ({X, X ^ 4 + C (28642 : ℤ)} : Finset ℤ[X]),
      1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact ⟨hXdeg, Polynomial.irreducible_X, hXlc⟩
    · exact ⟨hdeg, hirr, hlc⟩
  have hcond : ∀ p : ℕ, p.Prime → ∃ n : ℕ,
      ∀ f ∈ ({X, X ^ 4 + C (28642 : ℤ)} : Finset ℤ[X]), ¬(p : ℤ) ∣ f.eval (n : ℤ) := by
    intro p hp
    obtain ⟨n, hn1, hn2⟩ := hSc p hp
    refine ⟨n, ?_⟩
    intro f hf
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · simpa using hn1
    · have hval : ((X ^ 4 + C (28642 : ℤ)).eval (n : ℤ)) = ((n : ℤ) ^ 4 + 28642) := by
        simp only [eval_add, eval_pow, eval_X, eval_C]
      rw [hval]
      exact hn2
  have hinf := hSchinzel ({X, X ^ 4 + C (28642 : ℤ)} : Finset ℤ[X]) hfs hcond
  refine Set.Infinite.mono ?_ hinf
  intro n hn
  have hnX := hn X (by simp)
  have hnQ := hn (X ^ 4 + C (28642 : ℤ)) (by simp)
  have hnp : n.Prime := by
    simpa using hnX
  have hnpoly : (n ^ 4 + 28642).Prime := by
    have hval : ((X ^ 4 + C (28642 : ℤ)).eval (n : ℤ)) = ((n ^ 4 + 28642 : ℕ) : ℤ) := by
      simp only [eval_add, eval_pow, eval_X, eval_C]
      push_cast
      ring
    rw [hval, Int.natAbs_natCast] at hnQ
    exact hnQ
  refine ⟨hnp, ?_⟩
  have hid : n ^ 4 + 13 ^ 4 + 3 ^ 4 = n ^ 4 + 28642 := by norm_num
  rw [hid]
  exact hnpoly

end OMA.R_oeis_a160025_R1
