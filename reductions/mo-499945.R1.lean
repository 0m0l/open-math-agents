import OMAStatements.S_mo_499945

/- Source: the straight-line restriction is suggested by Pinaki in the comments
to https://mathoverflow.net/questions/499945. The same choice separates all values
at parameter one and distinguishes both endpoints for every polynomial. -/
namespace OMA.R_mo_499945_R1

open Polynomial

/-- Families with at least three members form a single-variable problem. The inner polynomials already have distinct values
at one, and each has different values at zero and one. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
    h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
      ∀ q : Fin k → ℝ[X], Function.Injective (fun i => (q i).eval 1) →
        (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
        LinearIndependent ℝ fun i => aeval (q i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ))

/-- A common specialization preserves the distinctions within a finite polynomial
family and the nonconstancy of each individual member. -/
def H2 : Prop :=
  ∀ k d : ℕ, ∀ p : Fin k → MvPolynomial (Fin d) ℝ, Function.Injective p →
    (∀ i, (p i).totalDegree ≠ 0) →
    ∃ φ : MvPolynomial (Fin d) ℝ →ₐ[ℝ] ℝ[X],
      Function.Injective (fun i => (φ (p i)).eval 1) ∧
        ∀ i, (φ (p i)).eval 1 ≠ (φ (p i)).eval 0

/-- The remaining small families admit a common cubic degree on a nonempty
Zariski-open set of coefficients. -/
def H3 : Prop :=
  ∃ h : MvPolynomial (Fin 4) ℝ, h ≠ 0 ∧
    ∀ a : Fin 4 → ℝ, MvPolynomial.eval a h ≠ 0 → a 3 ≠ 0 →
      ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∀ q : Fin k → ℝ[X],
        Function.Injective (fun i => (q i).eval 1) →
        (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
        LinearIndependent ℝ fun i => aeval (q i) (∑ j : Fin 4, C (a j) * X ^ (j : ℕ))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_499945.main := by
  intro one specialize small k d hk _
  have univ : ∃ r : ℕ, 1 ≤ r ∧ ∃ h : MvPolynomial (Fin (r + 1)) ℝ,
      h ≠ 0 ∧ ∀ a : Fin (r + 1) → ℝ, MvPolynomial.eval a h ≠ 0 → a (Fin.last r) ≠ 0 →
        ∀ q : Fin k → ℝ[X], Function.Injective (fun i => (q i).eval 1) →
          (∀ i, (q i).eval 1 ≠ (q i).eval 0) →
          LinearIndependent ℝ fun i => aeval (q i) (∑ j : Fin (r + 1), C (a j) * X ^ (j : ℕ)) := by
    by_cases large : 3 ≤ k
    · exact one k large
    · obtain ⟨h, hh, certified⟩ := small
      exact ⟨3, by decide, h, hh, fun a ha hl => certified a ha hl k hk (by omega)⟩
  obtain ⟨r, hr, h, hh, generic⟩ := univ
  refine ⟨r, hr, h, hh, ?_⟩
  intro a ha hl p hp hn
  obtain ⟨φ, hinj, hdiff⟩ := specialize k d p hp hn
  apply LinearIndependent.of_comp φ.toLinearMap
  simpa only [Function.comp_def, AlgHom.toLinearMap_apply, ← aeval_algHom_apply] using
    generic a ha hl (fun i => φ (p i)) hinj hdiff

end OMA.R_mo_499945_R1
