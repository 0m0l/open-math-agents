import OMAStatements.S_wp_varieties

/-!
# Reduction of Zariski's Multiplicity Question to Polynomial Germs in Dimension ≥ 3

We factor a counterexample to `MultiplicityIsTopological` into an algebraic polynomial
counterexample in dimension `n ≥ 3` and an analytic-algebraic multiplicity bridge:

- `H1`: There exist `n ≥ 3` and two multivariate complex polynomials `P, Q` whose zero germs
  at the origin are reduced and ambiently topologically equivalent, yet have distinct minimum
  monomial total degrees.
- `H2`: For every complex multivariate polynomial `P`, the Fréchet-derivative multiplicity
  `multiplicity (fun z => MvPolynomial.eval z P)` equals the minimum total degree among
  monomials in `P.support`.
-/

namespace OMA.R_wp_varieties_R3

open OMA.S_wp_varieties

/-- Subgoal 1: Existence of ambiently topologically equivalent reduced complex polynomial
germs in dimension `n ≥ 3` with distinct lowest monomial total degrees. -/
def H1 : Prop :=
  ∃ (n : ℕ), 3 ≤ n ∧
    ∃ (P Q : MvPolynomial (Fin n) ℂ),
      ReducedAtOrigin (fun z : Space n => MvPolynomial.eval z P) ∧
      ReducedAtOrigin (fun z : Space n => MvPolynomial.eval z Q) ∧
      AmbientEquivalent (fun z : Space n => MvPolynomial.eval z P)
        (fun z : Space n => MvPolynomial.eval z Q) ∧
      sInf {k : ℕ | ∃ m ∈ P.support, m.sum (fun _ e => e) = k} ≠
        sInf {k : ℕ | ∃ m ∈ Q.support, m.sum (fun _ e => e) = k}

/-- Subgoal 2: For any complex multivariate polynomial `P`, its analytic multiplicity at `0`
equals the minimum total degree of a monomial in `P.support`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℂ),
    OMA.S_wp_varieties.multiplicity (fun z : Space n => MvPolynomial.eval z P) =
      sInf {k : ℕ | ∃ m ∈ P.support, m.sum (fun _ e => e) = k}

theorem main : H1 → H2 → type_of% @OMA.S_wp_varieties.main := by
  intro h1 h2 htop
  rcases h1 with ⟨n, hn, P, Q, hredP, hredQ, heq, hne⟩
  have hmult := htop n
    (fun z : Space n => MvPolynomial.eval z P)
    (fun z : Space n => MvPolynomial.eval z Q)
    (by omega) hredP hredQ heq
  rw [h2 n P, h2 n Q] at hmult
  exact hne hmult

end OMA.R_wp_varieties_R3
