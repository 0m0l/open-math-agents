import Mathlib

/-! # Computing Gröbner basis elements of some constant degree
Source: https://mathoverflow.net/questions/322898

Special class: monomial ideals given by finite lists of monomial generators.
The executable algorithm returns exponents (repetitions immaterial) and a count
of its monomial strict-divisibility tests. The degree cutoff precedes these tests.
-/
namespace OMA.S_mo_322898
abbrev Exp (n : ℕ) := Fin n →₀ ℕ

def undominated {n} (a : Exp n) : List (Exp n) → Bool × ℕ
 | [] => (true, 0)
 | b :: bs => if b < a then (false, 1) else
     let r := undominated a bs
     (r.1, r.2 + 1)

def scan {n} (pool : List (Exp n)) : List (Exp n) → List (Exp n) × ℕ
 | [] => ([], 0)
 | a :: as =>
    let r := undominated a pool
    let t := scan pool as
    (if r.1 then a :: t.1 else t.1, r.2 + t.2)

def low {n} (s : List (Exp n)) (d : ℕ) :=
 let t := s.filter (fun a => decide ((∑ i, a i) ≤ d))
 scan t t

noncomputable abbrev term (K : Type*) [Field K] {n} (a : Exp n) := (MvPolynomial.monomial a) (1 : K)

/-- At most quadratically many divisibility tests suffice. For every term order,
the returned exponents are exactly the degree-bounded part of a reduced monomial
Gröbner basis: basis elements belong to the ideal, their leading monomials divide
all leading terms in the ideal, and distinct basis monomials do not divide one another. -/
theorem main : ∀ (n : ℕ) (K : Type*) [Field K] (m : MonomialOrder (Fin n))
    (s : List (Exp n)),
    let I := Ideal.span (term K '' {a | a ∈ s})
    ∃ B : Set (Exp n), B.Finite ∧
      (∀ a ∈ B, term K a ∈ I) ∧
      (∀ f ∈ I, f ≠ 0 → ∃ a ∈ B, term K a ∣ m.leadingTerm f) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≤ b → a = b) ∧
      ∀ d : ℕ, (low s d).2 ≤ s.length * s.length ∧
        ∀ a, a ∈ (low s d).1 ↔ a ∈ B ∧ (term K a).totalDegree ≤ d := by sorry
end OMA.S_mo_322898
