import FormalConjectures.Millennium.PvsNP

/-!
# Impagliazzo–Wigderson / Nisan–Wigderson PRG Majority Derandomization Reduction for `P = BPP`

This reduction splits `ComplexityTheory.P_eq_BPP` (`P = BPP`) into two cleanly separated
components along the classical Hardness-vs.-Randomness / PRG derandomization frontier:

* `H1` (PRG Majority Derandomization — provable): If every polynomial-time verifier
  `V : (List Bool × List Bool) → Bool` with polynomial randomness `p(|x|)` admits a
  polynomial-time pseudorandom generator `G : (List Bool × ℕ) → List Bool` over `q(|x|) > 0`
  seeds (indexed `i < q(|x|)` with unary length parameter `1^|x| = List.replicate x.length true`)
  that fools `V(x, ·)` with advantage strictly less than `1/6`, then `P = BPP`.
* `H2` (Open PRG frontier — Impagliazzo–Wigderson 1997 / Nisan–Wigderson 1994): Existence of
  such a polynomial-time `< 1/6`-fooling pseudorandom generator for every polynomial-time
  verifier `V` and polynomial randomness bound `p`.
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R3

/-- PRG Majority Derandomization: existence of polynomial-time `< 1/6`-fooling pseudorandom
generators with polynomially many seeds implies `P = BPP`. -/
def H1 : Prop :=
  (∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime V →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length true, i)).length = p.eval x.length) ∧
        6 * |((2 ^ p.eval x.length : ℤ) *
            (((Finset.range (q.eval x.length)).filter
              fun i => V (x, G (List.replicate x.length true, i)) = true).card : ℤ) -
          ((q.eval x.length : ℕ) : ℤ) *
            ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card : ℤ))| <
          ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ)) →
  ComplexityTheory.P = ComplexityTheory.BPP

/-- Open Hardness-vs.-Randomness / Nisan–Wigderson PRG frontier: every polynomial-time verifier
`V(x, r)` with polynomial randomness `p(|x|)` is `< 1/6`-fooled by a polynomial-time generator
`G(1^|x|, i)` over `q(|x|) > 0` seeds. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (V : (List Bool × List Bool) → Bool),
    ComplexityTheory.IsPolyTime V →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length true, i)).length = p.eval x.length) ∧
        6 * |((2 ^ p.eval x.length : ℤ) *
            (((Finset.range (q.eval x.length)).filter
              fun i => V (x, G (List.replicate x.length true, i)) = true).card : ℤ) -
          ((q.eval x.length : ℕ) : ℤ) *
            ((Finset.univ.filter
              fun r : Fin (p.eval x.length) → Bool => V (x, List.ofFn r) = true).card : ℤ))| <
          ((q.eval x.length : ℕ) : ℤ) * (2 ^ p.eval x.length : ℤ)

theorem main : H1 → H2 → type_of% @ComplexityTheory.P_eq_BPP :=
  fun h1 h2 => h1 h2

end OMA.R_ComplexityTheory_P_eq_BPP_R3
