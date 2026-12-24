import Mathlib

/-!
# Polynomial-time distribution-free PAC learning of DNF

Source: L. G. Valiant, A theory of the learnable, Comm. ACM 27 (1984); A. R. Klivans and
R. A. Servedio, Learning DNF in time `2^{Õ(n^{1/3})}`, J. Comput. System Sci. 68 (2004).
Problem: https://lefttosolve.com/cs/p/g-pac-learn-dnf
Credit: @nlhoahiep

Are polynomial-size DNF formulas PAC-learnable in polynomial time under arbitrary distributions?

Conventions (Valiant's model, improper learning: any hypothesis evaluable in polynomial time):
* An `s`-term DNF on `n` variables is a list of at most `s` terms, each a list of literals
  `(i, b)` meaning `xᵢ = b`; it accepts `x` when some term has all its literals true.
* The learner gets `n`, `s`, `a`, `b` in unary (accuracy `ε = 1/a`, confidence `δ = 1/b`), then
  `m = M(n + s + a + b)` labelled examples `(x, f x)` with `x` drawn independently from an arbitrary
  distribution `D` on `{0,1}ⁿ`, then `R(n + s + a + b)` fair coins, for polynomials `M`, `R`. It
  outputs a hypothesis `h` (a bit string), evaluated by a fixed evaluator `E (pair h x)`.
* Learner and evaluator are deterministic polynomial-time maps on bit strings (Mathlib's
  `Turing.TM2ComputableInPolyTime`, finite stack alphabets). Then `h` has polynomial length, so
  evaluation takes polynomial time in `n + s + a + b`.
* Requirement: for all `n, s, a, b ≥ 1`, every `s`-term DNF `f` and every distribution `D`, with
  probability at least `1 - 1/b` over the examples and coins, the error
  `D {x | E (pair h x) ≠ f x}` is at most `1/a`.
* `main` states that such a learner exists. Its negation answers the question too.
-/

namespace OMA.S_g_pac_learn_dnf

/-- `g : List Bool → List Bool` is computable in deterministic polynomial time by a
finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- A DNF on `n` variables: a list of terms, each a list of literals `xᵢ = b`. -/
abbrev DNF (n : ℕ) := List (List (Fin n × Bool))

/-- The value of a DNF at `x`. -/
def DNF.eval {n : ℕ} (f : DNF n) (x : Fin n → Bool) : Bool :=
  f.any fun t => t.all fun l => x l.1 == l.2

/-- A hypothesis and a point, as one bit string: the bits of `h` doubled, then `[false, false]`,
then `x`. -/
def pair (h x : List Bool) : List Bool :=
  h.flatMap (fun b => [true, b]) ++ [false, false] ++ x

/-- `k` in unary, followed by a separator. -/
def unary (k : ℕ) : List Bool :=
  List.replicate k true ++ [false]

/-- The learner's input: the parameters, the labelled examples, the coins. -/
def learnerInput {n m r : ℕ} (s a b : ℕ) (f : DNF n) (S : Fin m → Fin n → Bool)
    (coins : Fin r → Bool) : List Bool :=
  unary n ++ unary s ++ unary a ++ unary b ++
    (List.finRange m).flatMap (fun i => List.ofFn (S i) ++ [f.eval (S i)]) ++ List.ofFn coins

/-- The error of hypothesis `h` (evaluated by `E`) against `f` under the distribution `D`. -/
noncomputable def error {n : ℕ} (E : List Bool → Bool) (D : (Fin n → Bool) → ℝ) (f : DNF n)
    (h : List Bool) : ℝ :=
  ∑ x, if E (pair h (List.ofFn x)) = f.eval x then 0 else D x

/-- A distribution on `{0,1}ⁿ`. -/
def IsDistribution {n : ℕ} (D : (Fin n → Bool) → ℝ) : Prop :=
  (∀ x, 0 ≤ D x) ∧ ∑ x, D x = 1

/-- Polynomial-size DNF is PAC-learnable in polynomial time under arbitrary distributions.
(A proof of the negation answers the question too.) -/
theorem main : ∃ (L : List Bool → List Bool) (E : List Bool → Bool) (M R : Polynomial ℕ),
    PolyTimeFun L ∧ PolyTimeBool E ∧
    ∀ (n s a b : ℕ), 1 ≤ a → 1 ≤ b → ∀ (f : DNF n), f.length ≤ s →
      ∀ D : (Fin n → Bool) → ℝ, IsDistribution D →
        1 - 1 / (b : ℝ) ≤ ∑ S : Fin (M.eval (n + s + a + b)) → Fin n → Bool,
          (∏ i, D (S i)) *
            (((Finset.univ.filter fun coins : Fin (R.eval (n + s + a + b)) → Bool =>
                error E D f (L (learnerInput s a b f S coins)) ≤ 1 / (a : ℝ)).card : ℝ) /
              2 ^ R.eval (n + s + a + b)) := by
  sorry

end OMA.S_g_pac_learn_dnf
