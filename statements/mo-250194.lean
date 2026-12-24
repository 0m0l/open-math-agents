import Mathlib

/-!
# Is pos(n) an algorithmic counter?

Source: https://mathoverflow.net/questions/250194
Credit: @SirMacke

Natural numbers are `𝐍 = {1, 2, …}`; for `f : 𝐍 → 𝐍` put `F(n) = max_{1 ≤ k ≤ n} f(k)`.
For an algorithm `A` computing `f`, `‖f‖_A(n)` is the number of Turing machine steps `A` needs to
compute `f(n)`. A "polynomial" `𝐍 → 𝐍` is a function that differs from a real polynomial by
less than `1` for almost all `n`.

* `f` is a *fast counter* if there are an algorithm `A` and a polynomial `p` with
  `‖f‖_A(n) ≤ p(n) / n! · F(n)` for all `n`;
* `f` is a *slow counter* if for every algorithm `A` (computing `f`) there is a polynomial `q`
  with `‖f‖_A(n) ≥ F(n) / (n! · q(n))` for all `n`;
* `f` is an *algorithmic counter* if it is both.

Question: is `pos(n)`, the number of partial orders on `{0, …, n-1}`, an algorithmic counter?
We state the affirmative answer.

Formalization choices (standard reading):
* The source fixes a universal Turing machine; we use Mathlib's model of Turing machines
  (`Turing.FinTM2`, finitely many stacks, step function `FinTM2.step`), with input `n` and
  output `f(n)` written in binary over the alphabet `Bool` (`Computability.encodingNatBool`).
  An algorithm is such a machine (`Turing.TM2ComputableAux Bool Bool`).
* `ComputesWithin A f n m` says that on input `n` machine `A` halts with output `f(n)` within
  `m` steps; since the machine is deterministic, the least such `m` is `‖f‖_A(n)`. The bounds
  are stated for every admissible `m`, resp. for some `m`, which is equivalent to the bound for
  `‖f‖_A(n)` itself.
* The divisions are cleared: `‖f‖_A(n) ≤ p(n)/n! · F(n)` becomes `n! · ‖f‖_A(n) ≤ p(n) · F(n)`
  and `‖f‖_A(n) ≥ F(n)/(n! q(n))` becomes `F(n) ≤ n! · q(n) · ‖f‖_A(n)` (for `q(n) = 0` the
  source expression is undefined; the cleared form then demands `F(n) = 0`).
* Partial orders are reflexive, antisymmetric, transitive relations, encoded as `Bool`-valued
  relations on `Fin n` (so that they form a finite type); `pos 1 = 1, pos 2 = 3, pos 3 = 19`.
-/

open Turing Computability

namespace OMA.S_mo_250194

/-- A function `𝐍 → 𝐍` within distance `< 1` of a real polynomial for all large `n`. -/
def IsNearPolynomial (p : ℕ → ℕ) : Prop :=
  ∃ P : Polynomial ℝ, ∀ᶠ n in Filter.atTop, |(p n : ℝ) - P.eval (n : ℝ)| < 1

/-- `F(n) = max_{1 ≤ k ≤ n} f(k)`. -/
def runMax (f : ℕ → ℕ) (n : ℕ) : ℕ := (Finset.Icc 1 n).sup f

/-- On input `n` (in binary), machine `A` halts with output `f n` (in binary) within `m` steps. -/
def ComputesWithin (A : TM2ComputableAux Bool Bool) (f : ℕ → ℕ) (n m : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (encodingNatBool.encode n))
    (Option.some (List.map A.outputAlphabet.invFun (encodingNatBool.encode (f n)))) m)

/-- Machine `A` computes `f` on `𝐍 = {1, 2, …}`. -/
def Computes (A : TM2ComputableAux Bool Bool) (f : ℕ → ℕ) : Prop :=
  ∀ n, 1 ≤ n → ∃ m, ComputesWithin A f n m

/-- Definition 1: fast counter. -/
def IsFastCounter (f : ℕ → ℕ) : Prop :=
  ∃ A : TM2ComputableAux Bool Bool, Computes A f ∧
    ∃ p : ℕ → ℕ, IsNearPolynomial p ∧
      ∀ n, 1 ≤ n → ∃ m, ComputesWithin A f n m ∧ n.factorial * m ≤ p n * runMax f n

/-- Definition 2: slow counter. -/
def IsSlowCounter (f : ℕ → ℕ) : Prop :=
  ∀ A : TM2ComputableAux Bool Bool, Computes A f →
    ∃ q : ℕ → ℕ, IsNearPolynomial q ∧
      ∀ n, 1 ≤ n → ∀ m, ComputesWithin A f n m → runMax f n ≤ n.factorial * q n * m

/-- Definition 3: algorithmic counter. -/
def IsAlgorithmicCounter (f : ℕ → ℕ) : Prop :=
  IsFastCounter f ∧ IsSlowCounter f

/-- Partial orders on `{0, …, n-1}`, as `Bool`-valued relations. -/
def IsPartialOrderRel {n : ℕ} (r : Fin n → Fin n → Bool) : Prop :=
  (∀ a, r a a = true) ∧ (∀ a b, r a b = true → r b a = true → a = b) ∧
    (∀ a b c, r a b = true → r b c = true → r a c = true)

instance {n : ℕ} : DecidablePred (@IsPartialOrderRel n) := fun _ => by
  unfold IsPartialOrderRel; infer_instance

/-- `pos n`: the number of partial orders on `{0, …, n-1}`. -/
def pos (n : ℕ) : ℕ := Fintype.card {r : Fin n → Fin n → Bool // IsPartialOrderRel r}

theorem main : IsAlgorithmicCounter pos := by
  sorry

end OMA.S_mo_250194
