import Mathlib

/-!
# A stretch-by-one generator whose range meets every infinite NP set

Source: https://arxiv.org/abs/2208.11642
Credit: @nlhoahiep

Question, as the problem states it: "Determine whether there exists a polynomial-time computable
function g : {0,1}* → {0,1}* such that (1) |g(x)| = |x| + 1 for every binary string x, and (2) for
every infinite language A ⊆ {0,1}* with A ∈ NP, A ∩ Rng(g) ≠ ∅", where
"Rng(g) = {g(x) : x ∈ {0,1}*}" and "NP is the class of languages decided by a nondeterministic
Turing machine in time polynomial in the input length".

Conventions:
* Strings are `List Bool`. "Polynomial-time computable" is Mathlib's
  `Turing.TM2ComputableInPolyTime` on bit strings, with every stack alphabet of the machine finite.
* `NP` is used in its witness form, which is the standard equivalent of a nondeterministic
  polynomial-time machine (guess the witness, then check it): `L ∈ NP` when a polynomial-time
  function accepts `⟨x, w⟩` for some witness `w` of polynomially bounded length, with `pair`
  self-delimiting.
* An infinite language is one whose set of words is infinite (`Set.Infinite`).

`main` states the positive answer (such a `g` exists). Its negation is the negative answer.
-/

namespace OMA.S_np_intersecting_proof_complexity_generator

open Turing

/-- `f` is computed by a Turing machine in polynomial time. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (c.tm.Γ k)

/-- Languages are sets of bit strings. -/
abbrev Lang := List Bool → Prop

/-- The self-delimiting pairing `⟨x, w⟩`: `x` doubled, then `01`, then `w`. -/
def pair (x w : List Bool) : List Bool :=
  (x.flatMap fun b => [b, b]) ++ [false, true] ++ w

/-- `L ∈ NP`: a polynomial-time verifier with polynomially long witnesses. -/
def InNP (L : Lang) : Prop :=
  ∃ (f : List Bool → List Bool) (p : Polynomial ℕ), PolyTime f ∧
    ∀ x, L x ↔ ∃ w, w.length ≤ p.eval x.length ∧ f (pair x w) = [true]

/-- Some stretch-by-one polynomial-time generator meets every infinite NP set. -/
theorem main : ∃ g : List Bool → List Bool, PolyTime g ∧ (∀ x, (g x).length = x.length + 1) ∧
    ∀ A : Lang, InNP A → {x | A x}.Infinite → ∃ x, A (g x) := by
  sorry

end OMA.S_np_intersecting_proof_complexity_generator
