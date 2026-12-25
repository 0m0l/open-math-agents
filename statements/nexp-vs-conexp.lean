import Mathlib

/-!
# Is NEXP closed under complement?

Source: https://doi.org/10.46298/lmcs-21(4:23)2025
Credit: @nlhoahiep

Question, as the problem states it: "Is the class of languages decidable in nondeterministic
exponential time (2^{poly(n)}) closed under complement?"

Conventions:
* Languages are sets of bit strings. `NEXP` is used in its witness form: `L ∈ NEXP` when there is a
  polynomial `p`, a deterministic machine and the time bound `2^{p(n)}` such that `x ∈ L` exactly
  when some witness of length at most `2^{p(|x|)}` makes the machine accept `⟨x, w⟩` within
  `2^{p(|x|)}` steps. This is the standard equivalent of a nondeterministic machine running in
  exponential time (guess the computation, then check it); the machine is Mathlib's `FinTM2`, run
  with `TM2OutputsInTime` so that the number of steps is explicit, and `pair` is a self-delimiting
  pairing.
* Closure under complement is: for every `L ∈ NEXP`, the complement of `L` is in `NEXP`.

`main` states the positive answer (`NEXP = coNEXP`). Its negation is the negative answer.
-/

namespace OMA.S_nexp_vs_conexp

open Turing

/-- Languages are sets of bit strings. -/
abbrev Lang := List Bool → Prop

/-- The self-delimiting pairing `⟨x, w⟩`: `x` doubled, then `01`, then `w`. -/
def pair (x w : List Bool) : List Bool :=
  (x.flatMap fun b => [b, b]) ++ [false, true] ++ w

/-- The machine accepts `z` within `t` steps, i.e. outputs `[true]`. -/
def AcceptsIn (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (z : List Bool) (t : ℕ) :
    Prop :=
  Nonempty (TM2OutputsInTime M (z.map e.invFun) (some ([true].map e'.invFun)) t)

/-- `L ∈ NEXP`, in witness form. -/
def InNEXP (L : Lang) : Prop :=
  ∃ (M : FinTM2) (e : M.Γ M.k₀ ≃ Bool) (e' : M.Γ M.k₁ ≃ Bool) (p : Polynomial ℕ),
    (∀ k, Finite (M.Γ k)) ∧
    ∀ x, L x ↔ ∃ w : List Bool, w.length ≤ 2 ^ p.eval x.length ∧
      AcceptsIn M e e' (pair x w) (2 ^ p.eval x.length)

/-- NEXP is closed under complement. -/
theorem main : ∀ L : Lang, InNEXP L → InNEXP (fun x => ¬ L x) := by
  sorry

end OMA.S_nexp_vs_conexp
