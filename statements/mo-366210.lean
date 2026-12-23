import Mathlib

/-!
# Functions primitive recursive in a Sigma_1 oracle are Sigma_2 (and not Sigma_1 in general)
Source: https://mathoverflow.net/questions/366210

The asker recalls that every function primitive recursively definable from the characteristic
function of a recursively enumerable set (class PR^{Sigma_1}) is Sigma_2, and asks whether every
such function is Sigma_n-definable for some n and how low n can be (can it be 2?).

`PRS c` is the closure of the initial functions (zero, successor, projections, in the unary
pairing form used by Mathlib's `Nat.Primrec`) together with the oracle function `c` under
composition and primitive recursion.

Claim, for every r.e. set `S` with characteristic function `c`:
1. the graph `f x = z` of every `f` in `PRS c` is Sigma_2, that is of the form
   `exists a, forall b, R x z a b` with `R` computable (so n = 2 works);
2. this is sharp: for a suitable r.e. set `S` (the halting set) the class `PRS c` contains a
   function whose graph is not Sigma_1, that is not of the form `exists a, R x z a`
   with `R` computable.
-/

namespace OMA.S_mo_366210

/-- Primitive recursive functions (unary pairing form) with an extra oracle function `c`. -/
inductive PRS (c : ℕ → ℕ) : (ℕ → ℕ) → Prop
  | zero : PRS c fun _ => 0
  | succ : PRS c Nat.succ
  | left : PRS c fun n => n.unpair.1
  | right : PRS c fun n => n.unpair.2
  | oracle : PRS c c
  | pair {f g} : PRS c f → PRS c g → PRS c fun n => Nat.pair (f n) (g n)
  | comp {f g} : PRS c f → PRS c g → PRS c fun n => f (g n)
  | prec {f g} : PRS c f → PRS c g →
      PRS c (Nat.unpaired fun z n => n.rec (f z) fun y IH => g <| Nat.pair z <| Nat.pair y IH)

theorem main :
    (∀ (S : ℕ → Prop) (c : ℕ → ℕ), REPred S → (∀ n, (c n = 1 ↔ S n) ∧ (c n = 0 ↔ ¬ S n)) →
      ∀ f : ℕ → ℕ, PRS c f →
      ∃ R : ℕ → ℕ → ℕ → ℕ → Prop,
        ComputablePred (fun q : ℕ × ℕ × ℕ × ℕ => R q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
        ∀ x z, f x = z ↔ ∃ a, ∀ b, R x z a b) ∧
    (∃ (S : ℕ → Prop) (c : ℕ → ℕ), REPred S ∧ (∀ n, (c n = 1 ↔ S n) ∧ (c n = 0 ↔ ¬ S n)) ∧
      ∃ f : ℕ → ℕ, PRS c f ∧
      ¬ ∃ R : ℕ → ℕ → ℕ → Prop,
        ComputablePred (fun q : ℕ × ℕ × ℕ => R q.1 q.2.1 q.2.2) ∧
        ∀ x z, f x = z ↔ ∃ a, R x z a) := by
  sorry

end OMA.S_mo_366210
