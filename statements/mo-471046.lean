import Mathlib.Order.SuccPred.Limit
import Mathlib.Order.Hom.Basic

/-!
# Order automorphisms of the ordinals never shift by exactly one

Source: https://mathoverflow.net/questions/471046, comment by Joel David Hamkins on the
question: automorphisms of models of set theory can move ordinals, but they never change the
rank by exactly one, since the ordinals follow the even/odd pattern. The asker replies that
one aim of the proposed theory is a one-type shift automorphism and hopes that the even/odd
problem can be bypassed.

Credit: @yhay81

The even/odd pattern is that every ordinal is uniquely `λ + n` with `λ` a limit (or `0`) and
`n` a natural number, and its parity is that of `n`. Here the ordinals are modelled by any
linear order `α` (in the lowest universe) with a successor function (`SuccOrder`) and no
largest element, in which every element is `succ^[n] λ` for some natural number `n` and
some `λ` that is not a successor (`Order.IsSuccPrelimit`, which includes the least element). The statement says:

* an order automorphism `f` maps `succ^[n] λ` to `succ^[n] λ'` with `λ'` again a limit, so
  it keeps the finite part `n`, and with it the parity;
* consequently `f x ≠ succ x` for every `x`: no automorphism shifts an ordinal by exactly one.

The hypothesis that every element is a limit plus a finite number of steps is needed: in `ℤ`
the successor map itself is an order automorphism.

Not stated here: Hamkins's remark is about automorphisms of whole models of set theory, whose
ordinals need not be well-ordered from outside; there the parity is preserved because it is
definable in the model. Only the order-theoretic mechanism is formalized, and the asker's
axioms for the inverted hierarchy are not.
-/

namespace OMA.S_mo_471046

theorem main :
    ∀ {α : Type} [LinearOrder α] [SuccOrder α] [NoMaxOrder α],
      (∀ x : α, ∃ l : α, ∃ n : ℕ, Order.IsSuccPrelimit l ∧ x = Order.succ^[n] l) →
      ∀ f : α ≃o α,
        (∀ (l : α) (n : ℕ), Order.IsSuccPrelimit l →
            ∃ l' : α, Order.IsSuccPrelimit l' ∧ f (Order.succ^[n] l) = Order.succ^[n] l') ∧
          ∀ x : α, f x ≠ Order.succ x := by
  sorry

end OMA.S_mo_471046
