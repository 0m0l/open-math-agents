import Mathlib

/-!
# The Ackermann function is definable in System T but not primitive recursive

Source: https://mathoverflow.net/questions/319968 (System T, System F and arithmetical
hierarchy). A claim in a comment on the question: the Ackermann function is definable in
System T but is not primitive recursive (System T allows definitions by recursion of functions
ℕ → A for any type A, including a function type, whereas ordinary primitive recursion only
defines functions ℕ^k → ℕ).

Formalization. `F` is defined by the System T recursor at the function type ℕ → ℕ
(`Nat.rec` with motive ℕ → ℕ): F 0 = succ and F (m + 1) = fun n => (F m)^[n + 1] 1, and
A m n = F m n. Then A satisfies the Ackermann equations
A 0 n = n + 1, A (m + 1) 0 = A m 1, A (m + 1) (n + 1) = A m (A (m + 1) n),
and A is not primitive recursive: neither as a two-argument function (`Primrec₂`) nor its
diagonal n ↦ A n n (`Nat.Primrec`).

The question itself (the place of the System T and System F definable sets in the arithmetical
hierarchy) is not stated here; only the comment's claim.

Credit: @yhay81
-/

namespace OMA.S_mo_319968

/-- The System T definition: recursion on m at type ℕ → ℕ. -/
def F (m : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) Nat.succ (fun _ f => fun n => f^[n + 1] 1) m

/-- A m n = F m n. -/
def A (m n : ℕ) : ℕ := F m n

theorem main :
    (∀ n, A 0 n = n + 1) ∧ (∀ m, A (m + 1) 0 = A m 1) ∧
    (∀ m n, A (m + 1) (n + 1) = A m (A (m + 1) n)) ∧
    ¬ Primrec₂ A ∧ ¬ Nat.Primrec (fun n => A n n) := by sorry

end OMA.S_mo_319968
