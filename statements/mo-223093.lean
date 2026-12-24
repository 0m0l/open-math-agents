import Mathlib.Init

/-!
The ℚℓ question: yes in the usual constructible ℓ-adic sense
(ℓ invertible; use the standard finiteness hypotheses, e.g. varieties
over a field). This is not the ordinary discrete constant ℚℓ sheaf.
Represent the adic stalk of the proper direct image by the tower A
of finite coefficient stalks. Let B be fiber cohomology in degree i
and P fiber cohomology in degree i−1. Use the torsion proper base
change from the question, with its natural transition maps; properness
identifies ordinary and compact supports. We derive the inverse-limit
comparison including the derived-limit issue.

The Milnor sequence gives a surjection from continuous integral
fiber cohomology H onto lim B with kernel the cokernel of
δ(x)_n=x_n−transition(x_{n+1}) on the product of P. Its two
consequences are given below as onto and a criterion for injectivity.
Finite P make products compact: a countable closed system of adjacent
constraints with solutions at each finite stage has a solution.
This general compactness input does not assert solvability of δ.
We solve finite stages explicitly, then construct the comparison
and inverse. Tensoring this integral isomorphism with ℚℓ preserves
both inverse identities. No commuting of arbitrary étale stalks with
infinite inverse limits is needed.
-/
namespace OMA.S_mo_223093

abbrev Limit (A : Nat → Type) (a : ∀ n, A (n+1) → A n) :=
  {x : ∀ n, A n // ∀ n, a n (x (n+1)) = x n}

theorem main :
    ∀ (A B P : Nat → Type) (H : Type)
      (a : ∀ n, A (n+1) → A n) (b : ∀ n, B (n+1) → B n)
      (f : ∀ n, A n → B n) (g : ∀ n, B n → A n)
      (zero : ∀ n, P n) (δ : ∀ n, P n → P (n+1) → P n)
      (set : ∀ n, P n → P (n+1) → P n)
      (π : H → Limit B b),
    (∀ n x, g n (f n x) = x) → (∀ n y, f n (g n y) = y) →
    (∀ n x, f n (a n x) = b n (f (n+1) x)) →
    (∀ n z y, δ n (set n z y) y = z) →
    (∀ R : ∀ n, P n → P (n+1) → Prop,
      (∀ k : Nat, ∃ x : ∀ j, P j, ∀ n < k, R n (x n) (x (n+1))) →
      ∃ x : ∀ j, P j, ∀ n, R n (x n) (x (n+1))) →
    (∀ y, ∃ x, π x = y) →
    ((∀ z : ∀ j, P j, ∃ x : ∀ j, P j, ∀ n, δ n (x n) (x (n+1)) = z n) →
      ∀ x y, π x = π y → x = y) →
    ∃ F : Limit A a → H, (∀ x n, (π (F x)).val n = f n (x.val n)) ∧
      (∀ x y, F x = F y → x = y) ∧ ∀ y, ∃ x, F x = y := by
  sorry

end OMA.S_mo_223093
