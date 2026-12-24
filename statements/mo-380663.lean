import Mathlib.Order.Lattice
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic

/-!
Source: https://mathoverflow.net/questions/380663
Credit: @Kay0k1

Why the HN flag is natural in the generic-fibre building. Take the bounded
lattice of subspaces of the generic fibre, with rank r and degree d of the
saturated extension. Rank is strictly increasing and modular, degree is
supermodular because saturation can only increase degree. Use integer
weights w = q d - p r for a rational cut p/q (q positive); only their
supermodularity is needed. Assume rank and weight are bounded above.

For w(top) <= 0 and some positive weight, there is a unique largest
maximizer M. On the poset of positive-weight vertices, joining with M
is an order preserving idempotent above both the identity and the
constant M. This is the two-step poset contraction of the destabilizing
part of the Tits building. For a maximal-slope cut (maximum weight zero
attained away from zero, total weight negative) the same construction
identifies the first HN term and contracts the maximal-slope subposet.
This proves the lattice mechanism, not the K-theory finiteness theorem.
-/

namespace OMA.S_mo_380663

variable {L : Type} [Lattice L] [BoundedOrder L]

def Vertex (w : L → ℤ) (c : ℤ) (x : L) : Prop :=
  x ≠ ⊥ ∧ x ≠ ⊤ ∧ c ≤ w x

theorem main :
    ∀ (L : Type) [Lattice L] [BoundedOrder L] (r : L → ℕ) (w : L → ℤ)
      (c : ℤ) (b : ℤ) (n : ℕ),
      StrictMono r → (∀ x, r x ≤ n) → (∀ x, w x ≤ b) →
      (∀ x y, w x + w y ≤ w (x ⊓ y) + w (x ⊔ y)) →
      w ⊤ < c → (∃ x, x ≠ ⊥ ∧ c ≤ w x) → w ⊥ ≤ c →
      ∃ m : L, Vertex w c m ∧ (∀ x, w x ≤ w m) ∧
        (∀ x, w x = w m → x ≤ m) ∧
        Monotone (fun x => x ⊔ m) ∧
        ∀ x, Vertex w c x → Vertex w c (x ⊔ m) ∧
          x ≤ x ⊔ m ∧ m ≤ x ⊔ m ∧ (x ⊔ m) ⊔ m = x ⊔ m := by
  sorry

end OMA.S_mo_380663
