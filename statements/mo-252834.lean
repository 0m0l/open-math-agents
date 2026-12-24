import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

/-!
Source: https://mathoverflow.net/questions/252834
Credit: @Kay0k1

Finite-group fixed-point model of the crossed product used in the
Green-Julg construction. Work algebraically with a ring B acted on
by G, and any ring A mapping to B with pointwise fixed image (trivial
action on A). Use left convolution and simultaneous translation of
both matrix indices, with the action on the entries.

The regular kernel identifies the convolution algebra bijectively with
the invariant matrices, carries convolution to matrix multiplication,
and respects both coefficient actions of A. The inverse is restriction
to the identity row. This proves the algebraic fixed-point step, not
the analytic completion, Kasparov descent or the full KK isomorphism.
-/

namespace OMA.S_mo_252834

variable {G B : Type} [Group G] [Ring B]

def kernel (α : G → (B ≃+* B)) (f : G → B) (i j : G) : B :=
  α i (f (i⁻¹*j))

def Fixed (α : G → (B ≃+* B)) (M : G → G → B) : Prop :=
  ∀ g i j, M (g*i) (g*j) = α g (M i j)

def conv [Fintype G] (α : G → (B ≃+* B)) (f h : G → B) (j : G) : B :=
  ∑ k : G, f k * α k (h (k⁻¹*j))

theorem main :
    ∀ (G A B : Type) [Group G] [Fintype G] [Ring A] [Ring B]
      (α : G → (B ≃+* B)) (ρ : A →+* B),
    (∀ b, α 1 b = b) → (∀ i j b, α (i*j) b = α i (α j b)) →
    (∀ g a, α g (ρ a) = ρ a) →
    (∀ M : G → G → B, Fixed α M ↔ ∃! f, kernel α f = M) ∧
    (∀ (f h : G → B) i j, kernel α (f+h) i j = kernel α f i j + kernel α h i j ∧
      kernel α (conv α f h) i j = ∑ k : G, kernel α f i k * kernel α h k j) ∧
    (∀ (a b : A) (f : G → B) i j,
      kernel α (fun g => ρ a * f g * ρ b) i j = ρ a * kernel α f i j * ρ b) := by
  sorry

end OMA.S_mo_252834
