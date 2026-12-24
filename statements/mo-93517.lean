import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Choose

/-!
Source: https://mathoverflow.net/questions/93517
Credit: @Kay0k1

Effective Cech descent for discrete locales, on the zero-truncated
objects. A sheaf on a discrete locale is a family of sets; an equivariant
sheaf on the kernel pair has transport along each arrow, with the unit
and triple-overlap laws. We characterize exactly when pullback gives
an equivalence, proving both essential surjectivity and unique descent
of all equivariant maps. The test includes empty fibers and arbitrary
sets of objects. It does not assert a presentation for general higher
toposes or descent of untruncated spaces.
-/

namespace OMA.S_mo_93517

variable {L T : Type} (p : L → T)

structure Action where
  E : L → Type
  tr : ∀ i j, p i = p j → E i → E j
  unit : ∀ i x, tr i i rfl x = x
  comp : ∀ i j k h g x, tr j k g (tr i j h x) = tr i k (h.trans g) x

def Descent : Prop :=
  (∀ D : Action p, ∃ (F : T → Type) (e : ∀ i, D.E i ≃ F (p i)),
    ∀ i j (h : p i = p j) x, e j (D.tr i j h x) = h ▸ e i x) ∧
  (∀ (F G : T → Type) (u : ∀ i, F (p i) → G (p i)),
    (∀ i j (h : p i = p j) x, u j (h ▸ x) = h ▸ u i x) →
    ∃! v : ∀ t, F t → G t, ∀ i, v (p i) = u i)

theorem main :
    ∀ (X Y : Type) (f : X → Y), Descent f ↔ Function.Surjective f := by
  sorry

end OMA.S_mo_93517
