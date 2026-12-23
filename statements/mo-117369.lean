import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
Deduction from strong Torelli, as asked, with a necessary qualification
about translations. X is the curve, G its automorphism group, J the
Jacobian, a the Abel map and H the group preserving the principal
polarization as group automorphisms. The signed lifting and faithfulness
parts of strong Torelli are inputs. No assumption about whether inversion
lifts, nor any decomposition of H, is made.

Use divisor data of the nonconstant meromorphic functions F on X, with
values in the sphere S. Fibres count multiplicity. We use Abel's theorem
(fibres have equal Abel sum, and disjoint equivalent pairs are the zero
and pole fibres of a meromorphic function) and the ordinary quadratic
cover fact that the deck group acts transitively on each fibre. These
are background theorems, not a formal proof of Torelli or Abel. The
existence of a map of degree two is the definition of hyperellipticity.
The sign group ℤˣ has two elements.
-/
namespace OMA.S_mo_117369

theorem main :
    ∀ (X G J H F S : Type) [Infinite X] [Group G] [MulAction G X]
      [AddCommGroup J] [Group H] [DistribMulAction H J] [FaithfulSMul H J]
      (a : X → J) (i : G →* H) (z : H) (deg : F → ℕ)
      (value : F → X → S) (fiber : F → S → Multiset X),
    Function.Injective a →
    AddSubgroup.closure {t | ∃ p q, t = a p - a q} = ⊤ →
    Function.Injective i → (∀ h, ∃ g, h = i g ∨ h = i g * z) →
    z ≠ 1 → (∀ t : J, z • t = -t) →
    (∀ g p q, i g • (a p - a q) = a (g • p) - a (g • q)) →
    (∀ f s, (fiber f s).card = deg f) →
    (∀ f p s, p ∈ fiber f s ↔ value f p = s) →
    (∀ f s t, ((fiber f s).map a).sum = ((fiber f t).map a).sum) →
    (∀ p q r s, p ≠ r → p ≠ s → q ≠ r → q ≠ s → a p + a q = a r + a s →
      ∃ (f : F) (u v : S), fiber f u = {p,q} ∧ fiber f v = {r,s}) →
    (∀ f, deg f = 2 → ∃ g : G, ∀ p q, value f q = value f p ↔ q = p ∨ q = g • p) →
    ((∃ g, i g = z) ↔ ∃ f, deg f = 2) ∧
    ((∃ f, deg f = 2) → ∃ e : G ≃* H, ∀ g, e g = i g) ∧
    ((¬ ∃ f, deg f = 2) → ∃ e : G × ℤˣ ≃* H, (∀ g, e (g,1) = i g) ∧ e (1,-1) = z) ∧
    (∀ (B : Type) [Group B] [MulAction B J],
      (∀ t : J, ∃ b : B, ∀ x : J, b • x = t + x) → Infinite B) := by
  sorry
end OMA.S_mo_117369
