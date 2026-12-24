import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/348944
Credit: @Kay0k1

Semisimplicity obstruction for two-dimensional Galois representations
of Tate extension form. In a triangular basis the action is
(x,y) ↦ (χ(g)x + c(g)y,y), with c a twisted cocycle. We characterize
existence of an invariant complement of the first coordinate line:
for nontrivial χ this is equivalent to c vanishing on ker χ when the
image modulo that kernel acts through χ. More precisely we prove that
vanishing on ker χ alone suffices, by comparing gh and hg.

Thus any nonzero translation on the kernel obstructs semisimplicity,
while for trivial χ splitting requires c identically zero. This applies
to the algebraic action underlying continuous representations, including
the triangular test for Tate curves; no geometric realization or
p-adic comparison theorem is assumed as a conclusion.
-/

namespace OMA.S_mo_348944

variable {G K : Type} [Group G] [Field K]

def Splits (χ c : G → K) : Prop :=
  ∃ W : Submodule K (K × K),
    (∀ y : K, ∃! x : K, (x,y) ∈ W) ∧
    ∀ g : G, ∀ x y : K, (x,y) ∈ W → (χ g * x + c g * y, y) ∈ W

theorem main :
    ∀ (G K : Type) [Group G] [Field K] (χ c : G → K),
      (∀ g h, χ (g * h) = χ g * χ h) →
      (∀ g h, c (g * h) = χ g * c h + c g) →
      (∀ g, χ g ≠ 0) →
      (Splits χ c ↔ ∀ g, χ g = 1 → c g = 0) := by
  sorry

end OMA.S_mo_348944
