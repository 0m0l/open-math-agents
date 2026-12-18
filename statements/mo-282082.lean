import Mathlib

/-!
# A non-split projective representation of O(1,1)

Source: https://mathoverflow.net/questions/282082

Question 2 asks whether there can be nontrivial central extensions or whether
all projective phases come from failure of simple connectedness. We answer
the existence question for the full pseudo-orthogonal group O(1,1) in the body
of the post. It has an irreducible continuous complex projective representation
in dimension two whose scalar central extension does not split, even as an
abstract group. The representation is projectively trivial on the identity
component.

In light cone coordinates the preserved quadratic form is (xy). Each
isometry either preserves or swaps the two null axes, and hence has the
unique form ((-1)^s \operatorname{diag}(e^t,e^{-t}) S^r), where (S) swaps
the coordinates, (t\in\mathbb R), and (s,r\in\{0,1\}). The product topology
in these coordinates makes each of the four components a copy of the real
line. The identity component has (s=r=0).

We specify the projective representation by continuous invertible matrix
representatives with normalized identity and scalar multiplication law.
An invariant complex subspace for these representatives is exactly an
invariant subspace for the projective action. A splitting of the pullback
of the scalar extension is exactly a choice of nonzero scalar for each
representative that makes the rephased representatives multiplicative.
-/

namespace OMA.S_mo_282082

/-- Rapidity, common sign, and null-axis swap. -/
abbrev LorentzPlane := ℝ × Bool × Bool

/-- Multiplication in light cone coordinates. -/
def lorentzMul (g h : LorentzPlane) : LorentzPlane :=
  (g.1 + (if g.2.2 then -h.1 else h.1), Bool.xor g.2.1 h.2.1, Bool.xor g.2.2 h.2.2)

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec := Fin 2 → ℂ

theorem main :
    ∃ F : LorentzPlane → Mat,
      Continuous F ∧
      (∀ g, (F g).det ≠ 0) ∧
      F (0, false, false) = 1 ∧
      (∀ g h, ∃ c : ℂˣ, F g * F h = (c : ℂ) • F (lorentzMul g h)) ∧
      (∀ t : ℝ, F (t, false, false) = 1) ∧
      (∀ W : Submodule ℂ Vec,
        (∀ g v, v ∈ W → (F g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
      ¬ ∃ c : LorentzPlane → ℂˣ, ∀ g h,
        ((c g : ℂ) • F g) * ((c h : ℂ) • F h) =
          (c (lorentzMul g h) : ℂ) • F (lorentzMul g h) := by
  sorry

end OMA.S_mo_282082
