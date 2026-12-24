import Mathlib

/-!
# Eigenspaces and covering relations of twisted involutions

Source: https://mathoverflow.net/questions/300822/eigenspaces-and-covering-relations-of-twisted-involutions

Let an involution θ of a connected complex reductive group preserve a maximal torus T
and a Borel subgroup containing T. Write W for the Weyl group. For a twisted involution w
(θ conjugates w to its inverse), let E₋(w) be the minus-one eigenspace of wθ on the
dual of the Lie algebra of T. If w covers v in the Bruhat subposet of twisted involutions,
is E₋(w) / (E₋(w) ∩ E₋(v)) one-dimensional? We state the general question as displayed
in the post, which also applies to covers with both endpoints in the indicated orbit image.

We work on the real span of the roots of the reduced crystallographic root system.
Complexification preserves dimension, and the central summand of the torus contributes
the same minus-one eigenspace at both endpoints, so it cancels in the quotient.
Choose an invariant positive definite inner product and a θ-fixed point q in the open
positive chamber. Such a q exists by averaging any point of the chamber with its
θ-image. A root is positive exactly when its inner product with q is positive.

Coxeter length counts positive roots whose pairing with w(q) is negative. This is
the inversion count for w⁻¹, which equals that for w. Strict Bruhat comparison is the
transitive closure of left root-reflection steps increasing Coxeter length. The geometric
orientation on such a step is that q and a(q) are on the same side of the reflecting
hyperplane (the usual positive-root criterion for ℓ(a) < ℓ(sα a)).

For a pair of comparable twisted involutions we use the equivalent numerical cover
criterion from the Richardson–Springer rank formula for the induced Bruhat order:
the rank is (ℓ(w) + dim E₋(w) − dim E₋(1)) / 2. Hence a cover is a strict comparison
with an increase of two in ℓ + dim E₋. This uses the published cover characterization
as the encoding of the hypothesis. No division or truncated subtraction is used in
the Lean cover predicate.

Rank formula: Richardson and Springer, *The Bruhat order on symmetric varieties*,
Geom. Dedicata 35 (1990), and Hultman, *Fixed points of involutive automorphisms
of the Bruhat order*, §4 (https://arxiv.org/abs/math/0403095).
-/

namespace OMA.S_mo_300822

noncomputable section

open scoped RealInnerProductSpace
open Module

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Roots (n r : ℕ) := RootPairing (Fin r) ℝ (Space n) (Space n)

variable {n r : ℕ} (P : Roots n r)

/-- The real linear action of a root-system automorphism. -/
def act (a : RootPairing.Aut P) : Space n →ₗ[ℝ] Space n :=
  (RootPairing.Equiv.weightHom P a).toLinearMap

/-- Twisted involutions are the elements whose product with θ squares to the identity. -/
def Twisted (θ : RootPairing.Aut P) (a : P.weylGroup) : Prop :=
  (a.val * θ) * (a.val * θ) = 1

/-- The negative eigenspace on the real span of the roots. -/
def negative (θ : RootPairing.Aut P) (a : P.weylGroup) : Submodule ℝ (Space n) :=
  Module.End.eigenspace (act P (a.val * θ)) (-1)

/-- The length associated with the positive system determined by q. -/
noncomputable def coxeterLength (q : Space n) (a : P.weylGroup) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin r =>
    0 < ⟪P.root i, q⟫ ∧ ⟪P.root i, act P a.val q⟫ < 0).card

/-- An increasing step in the Bruhat graph, oriented by the positive chamber. -/
def BruhatStep (q : Space n) (a b : P.weylGroup) : Prop :=
  ∃ i : Fin r, b = RootPairing.weylGroup.ofIdx P i * a ∧
    0 < ⟪P.root i, q⟫ * ⟪P.root i, act P a.val q⟫ ∧
    coxeterLength P q a < coxeterLength P q b

/-- For twisted endpoints, strict comparison and a rank increase of one encode a cover. -/
def TwistedCover (θ : RootPairing.Aut P) (q : Space n) (v w : P.weylGroup) : Prop :=
  Relation.TransGen (BruhatStep P q) v w ∧
    coxeterLength P q w + finrank ℝ (negative P θ w) =
      coxeterLength P q v + finrank ℝ (negative P θ v) + 2

theorem main : ∀ (n r : ℕ) (P : Roots n r) [P.IsRootSystem] [P.IsReduced] [P.IsCrystallographic]
    (θ : RootPairing.Aut P) (hθ : θ * θ = 1)
    (hθMetric : ∀ x y, ⟪act P θ x, act P θ y⟫ = ⟪x, y⟫)
    (hMetric : ∀ (i : Fin r) (x : Space n),
      P.coroot' i x * ⟪P.root i, P.root i⟫ = 2 * ⟪P.root i, x⟫)
    (q : Space n) (hq : ∀ i : Fin r, ⟪P.root i, q⟫ ≠ 0) (hθq : act P θ q = q)
    (v w : P.weylGroup) (hv : Twisted P θ v) (hw : Twisted P θ w)
    (hCover : TwistedCover P θ q v w),
    finrank ℝ ((negative P θ w) ⧸
      ((negative P θ v).comap (negative P θ w).subtype)) = 1 := by
  sorry

end

end OMA.S_mo_300822
