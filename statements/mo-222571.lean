import Mathlib

/-!
# homotopy groups of an orbifold

Source: https://mathoverflow.net/questions/222571 (sphere, 3 November 2015)
Credit: @sobrien032

Question. "What are the homotopy groups of the quotient space
$\mathbb{H}^{3}/PSL(2,\mathbf{Z})$ ?"

`main` states that the quotient has one path component and trivial homotopy groups in every
positive degree at every basepoint. This is the ordinary topological answer of Igor Rivin,
https://mathoverflow.net/a/222573, with the cusp correction in its discussion.

Conventions
* The phrase “quotient space” refers to the underlying topological orbit space, including
  points with stabilizers. The asker's follow-up asks about this space's homotopy equivalence
  to a ball. Orbifold homotopy groups are a separate computation discussed in the answer.
* `HyperbolicThree` uses coordinates along and normal to the real group's invariant
  hyperbolic plane. In the upper half-space model, write a point as `(w,t)` with
  `w = x + i s` and `t > 0`. Its coordinates here are
  `(x + i sqrt(s² + t²), s/t)`. The inverse has `t = y / sqrt(1 + r²)` and `s = r t`
  when the coordinates are `(x + i y, r)`. Both maps are continuous. For a real
  determinant-one matrix with bottom row `(c,d)`, the standard upper half-space action
  divides `s` and `t` by `|c w + d|² + c² t²`. Since this is `|c z + d|²` for
  `z = x + i sqrt(s² + t²)`, the imaginary part of the first coordinate becomes
  `y / |c z + d|²`. The transformed real part is `((a x + b)(c x + d) + a c y²) / (|c z + d|²)`, exactly the real part of the
  Möbius action on `z`. The ratio `s/t` is fixed.
* `modularAction` uses Mathlib's integer matrix action on the first coordinate.
  Its central matrices `±1` act identically. `projectiveAction` descends this action
  to Mathlib's `PSL(2,ℤ)`, and `ModularQuotient` uses the quotient topology on the
  orbits of that projective action.
* `PathConnectedSpace` expresses that there is exactly one path component.
  `HomotopyGroup (Fin n) ModularQuotient x` is Mathlib's degree-`n` homotopy group.
  For positive degree it is inhabited, and `Subsingleton` specifies exactly the trivial group.
* The introductory sentence about the isometry group gives context for the action.
  It refers to orientation-preserving isometries and makes no separate request.
-/

namespace OMA.S_mo_222571

open scoped MatrixGroups
open UpperHalfPlane

noncomputable section

abbrev HyperbolicThree : Type := UpperHalfPlane × ℝ

abbrev modularAction : MulAction SL(2, ℤ) HyperbolicThree where
  smul g p := (g • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul g h p := Prod.ext (mul_smul g h p.1) rfl

abbrev projectiveAction : MulAction PSL(2, ℤ) HyperbolicThree :=
  letI := modularAction
  MulAction.ofEndHom <| QuotientGroup.lift (Subgroup.center SL(2, ℤ))
    (MulAction.toEndHom : SL(2, ℤ) →* Function.End HyperbolicThree) (by
      intro g hg
      obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hg
      have hsq : r ^ 2 = (1 : ℤ) ^ 2 := by simpa using hr
      have hg' : g = 1 ∨ g = -1 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · left
          apply Subtype.ext
          rw [← he]
          simp
        · right
          apply Subtype.ext
          rw [← he]
          change Matrix.scalar (Fin 2) (-1 : ℤ) = -(1 : Matrix (Fin 2) (Fin 2) ℤ)
          rw [Matrix.scalar_apply]
          calc
            Matrix.diagonal (fun _ : Fin 2 => (-1 : ℤ)) =
                -Matrix.diagonal (fun _ : Fin 2 => (1 : ℤ)) := (Matrix.diagonal_neg _).symm
            _ = _ := by rw [Matrix.diagonal_one]
      change (fun p : HyperbolicThree => g • p) = id
      funext p
      rcases hg' with rfl | rfl
      · exact one_smul _ _
      · exact Prod.ext (by change (- (1 : SL(2, ℤ))) • p.1 = p.1
                           rw [ModularGroup.SL_neg_smul, one_smul]) rfl)

abbrev ModularQuotient : Type :=
  letI := projectiveAction
  Quotient (MulAction.orbitRel PSL(2, ℤ) HyperbolicThree)

/-- The underlying quotient has a single path component and all its homotopy groups vanish. -/
theorem main : PathConnectedSpace ModularQuotient ∧
    ∀ (n : ℕ) (x : ModularQuotient), 0 < n → Subsingleton (HomotopyGroup (Fin n) ModularQuotient x) := by
  sorry

end

end OMA.S_mo_222571
