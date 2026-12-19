import Mathlib

/-!
# Magnetic helicity density: no closed one-form need make it nowhere zero
Source: https://mathoverflow.net/questions/109237

A nowhere-vanishing exact 2-form `B = dA` on a connected open domain `D` of `R^3` is encoded, as usual
in vector calculus, by the vector field `B = curl A`; the helicity density `A ∧ dA` is the function
`A · curl A`, and a closed 1-form `s` is a `C^1` vector field with symmetric Jacobian
(`∂_i s_j = ∂_j s_i`, i.e. `curl s = 0`).  The asker wants to know when a closed `s` exists with
`(A + s) · curl A` nowhere zero (so that `A + s` is a contact form whose Reeb field is the field `B`).

The claim: such an `s` does NOT always exist, already for `D = R^3`.  There is a smooth (polynomial)
vector potential `A` on `R^3` with `curl A` nowhere zero, such that for every `C^1` closed `s` the
function `(A + s) · curl A` vanishes somewhere.  (The field lines of `curl A` include a closed circle
across which the flux of `B` is zero; a nowhere-zero helicity density would force a non-zero flux.)
-/

namespace OMA.S_mo_109237

open scoped ContDiff

/-- Partial derivative `∂_i F (x)` of a function on `R^3`. -/
noncomputable def pd (F : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ F x (Pi.single i 1)

/-- The curl of a vector field on `R^3`. -/
noncomputable def curl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![pd (fun y => A y 2) 1 x - pd (fun y => A y 1) 2 x,
    pd (fun y => A y 0) 2 x - pd (fun y => A y 2) 0 x,
    pd (fun y => A y 1) 0 x - pd (fun y => A y 0) 1 x]

theorem main : ∃ A : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ ∞ A ∧ (∀ x, curl A x ≠ 0) ∧
    ∀ s : (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ 1 s →
      (∀ x i j, pd (fun y => s y j) i x = pd (fun y => s y i) j x) →
      ∃ x, ∑ i, (A x i + s x i) * curl A x i = 0 := by
  sorry

end OMA.S_mo_109237
