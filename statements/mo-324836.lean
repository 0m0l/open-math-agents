import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fredholm indices of the Laplacian pair and the harmonic boundary operator

Source https://mathoverflow.net/questions/324836
Question by Ali Taghavi. Argument and formalization by @siddsg7.

Take M compact as in the title, with smooth metric and smooth boundary.
We use the Sobolev realization E = H^(5/2)(M), F = H^(1/2)(M),
T = H²(∂M), Y = L²(∂M). Write d for the interior Laplacian, tr for
the trace, and B for the induced boundary Laplacian. The first operator
takes u to (d u, B (tr u)). In the second problem we impose d u = 0
and take B (tr u) on that closed subspace of E, with target all of Y.

The argument is abstracted over the standard analytic inputs, which
are external. These are boundedness of the three maps, normalized
Dirichlet solvability on components with boundary and normalized Poisson
solvability on closed components, including those of ∂M. Specifically,
let c count components of M disjoint from ∂M, and b components of ∂M.
The mean maps on E and F take component averages only on those c closed
components, and the maps on T and Y average on all b boundary components.
The averages on F and Y are onto by componentwise constants. Integrated
Laplacians vanish on closed components. Given compatible forcing, an
arbitrary Dirichlet trace and arbitrary means on closed components
specify a unique interior solution. On ∂M compatible forcing and
arbitrary means specify a unique solution.

We derive the Fredholm assertions, the exact kernel coordinates and
range obstructions, and both indices from these separate inputs.
The first index vanishes. The second is c, the zeroth relative Betti
number of (M, ∂M), hence also zero if each component meets ∂M.
-/

namespace OMA.S_mo_324836

open Module

/-- The coordinates N identify the kernel, and A gives all obstructions. -/
def FredholmData {X Y K C : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (L : X →L[ℝ] Y) (N : X →L[ℝ] K) (A : Y →L[ℝ] C)
    (n m : ℕ) (i : ℤ) : Prop :=
  L.IsFredholm ∧ L.range = A.ker ∧ Function.Bijective (N.domRestrict L.ker) ∧
    finrank ℝ L.ker = n ∧ finrank ℝ (Y ⧸ L.range) = m ∧
    (finrank ℝ L.ker : ℤ) - finrank ℝ (Y ⧸ L.range) = i

def Claim : Prop :=
  ∀ (E F T Y : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (b c : ℕ) (d : E →L[ℝ] F) (tr : E →L[ℝ] T) (B : T →L[ℝ] Y)
    (meanU : E →L[ℝ] (Fin c → ℝ)) (meanF : F →L[ℝ] (Fin c → ℝ))
    (meanT : T →L[ℝ] (Fin b → ℝ)) (meanY : Y →L[ℝ] (Fin b → ℝ)),
    Function.Surjective meanF → Function.Surjective meanY →
    (∀ u, meanF (d u) = 0) → (∀ t, meanY (B t) = 0) →
    (∀ f t a, meanF f = 0 → ∃! u, d u = f ∧ tr u = t ∧ meanU u = a) →
    (∀ y z, meanY y = 0 → ∃! t, B t = y ∧ meanT t = z) →
    let N := meanU.prod (meanT.comp tr)
    FredholmData (d.prod (B.comp tr)) N (meanF.prodMap meanY) (c+b) (c+b) 0 ∧
    FredholmData ((B.comp tr).domRestrict d.ker) (N.domRestrict d.ker) meanY (c+b) b c

theorem main : Claim := by
  sorry

end OMA.S_mo_324836
