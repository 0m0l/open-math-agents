import Mathlib

/-!
# A nontrivial kernel of Br(R) -> Br(S): the quaternion class

Source: https://mathoverflow.net/questions/477147
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question is a reference request about the natural map Br(R) -> Br(S) of Brauer groups of
commutative rings; no survey is claimed. Scope: we prove a concrete splitting theorem about
this map. The quaternion algebra (-1, -1) is Azumaya over any commutative ring in which 2 is
invertible, and its base change to an algebra S is the quaternion algebra over S. We show:
whenever S contains a square root of -1 and an inverse of 2, the quaternion algebra over S is
isomorphic to the 2 x 2 matrix algebra, so the quaternion class lies in the kernel of
Br(R) -> Br(S) for every such R-algebra S; and over the real numbers the class is nontrivial
(the real quaternions are not a matrix algebra). In particular Br(R) -> Br(S) is not
injective for R the reals and S the complex numbers.
-/

namespace OMA.S_mo_477147

theorem main :
    (∀ (S : Type) [CommRing S] (i h : S), i * i = -1 → h * 2 = 1 →
        Nonempty (Quaternion S ≃ₐ[S] Matrix (Fin 2) (Fin 2) S)) ∧
    ¬ Nonempty (Quaternion ℝ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  sorry

end OMA.S_mo_477147
