import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Data.ZMod.Basic

/-!
# Is Hasse-witt map isomorphism?

Source: https://mathoverflow.net/questions/129947, question body, first sentence: for a level
`N`, `Γ(N) ⊂ SL(2, ℤ)` denotes the subgroup of matrices congruent to the identity modulo `N`.
Credit: @yhay81

This is a background remark beside the question's main point. The question itself (whether a
Hasse-Witt map on crystalline cohomology of the modular curve `Y(N)` is bijective) is not
stated here.

The remark presupposes that the matrices of `SL(2, ℤ)` congruent to the identity modulo `N`
form a subgroup; the modular curve `Y(N) = Γ(N) \ ℍ` and its universal elliptic curve use that
`Γ(N)` is the kernel of reduction modulo `N`. This statement says exactly that: the set
`Γ(N)` (all four entries of `A - 1` divisible by `N`) is the carrier of the kernel of the
reduction map `SL(2, ℤ) → SL(2, ℤ/Nℤ)` (Mathlib's `Matrix.SpecialLinearGroup.map` along
`Int.castRingHom (ZMod N)`), so it is a normal subgroup. It is stated for every `N : ℕ`; the
question's `N ≥ 3` is a special case (for `N = 0`, `ZMod 0 = ℤ` and `Γ(0) = {1}`).
-/

namespace OMA.S_mo_129947

/-- The principal congruence subgroup `Γ(N)` as a set: `A ≡ 1 (mod N)` entrywise. -/
def Gamma (N : ℕ) : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  {A | ∀ i j : Fin 2, (N : ℤ) ∣ ((A : Matrix (Fin 2) (Fin 2) ℤ) i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j)}

/-- `Γ(N)` is the kernel of reduction modulo `N`, and that kernel is normal in `SL(2, ℤ)`. -/
theorem main :
    ∀ N : ℕ,
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)).ker :
          Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) = Gamma N ∧
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) :
          Matrix.SpecialLinearGroup (Fin 2) ℤ →* Matrix.SpecialLinearGroup (Fin 2) (ZMod N)).ker.Normal := by
  sorry

end OMA.S_mo_129947
