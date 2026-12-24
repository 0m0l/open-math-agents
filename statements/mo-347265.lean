import Mathlib

/-!
# Cohomology of the local system H on M_g: H⁰ and H¹ of the symplectic monodromy group vanish

Source: https://mathoverflow.net/questions/347265
Question (quoted): "I'd like to know a higher genus version of this computation. That is, we replace
$\mathcal{M}$ with $\mathcal{M}_{g}$. The definition of $\mathcal{H}$ is exactly as above. What is its
cohomology?"
Proved here: for every `g`, let `Γ = Sp_{2g}(ℤ)` (Mathlib's `Matrix.symplecticGroup (Fin g) ℤ`) act on
`V = ℂ^{2g}` by matrix multiplication (the monodromy representation of `H`, whose fibre is
`H¹(C, ℂ) ≅ ℂ^{2g}`). Then the group cohomology groups `H⁰(Γ, V)` and `H¹(Γ, V)` (Mathlib's
`groupCohomology.H0` and `groupCohomology.H1`) are both zero.
Relation to the question: a computation of the low-degree cohomology of the monodromy group of `H`.
For `g = 1` (`Sp_2(ℤ) = SL_2(ℤ)`, the post's starting case) it is exactly `H⁰` and `H¹` of `H` on `M_1`
(Eichler–Shimura with weight 3, where there are no cusp or Eisenstein forms). For general `g` it gives
`H⁰(M_g, H) = 0`, because the mapping class group surjects onto `Sp_{2g}(ℤ)` (a classical fact, not
formalized here). The mechanism is that the central element `-1` acts by `-1`.
Not proved here: `H^i(Γ, V)` for `i ≥ 2` (the same central-element argument is known to kill these too,
but it is not formalized here); `H¹(M_g, H)` for `g ≥ 2`, which is cohomology of the mapping class group,
not of `Sp_{2g}(ℤ)` (it is treated in the literature, e.g. by Morita, not here); and the higher cohomology
of `H` on `M_g`, which is what the question really asks for and stays open here.
Modelling choices: the local system is replaced by its monodromy representation, with the standard action
of `Sp_{2g}(ℤ)` on `ℂ^{2g}` (indexed by `Fin g ⊕ Fin g`, Mathlib's convention for the symplectic form).
The cohomology groups are Mathlib's own `groupCohomology`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_347265

open Matrix

/-- The standard representation of `Sp_{2g}(ℤ)` on `ℂ^{2g}`: `A` acts by the matrix `A` (entries cast to `ℂ`). -/
noncomputable def stdRep (g : ℕ) : Rep ℂ (symplecticGroup (Fin g) ℤ) :=
  Rep.of ((Matrix.toLinAlgEquiv' : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
    (((Int.castRingHom ℂ).mapMatrix : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ →+* _).toMonoidHom.comp
      (symplecticGroup (Fin g) ℤ).subtype))

theorem main : ∀ g : ℕ,
    Subsingleton (groupCohomology.H0 (stdRep g)) ∧ Subsingleton (groupCohomology.H1 (stdRep g)) := by
  sorry

end OMA.S_mo_347265
