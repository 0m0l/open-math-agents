import Mathlib

/-!
# Quotient map ℝ²/1 → ℝ²/(ℤ/2) is not injective on complements of the origin

Source: https://mathoverflow.net/questions/338768 (comment on the question, score 0).

Formalizes the concrete example from the comment discussing whether `ℝⁿ/H` should be considered
a suborbifold of `ℝⁿ/G` for `H < G < SO(n)`:
take `n = 2`, `G = {I₂, -I₂} < SO(2)` (isomorphic to `ℤ/2ℤ`, acting on `ℝ²` by `x ↦ -x`), and
`H = ⊥ < G` (the trivial subgroup).

Let `q : MulAction.orbitRel.Quotient H (Fin 2 → ℝ) → MulAction.orbitRel.Quotient G (Fin 2 → ℝ)`
be the canonical map between orbit quotients (with their quotient topologies). Then:
1. `G` is finite of cardinality `2` and `H < G`.
2. `G` fixes `0` and acts freely on `(Fin 2 → ℝ) \ {0}`.
3. `q` is continuous and surjective, and maps the origin orbit to the origin orbit.
4. The restriction of `q` to the complement of the origin orbit is NOT injective; in fact every
   point in the complement of the origin orbit in `ℝ²/G` has a fiber of cardinality exactly `2`
   (specifically `{⟦x⟧_H, ⟦-x⟧_H}` with `⟦x⟧_H ≠ ⟦-x⟧_H`).

Notes on conventions:
- `SO(2)` is Mathlib's `Matrix.specialOrthogonalGroup (Fin 2) ℝ`, acting on `Fin 2 → ℝ` via
  `Matrix.mulVec` (`MulAction` induced from `Matrix.specialOrthogonalGroup` to `Matrix`).
- This formalizes the concrete comment remark on `mo-338768`; it does not formalize a general
  stack-theoretic definition of closed embeddings of differentiable orbifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_338768

theorem main :
    ∃ (G H : Subgroup (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) (hHG : H < G),
      Finite G ∧
      Nat.card G = 2 ∧
      (∀ g : G, (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1.mulVec 0 = 0) ∧
      (∀ g : G, ∀ x : Fin 2 → ℝ, x ≠ 0 →
        (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1.mulVec x = x → g = 1) ∧
      letI : MulAction (Matrix.specialOrthogonalGroup (Fin 2) ℝ) (Fin 2 → ℝ) :=
        { smul := fun g x => g.1.mulVec x
          one_smul := fun x => by simp
          mul_smul := fun g₁ g₂ x => by
            change (g₁.1 * g₂.1).mulVec x = g₁.1.mulVec (g₂.1.mulVec x)
            rw [Matrix.mulVec_mulVec] }
      let q : MulAction.orbitRel.Quotient H (Fin 2 → ℝ) →
          MulAction.orbitRel.Quotient G (Fin 2 → ℝ) :=
        Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel G (Fin 2 → ℝ)) x)
          (fun _ _ hxy => Quotient.sound (by
            obtain ⟨h, hh⟩ := hxy
            exact ⟨⟨h.1, hHG.le h.2⟩, hh⟩))
      Continuous q ∧
      Function.Surjective q ∧
      let U_H : Set (MulAction.orbitRel.Quotient H (Fin 2 → ℝ)) :=
        {p | p ≠ Quotient.mk (MulAction.orbitRel H (Fin 2 → ℝ)) 0}
      let U_G : Set (MulAction.orbitRel.Quotient G (Fin 2 → ℝ)) :=
        {p | p ≠ Quotient.mk (MulAction.orbitRel G (Fin 2 → ℝ)) 0}
      Set.MapsTo q U_H U_G ∧
      ¬ Set.InjOn q U_H ∧
      ∀ y ∈ U_G, (q ⁻¹' {y} ∩ U_H).ncard = 2 := by
  sorry

end OMA.S_mo_338768
