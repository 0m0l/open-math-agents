import Mathlib.GroupTheory.Abelianization.Defs

namespace OMA.S_mo_355788

/--
Canonical action of a quotient group `π` on the relation module `Abelianization (ker φ)`
(MathOverflow 355788):
For any surjective group homomorphism `φ : F →* π` with kernel `K = φ.ker`, conjugation in `F`
descends to a unique group homomorphism `ρ : π →* MulAut (Abelianization K)` satisfying
`ρ (φ x) (Abelianization.of k) = Abelianization.of ⟨x * k.1 * x⁻¹, ...⟩` for all `x : F` and
`k : K`.
-/
theorem main :
    ∀ {F π : Type} [Group F] [Group π] (φ : F →* π),
      Function.Surjective φ →
      ∃! ρ : π →* MulAut (Abelianization φ.ker),
        ∀ (x : F) (k : φ.ker),
          ρ (φ x) (Abelianization.of k) =
            Abelianization.of
              ⟨x * k.1 * x⁻¹, by
                rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, k.2, mul_one, mul_inv_cancel]⟩ := by
  sorry

end OMA.S_mo_355788
