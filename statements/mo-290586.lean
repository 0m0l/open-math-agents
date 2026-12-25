import Mathlib

/-!
# Albert-Brauer-Hasse-Noether Sum-of-Invariants Kernel and `Br(C) ≃ (Z/2)^{s-1}`

Source: https://mathoverflow.net/questions/290586 (comment noting that by
Albert-Brauer-Hasse-Noether, `Br(C) = 0` in the function-field case and
`Br(C) ≃ (Z/2)^{s-1}` for a number field with `s` real places).

This statement formalizes the exact group-theoretic structure of the
sum-of-invariants kernel:
1. For any additive abelian group `G` and any `s : ℕ` with `1 ≤ s`, the kernel
   `ker (sumHom : (Fin s → G) →+ G)` of `v ↦ ∑ i, v i` is isomorphic as an
   additive group to `Fin (s - 1) → G` (with exact inverse placing `-∑ v_i` in
   the last coordinate).
2. In particular, for `G = ZMod 2` and `s ≥ 1` real places,
   `Nat.card (sumHom.ker) = 2 ^ (s - 1)` (giving `(Z/2)^{s-1}`), while for `s = 0`
   (totally imaginary or function-field curve `C`), `Nat.card (Fin 0 → ZMod 2) = 1`
   (i.e. `Br(C) = 0`).
3. For any `s ≥ 1` and any additive abelian group `G`, `sumHom : (Fin s → G) →+ G`
   is surjective, so `(Fin s → G) ⧸ sumHom.ker ≃+ G` (exactness of
   `0 → ker → ⊕_v G → G → 0`).

What is not formalized: etale cohomology Brauer groups of abelian varieties or
Neron models, or the Albert-Brauer-Hasse-Noether theorem itself.

Credit: @yhay81
-/

namespace OMA.S_mo_290586

theorem main : (∀ (G : Type) [AddCommGroup G] (s : ℕ), 1 ≤ s → let sumHom : (Fin s → G) →+ G := { toFun := fun v ↦ ∑ i, v i, map_zero' := Finset.sum_const_zero, map_add' := fun v w ↦ Finset.sum_add_distrib }; Nonempty (sumHom.ker ≃+ (Fin (s - 1) → G)) ∧ Function.Surjective sumHom ∧ Nonempty (((Fin s → G) ⧸ sumHom.ker) ≃+ G)) ∧ (∀ (s : ℕ), 1 ≤ s → let sumHom : (Fin s → ZMod 2) →+ ZMod 2 := { toFun := fun v ↦ ∑ i, v i, map_zero' := Finset.sum_const_zero, map_add' := fun v w ↦ Finset.sum_add_distrib }; Nat.card sumHom.ker = 2 ^ (s - 1)) ∧ (Nat.card (Fin 0 → ZMod 2) = 1) := by sorry

end OMA.S_mo_290586
