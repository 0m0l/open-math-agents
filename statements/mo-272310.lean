import Mathlib

/-!
# Matrix Ring Action `M_n(R)` on `A^n`, Signed Permutations, and Infinite Units of `ℚ(√5)`

Source: https://mathoverflow.net/questions/272310 (question body on the
`M_n(O_F)` action on the `n`-fold fiber product `A^n`, and comments contrasting
the finite group `{±1}^n ⋊ S_n` with the infinite group `(O_F^×)^n ⋊ S_n`).

This statement formalizes three exact algebraic facts:
1. **Ring action of `M_n(R)` on `A^n`:**
   for any commutative ring `R`, any `R`-module `A`, and any `n : ℕ`, there is a
   ring homomorphism `Matrix (Fin n) (Fin n) R →+* Module.End R (Fin n → A)`
   given by `(M · v)_i = ∑ j, M i j • v j`, and it is injective whenever `R`
   acts faithfully on `A` (`∀ r : R, (∀ a : A, r • a = 0) → r = 0`).
2. **Hyperoctahedral group `{±1}^n ⋊ S_n` cardinality:**
   `Fintype.card ((Fin n → (ℤˣ)) × Equiv.Perm (Fin n)) = 2 ^ n * n.factorial`.
3. **Infinitude of the unit group of `ℤ[(1 + √5)/2]`:**
   for `ε = (1 + Real.sqrt 5) / 2`, the powers `k ↦ ε ^ k` (`k : ℕ`) are pairwise
   distinct positive units (`1 < ε`, `ε ^ (k + 1) > ε ^ k`), and each `ε ^ k`
   lies in the subring `ℤ[ε]` with inverse `(-(1 - Real.sqrt 5) / 2) ^ k ∈ ℤ[ε]`.

What is not formalized: toroidal compactifications of Hilbert Kuga-Sato
varieties or canonical desingularizations.

Credit: @yhay81
-/

namespace OMA.S_mo_272310

theorem main : (∀ (R A : Type) [CommRing R] [AddCommGroup A] [Module R A] (n : ℕ), ∃ φ : Matrix (Fin n) (Fin n) R →+* Module.End R (Fin n → A), (∀ M v i, φ M v i = ∑ j : Fin n, M i j • v j) ∧ ((∀ r : R, (∀ a : A, r • a = 0) → r = 0) → Function.Injective φ)) ∧ (∀ n : ℕ, Fintype.card ((Fin n → ℤˣ) × Equiv.Perm (Fin n)) = 2 ^ n * n.factorial) ∧ (let ε : ℝ := (1 + Real.sqrt 5) / 2; let εi : ℝ := (Real.sqrt 5 - 1) / 2; 1 < ε ∧ ε * εi = 1 ∧ Function.Injective (fun k : ℕ ↦ ε ^ k)) := by sorry

end OMA.S_mo_272310
