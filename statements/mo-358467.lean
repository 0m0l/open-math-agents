import Mathlib

/-!
# A real Lie algebra of dimension 5 with a CR subalgebra but no maximal-rank CR subalgebra
Source: https://mathoverflow.net/questions/358467
The asker has a real Lie algebra `g` of dimension `2n+1` and a complex subalgebra `h` of the
complexification of dimension `n+1` with `h + conj h = g_C` (a CR structure), and asks when there is a
subalgebra `h'` of `h` of dimension `n` with `h' ∩ conj h' = 0`.
The claim below shows that this does not always exist. Lie algebras are matrix Lie algebras: `g` is a
real subspace of `gl_m(R)` closed under the commutator, `g_C` is its complex span inside `gl_m(C)`,
conjugation is entrywise, and `h` is a complex subspace of `gl_m(C)` closed under the commutator.
The statement gives such `g` of dimension `2n+1` and `h` of dimension `n+1`, inside `g_C`, with
`h + conj h = g_C`, such that every commutator-closed complex subspace `h' ≤ h` of dimension `n`
meets `conj h'` nontrivially (some `x ≠ 0` in `h'` has `conj x ∈ h'`).
-/

namespace OMA.S_mo_358467

theorem main : ∃ (m n : ℕ) (g : Submodule ℝ (Matrix (Fin m) (Fin m) ℝ))
    (h : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ)),
    (∀ x ∈ g, ∀ y ∈ g, x * y - y * x ∈ g) ∧ (∀ x ∈ h, ∀ y ∈ h, x * y - y * x ∈ h) ∧
    Module.finrank ℝ g = 2 * n + 1 ∧ Module.finrank ℂ h = n + 1 ∧
    (∀ x ∈ h, x ∈ Submodule.span ℂ ((fun M : Matrix (Fin m) (Fin m) ℝ => Matrix.map M (algebraMap ℝ ℂ)) ''
      (g : Set (Matrix (Fin m) (Fin m) ℝ)))) ∧
    (∀ y ∈ Submodule.span ℂ ((fun M : Matrix (Fin m) (Fin m) ℝ => Matrix.map M (algebraMap ℝ ℂ)) ''
      (g : Set (Matrix (Fin m) (Fin m) ℝ))),
      ∃ a ∈ h, ∃ b ∈ h, y = a + Matrix.map b (starRingEnd ℂ)) ∧
    ∀ h' : Submodule ℂ (Matrix (Fin m) (Fin m) ℂ), h' ≤ h →
      (∀ x ∈ h', ∀ y ∈ h', x * y - y * x ∈ h') → Module.finrank ℂ h' = n →
      ∃ x ∈ h', x ≠ 0 ∧ Matrix.map x (starRingEnd ℂ) ∈ h' := by
  sorry

end OMA.S_mo_358467
