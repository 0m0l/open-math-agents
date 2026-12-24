import Mathlib

/-!
# A251598: Dimension of space of invariant tensors in 2n-th tensor power of natural representation of Sp(8).

Source: https://oeis.org/A251598
Credit: @rantech-za

`a n` (offset 0) is the dimension over `ℂ` of the subspace of `V ^ (⊗ 2n)` fixed by every element of
the complex symplectic group `Sp(8, ℂ)`, where `V = ℂ^8` is its natural representation. Here
`Sp(8, ℂ)` is `Matrix.symplecticGroup (Fin 4) ℂ`, the `8 × 8` complex matrices `A` with
`A * J * Aᵀ = J` for the standard alternating matrix `J`; it acts on `V = (Fin 4 ⊕ Fin 4) → ℂ` by
matrix multiplication and on the tensor power `PiTensorProduct ℂ fun _ : Fin (2n) => V` diagonally, through
`PiTensorProduct.map`. The invariant subspace is the intersection, over all symplectic `A`, of the
locus where this action agrees with the identity.

Michael D. Weiner conjectured (Apr 07 2016) the P-recurrence
`0 = 256*(2n-1)*(n-1)*(n+3)*(2n-3)*a(n-2) - 4*(2n-1)*(10n^3+137n^2+521n+432)*a(n-1)`
`  + (n+4)*(n+7)*(n+9)*(n+10)*a(n)`,
stated here for `n ≥ 2` (so that `a (n-2)` is meaningful), with all arithmetic in `ℤ`.

Evidence (not used by the statement): by classical invariant theory (Sundaram; Grabiner-Magyar),
this dimension equals the number of perfect matchings of `{1, ..., 2n}` with no 5-crossing, and the
number of lattice walks of length `2n` in the Weyl chamber of type `C_4` from the origin to itself.
A brute-force matching count reproduces DATA for `n ≤ 6`, a walk count reproduces all 20 listed
terms, and the recurrence holds for every `2 ≤ n ≤ 60` on the walk counts.
-/

namespace OMA.S_oeis_a251598

/-- The natural representation `ℂ^8` of `Sp(8, ℂ)`, indexed by `Fin 4 ⊕ Fin 4`. -/
abbrev V := (Fin 4 ⊕ Fin 4) → ℂ

/-- The diagonal action of the matrix `A` on the `m`-th tensor power of `V`. -/
noncomputable def act (m : ℕ) (A : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℂ) :
    (PiTensorProduct ℂ fun _ : Fin m => V) →ₗ[ℂ] PiTensorProduct ℂ fun _ : Fin m => V :=
  PiTensorProduct.map fun _ => Matrix.toLin' A

/-- The `Sp(8, ℂ)`-invariant tensors in the `m`-th tensor power of `V`. -/
noncomputable def invariants (m : ℕ) : Submodule ℂ (PiTensorProduct ℂ fun _ : Fin m => V) :=
  ⨅ A ∈ Matrix.symplecticGroup (Fin 4) ℂ, LinearMap.eqLocus (act m A) LinearMap.id

/-- A251598(n): the dimension of the `Sp(8, ℂ)`-invariant tensors in `V ^ (⊗ 2n)`. -/
noncomputable def a (n : ℕ) : ℕ := Module.finrank ℂ (invariants (2 * n))

theorem main : ∀ n : ℕ, 2 ≤ n →
    256 * (2 * (n : ℤ) - 1) * ((n : ℤ) - 1) * ((n : ℤ) + 3) * (2 * (n : ℤ) - 3) * (a (n - 2) : ℤ)
      - 4 * (2 * (n : ℤ) - 1) * (10 * (n : ℤ) ^ 3 + 137 * (n : ℤ) ^ 2 + 521 * (n : ℤ) + 432)
        * (a (n - 1) : ℤ)
      + ((n : ℤ) + 4) * ((n : ℤ) + 7) * ((n : ℤ) + 9) * ((n : ℤ) + 10) * (a n : ℤ) = 0 := by
  sorry

end OMA.S_oeis_a251598
