import Mathlib

/-!
# Euler-Poincaré Characteristic for Galois Cohomology `h^1 - h^2` and `sl_n` Adjoint Modules

Source: https://mathoverflow.net/questions/467697 (question body recalling
Mazur's dimensional conjecture from Galatius-Venkatesh Lemma 7.5: the universal
deformation ring `R_{ρ̄}` over `ℤ_p` has relative dimension `h^1 - h^2`, where
`h^i = dim_{𝔽_p} H^i(G_{K,S}, ad(ρ̄))`).

This statement formalizes four exact homological/Lie-algebraic pillars directly
from the question:

1. **Exact Euler-Poincaré characteristic of a `3`-term cochain complex:**
   for any field `K` (in particular `𝔽_p`), finite-dimensional `K`-vector spaces
   `C0, C1, C2`, and linear maps `d0 : C0 →ₗ[K] C1`, `d1 : C1 →ₗ[K] C2` with
   `d1.comp d0 = 0`, defining `h0 := finrank (ker d0)`,
   `h1 := finrank (ker d1 ⧸ (range d0).comap (ker d1).subtype)`, and
   `h2 := finrank (C2 ⧸ range d1)`, we have
   **`(h0 : ℤ) - (h1 : ℤ) + (h2 : ℤ) = (finrank C0 : ℤ) - (finrank C1 : ℤ) + (finrank C2 : ℤ)`**!
2. **Exact deformation-ring expected dimension `h^1 - h^2 = h^0 - χ`:**
   as a direct corollary, `(h1 : ℤ) - (h2 : ℤ) = (h0 : ℤ) - ((finrank C0 : ℤ) - (finrank C1 : ℤ) + (finrank C2 : ℤ))`,
   and when `h2 = 0` (unobstructed deformations!), `h1 = h1 - h2` and `0 ≤ (h1 : ℤ) - h2`.
3. **Traceless adjoint representation `ad^0(ρ̄) = sl_n(K)`:**
   for any field `K` and `n : ℕ` with `1 ≤ n`, the kernel `sl` of
   `Matrix.traceLinearMap (Fin n) K K` is closed under the commutator bracket
   `[X, Y] = X * Y - Y * X` and has exact dimension **`n ^ 2 - 1`**
   (with `finrank sl + 1 = n ^ 2`)!
4. **Invariance of `ad(ρ̄)` under conjugation by `GL_n(K)`:**
   for any `g : GL (Fin n) K` and `X ∈ sl_n(K)`,
   `(g : Matrix (Fin n) (Fin n) K) * X * (g⁻¹ : Matrix (Fin n) (Fin n) K) ∈ sl_n(K)`.

What is not formalized: Galois deformation functors, Schlessinger's criterion,
or Galatius-Venkatesh derived Galois deformation rings.

Credit: @yhay81
-/

namespace OMA.S_mo_467697

theorem main :
    (∀ (K C0 C1 C2 : Type) [Field K]
      [AddCommGroup C0] [Module K C0] [Module.Finite K C0]
      [AddCommGroup C1] [Module K C1] [Module.Finite K C1]
      [AddCommGroup C2] [Module K C2] [Module.Finite K C2]
      (d0 : C0 →ₗ[K] C1) (d1 : C1 →ₗ[K] C2),
      d1.comp d0 = 0 →
      let h0 := Module.finrank K (LinearMap.ker d0);
      let h1 := Module.finrank K (LinearMap.ker d1 ⧸ (LinearMap.range d0).comap (LinearMap.ker d1).subtype);
      let h2 := Module.finrank K (C2 ⧸ LinearMap.range d1);
      (h0 : ℤ) - (h1 : ℤ) + (h2 : ℤ) =
        (Module.finrank K C0 : ℤ) - (Module.finrank K C1 : ℤ) + (Module.finrank K C2 : ℤ) ∧
      (h1 : ℤ) - (h2 : ℤ) =
        (h0 : ℤ) - ((Module.finrank K C0 : ℤ) - (Module.finrank K C1 : ℤ) + (Module.finrank K C2 : ℤ))) ∧
    (∀ (K : Type) [Field K] (n : ℕ), 1 ≤ n →
      let sl := LinearMap.ker (Matrix.traceLinearMap (Fin n) K K);
      (∀ X ∈ sl, ∀ Y ∈ sl, X * Y - Y * X ∈ sl) ∧
      Module.finrank K sl + 1 = n ^ 2 ∧
      Module.finrank K sl = n ^ 2 - 1) ∧
    (∀ (K : Type) [Field K] (n : ℕ) (g : Matrix.GeneralLinearGroup (Fin n) K)
      (X : Matrix (Fin n) (Fin n) K),
      X.trace = 0 → ((g : Matrix (Fin n) (Fin n) K) * X * (↑g⁻¹ : Matrix (Fin n) (Fin n) K)).trace = 0) := by
  sorry

end OMA.S_mo_467697
