import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Rees module of an ascending filtration and its fiber at zero

Source: https://mathoverflow.net/questions/385603 (question body).
Credit: @yhay81

The question recalls the standard geometric description of an ascending filtration
`⋯ ≤ F_n ≤ F_{n+1} ≤ ⋯`: form the direct sum `Rees(F) = ⨁_n F_n`, equip it with the
`R[t]`-module structure where `t` shifts along the filtration `F_n → F_{n+1}`, and observe
that the fiber at `t = 0` (the cokernel `Rees(F) / t · Rees(F)`) is the associated graded
module of the filtration.

We formalize this for an ascending filtration `F : ℕ → Submodule R M` of an `R`-module `M`
over a commutative ring `R`, using `DirectSum ℕ (fun n => F n)` for the Rees module,
`Polynomial R` for `R[t]`, and `F 0 × DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1)))`
for the associated graded module.

Not stated here: the spectral sequence / deformation theory questions over the sphere
spectrum `𝕊[t]`, `𝔾_m`-equivariant sheaves on `𝔸^1`, or derived algebraic geometry.
-/

namespace OMA.S_mo_385603

/-- The Rees module `⨁_{n : ℕ} F_n` of a filtration `F : ℕ → Submodule R M`. -/
abbrev Rees {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) : Type :=
  DirectSum ℕ (fun n => F n)

/-- The `R`-linear shift map `T : Rees F →ₗ[R] Rees F` sending `x ∈ F n` in degree `n` to
`x ∈ F (n + 1)` in degree `n + 1`. -/
noncomputable def shift {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1)) :
    Rees F →ₗ[R] Rees F :=
  DirectSum.toModule R ℕ (Rees F) fun n =>
    (DirectSum.lof R ℕ (fun k => F k) (n + 1)).comp (Submodule.inclusion (hF n))

/-- The Rees module `⨁_n F_n` of an ascending filtration `F` carries a `Polynomial R`-module
structure extending its `R`-module structure in which `X` acts as `shift F hF`; the shift map
is injective, and its cokernel `Rees F ⧸ range (shift F hF)` is `R`-linearly isomorphic to the
associated graded module `F 0 × ⨁_n (F (n + 1) / F n)`. -/
theorem main :
    ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
      (F : ℕ → Submodule R M) (hF : ∀ n, F n ≤ F (n + 1)),
      (∃ (_ : Module (Polynomial R) (Rees F)),
        (∀ (r : R) (v : Rees F), (Polynomial.C r : Polynomial R) • v = r • v) ∧
        (∀ (v : Rees F), (Polynomial.X : Polynomial R) • v = shift F hF v)) ∧
      Function.Injective (shift F hF) ∧
      Nonempty ((Rees F ⧸ LinearMap.range (shift F hF)) ≃ₗ[R]
        (F 0 × DirectSum ℕ (fun n => F (n + 1) ⧸ (F n).submoduleOf (F (n + 1))))) := by
  sorry

end OMA.S_mo_385603
