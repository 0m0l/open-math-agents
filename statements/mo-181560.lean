import Mathlib

/-!
Source: https://mathoverflow.net/questions/181560
Credit: @mjkang-estrella

The question asks whether the freeness of finitely generated projective modules in the
Quillen–Suslin theorem persists for quantum affine space. The asker is especially interested
in parameters that are not roots of unity. The assertion here is that freeness holds for all
nonzero parameters different from one, with no lower bound on the rank of the module.

The generators of the free complex algebra are indexed by `Fin n`. Its ring quotient
imposes the relations `x i * x j = q • (x j * x i)` for `i < j`. Modules are left
modules, with finite generation, projectivity and freeness as in Mathlib. The same question
for right modules is equivalent, since reversing the order of the generators identifies the
opposite algebra with this algebra.

Alexander Chervov’s MathOverflow answer links Artamonov’s survey “Serre’s quantum problem”
(1998), which reports freeness for projective modules of sufficiently high rank. The
disproof exhibits, for two generators and q = 2 (not a root of unity), a stably free
module of rank one, the kernel of right multiplication by (x - 1, y - 1), that is not free.
-/

namespace OMA.S_mo_181560

/-- The defining relations of quantum affine space. -/
def QuantumRelations (n : ℕ) (q : ℂ) (a b : FreeAlgebra ℂ (Fin n)) : Prop :=
  ∃ i j : Fin n, i < j ∧
    a = FreeAlgebra.ι ℂ i * FreeAlgebra.ι ℂ j ∧
    b = q • (FreeAlgebra.ι ℂ j * FreeAlgebra.ι ℂ i)

/-- The complex algebra on the ordered generators with the prescribed commutation relations. -/
abbrev QuantumSpace (n : ℕ) (q : ℂ) := RingQuot (QuantumRelations n q)

theorem main : ∀ (n : ℕ) (q : ℂ), q ≠ 0 → q ≠ 1 →
    ∀ (M : Type) [AddCommGroup M] [Module (QuantumSpace n q) M],
      Module.Finite (QuantumSpace n q) M → Module.Projective (QuantumSpace n q) M →
        Module.Free (QuantumSpace n q) M := by
  sorry

end OMA.S_mo_181560
