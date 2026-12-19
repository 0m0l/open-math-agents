import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Avoiding Cartan subalgebras in sl_n(C)

Source: https://mathoverflow.net/questions/481910

Let `G = SL_n(C)` act by conjugation on its Lie algebra `g = sl_n(C)` of traceless
`n x n` complex matrices (`n >= 2`). We determine the exact maximum integer `d` such that
every complex subspace `U <= sl_n(C)` of dimension at most `d` has trivial intersection
with some Cartan subalgebra `t = g t_0 g^{-1}` (`g in SL_n(C)`, where `t_0` is the
standard Cartan subalgebra of traceless diagonal matrices): the maximum is
`d = n^2 - n = dim(sl_n(C)) - rank(sl_n(C))`.

Specifically, for every `n >= 2`:
1. Every subspace `U <= sl_n(C)` with `finrank C U <= n^2 - n` avoids some conjugate
   Cartan subalgebra `g t_0 g^{-1}` (`g in SL_n(C)`).
2. Every subspace `U <= sl_n(C)` with `finrank C U > n^2 - n` intersects every
   `(n - 1)`-dimensional subspace (in particular, every Cartan subalgebra) nontrivially.
-/

namespace OMA.S_mo_481910

/-- The Lie algebra `sl_n(C)` of traceless `n x n` complex matrices. -/
def sl (n : ℕ) : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)

/-- The Cartan subalgebra `g t_0 g^{-1}` of `sl_n(C)` obtained by conjugating the
standard Cartan subalgebra `t_0` of traceless diagonal matrices by `g in SL_n(C)`. -/
def conjCartan {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) : Submodule ℂ (sl n) where
  carrier := { A : sl n | ∃ D : sl n, (∀ i j : Fin n, i ≠ j → D.1 i j = 0) ∧
    A.1 = g.1 * D.1 * (g⁻¹).1 }
  zero_mem' := ⟨0, fun _ _ _ => rfl, by simp⟩
  add_mem' := by
    rintro A B ⟨DA, hDA, hA⟩ ⟨DB, hDB, hB⟩
    refine ⟨DA + DB, fun i j hij => by simp [hDA i j hij, hDB i j hij], ?_⟩
    show A.1 + B.1 = g.1 * (DA.1 + DB.1) * (g⁻¹).1
    rw [hA, hB, mul_add, add_mul]
  smul_mem' := by
    rintro c A ⟨DA, hDA, hA⟩
    refine ⟨c • DA, fun i j hij => by simp [hDA i j hij], ?_⟩
    show c • A.1 = g.1 * (c • DA.1) * (g⁻¹).1
    rw [hA, Matrix.mul_smul, Matrix.smul_mul]

/-- Exact maximum dimension `d = n^2 - n` of subspaces of `sl_n(C)` guaranteed to avoid
some Cartan subalgebra `g t_0 g^{-1}` (`g in SL_n(C)`). -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      (∀ U : Submodule ℂ (sl n), Module.finrank ℂ U ≤ n ^ 2 - n →
        ∃ g : Matrix.SpecialLinearGroup (Fin n) ℂ, U ⊓ conjCartan g = ⊥) ∧
      (∀ U : Submodule ℂ (sl n), n ^ 2 - n < Module.finrank ℂ U →
        ∀ t : Submodule ℂ (sl n), Module.finrank ℂ t = n - 1 → U ⊓ t ≠ ⊥) := by
  sorry

end OMA.S_mo_481910
