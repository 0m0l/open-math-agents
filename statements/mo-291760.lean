import Mathlib

/-!
# Infinite-index closed subgroups of the 2-adic symplectic group

Source <https://mathoverflow.net/questions/291760>

For each \(g\geq2\), the question asks for a closed infinite-index subgroup
of \(\operatorname{Sp}_{2g}(\mathbb Z_2)\) whose mod-\(2\) image is
isomorphic to \(S_{2g+1}\). The parameter \(r\) also includes the
variant \(S_{2g+2}\) in the post.

Mathlib indexes the \(2g\) rows and columns by two copies of \(\operatorname{Fin}(g)\).
Reduction applies the residue homomorphism to every entry. Closedness uses the
subspace topology from the \(2\)-adic matrix entries. Infinite index means that
there are infinitely many left cosets.
-/

namespace OMA.S_mo_291760

open scoped Padic

noncomputable def reduceModTwo (g : ℕ) :
    Matrix.symplecticGroup (Fin g) ℤ_[2] →* Matrix.symplecticGroup (Fin g) (ZMod 2) where
  toFun A :=
    ⟨A.1.map (PadicInt.toZMod (p := 2)), SymplecticGroup.map_mem A.2 (PadicInt.toZMod (p := 2))⟩
  map_one' := by
    apply Subtype.ext
    exact Matrix.map_one (PadicInt.toZMod (p := 2)) (map_zero _) (map_one _)
  map_mul' A B := by
    apply Subtype.ext
    exact Matrix.map_mul (f := PadicInt.toZMod (p := 2))

theorem main :
    ∀ (g r : ℕ), 2 ≤ g → (r = 1 ∨ r = 2) →
      ∃ G : Subgroup (Matrix.symplecticGroup (Fin g) ℤ_[2]),
        IsClosed (G : Set (Matrix.symplecticGroup (Fin g) ℤ_[2])) ∧
        Infinite (Matrix.symplecticGroup (Fin g) ℤ_[2] ⧸ G) ∧
        Nonempty (G.map (reduceModTwo g) ≃* Equiv.Perm (Fin (2 * g + r))) := by
  sorry

end OMA.S_mo_291760
