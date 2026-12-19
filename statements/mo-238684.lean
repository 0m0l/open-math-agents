import Mathlib

/-!
# Isometry from a representation to the representation tensored with itself

Source: https://mathoverflow.net/questions/238684

The asker wants an equivariant isometry into the tensor square of a unitary representation of
the dyadic direct-limit symmetric group when every finite restriction has infinite regular
multiplicity. The answer is negative.

The permutations at level n act on the binary words of length n. The inclusion acts on the
prefix and fixes the last bit, giving two copies of the same permutation. A coherent family
of actions is a representation of the direct limit. A Hilbert basis indexed by each group
times the naturals describes exactly its required infinite regular multiplicity. The target
space is the completion of the inner-product tensor product. There are no answers on the page.
-/

namespace OMA.S_mo_238684

open scoped TensorProduct

abbrev Stage (n : ℕ) := Equiv.Perm (Fin n → Bool)

def inclusion (n : ℕ) : Stage n →* Stage (n + 1) where
  toFun g := (Fin.succFunEquiv Bool n).trans
    ((Equiv.prodCongr g (Equiv.refl Bool)).trans (Fin.succFunEquiv Bool n).symm)
  map_one' := by
    apply Equiv.ext
    exact (Fin.succFunEquiv Bool n).symm_apply_apply
  map_mul' := by intro x y; ext; simp

noncomputable abbrev Space := lp (fun _ : ℕ => ℂ) 2
noncomputable abbrev Square := UniformSpace.Completion (Space ⊗[ℂ] Space)

noncomputable def tensorAction (u : Space ≃ₗᵢ[ℂ] Space) : Square → Square :=
  UniformSpace.Completion.map (TensorProduct.congrIsometry u u)

theorem main :
    ∃ π : ∀ n, Stage n →* (Space ≃ₗᵢ[ℂ] Space),
      (∀ n g, π (n + 1) (inclusion n g) = π n g) ∧
      (∀ n, ∃ b : HilbertBasis (Stage n × ℕ) ℂ Space,
        ∀ (g h : Stage n) (k : ℕ), π n g (b (h, k)) = b (g * h, k)) ∧
      ¬ ∃ S : Space →ₗᵢ[ℂ] Square, ∀ n g v, tensorAction (π n g) (S v) = S (π n g v) := by
  sorry

end OMA.S_mo_238684
