import Mathlib

/-!
# Signed count of orthomorphisms of the elementary abelian group of order 2^m

Source: MathOverflow question 260027, https://mathoverflow.net/questions/260027

For `n`-dimensional spaces `A, B, C, D`, composing the determinant maps gives for each `m` an
`SL(A) × SL(B) × SL(C) × SL(D)`-invariant `i_m` of tensors in `A ⊗ B ⊗ C ⊗ D`, and the question
asks for the tensors on which `i_m` vanishes for all but finitely many `m`. The asker states the
following explicit special case, which corresponds to the `2 × 2 × 2 × 2` tensor
`e₁⊗e₁⊗e₁⊗e₁ + e₂⊗e₂⊗e₁⊗e₁ + e₂⊗e₁⊗e₂⊗e₂ + e₁⊗e₂⊗e₂⊗e₂`:

Consider permutations `σ : 𝔽₂^m → 𝔽₂^m` satisfying the condition that, if `x ≠ y`, then
`σ(x) - x ≠ σ(y) - y`; in other words `x ↦ σ(x) - x` is also a permutation of `𝔽₂^m`. Let `r_m`
be the sum of the signs of all permutations satisfying this condition. Is `r_m` nonzero for
infinitely many `m`?

(The post writes `n` in the last sentence; the sequence is indexed by `m`.)

Formalization.
* `𝔽₂^m` is `Fin m → ZMod 2`; permutations are `Equiv.Perm (Fin m → ZMod 2)` and the sign is
  `Equiv.Perm.sign`, i.e. the sign of `σ` as a permutation of the `2^m`-element set.
* Since `𝔽₂^m` is finite, `x ↦ σ(x) - x` is a permutation iff it is injective.
* `main` states the positive answer: the set of `m` with `r_m ≠ 0` is infinite. A disproof shows
  that `r_m = 0` for all but finitely many `m`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_260027

def IsOrthomorphism {m : ℕ} (σ : Equiv.Perm (Fin m → ZMod 2)) : Prop :=
  Function.Injective (fun x => σ x - x)

noncomputable def signedCount (m : ℕ) : ℤ := by
  classical
  exact ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m → ZMod 2) => IsOrthomorphism σ),
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

theorem main : Set.Infinite {m : ℕ | signedCount m ≠ 0} := by
  sorry

end OMA.S_mo_260027
