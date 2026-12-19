import Mathlib

/-!
# Schur-Weyl duality over an infinite field (the symmetric-group side)
Source: https://mathoverflow.net/questions/508068

Let `K` be an infinite field and `V = K^n`. The tensor space `V^{⊗ r}` is coordinatized by the basis
`e_J`, `J : Fin r → Fin n`. Then `g^{⊗ r}` has matrix entries `∏_t g (I t) (J t)` and the symmetric
group acts by place permutations, `σ e_J = e_{J ∘ σ⁻¹}`.

The asker wants to see why every `GL(V)`-endomorphism of `V^{⊗ r}` lies in the image of `K S_r`
(surjectivity of `Ψ`), and why `Ψ` is injective when `n ≥ r`. The claim below states both
parts: an endomorphism commutes with all `g^{⊗ r}` (`g ∈ GL_n(K)`) iff it is a linear combination of
place permutations, and for `r ≤ n` the place permutations are linearly independent.
-/

namespace OMA.S_mo_508068

/-- The matrix of `g^{⊗ r}` on the standard basis `e_J` of `(K^n)^{⊗ r}`. -/
def tensorPow {K : Type*} [CommRing K] {n : ℕ} (r : ℕ) (g : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin r → Fin n) (Fin r → Fin n) K :=
  Matrix.of fun I J => ∏ t, g (I t) (J t)

/-- The place permutation `σ : e_J ↦ e_{J ∘ σ⁻¹}` on `(K^n)^{⊗ r}`. -/
def permOp (K : Type*) [CommRing K] (n r : ℕ) (σ : Equiv.Perm (Fin r)) :
    Matrix (Fin r → Fin n) (Fin r → Fin n) K :=
  Matrix.of fun I J => if I = J ∘ ⇑σ⁻¹ then 1 else 0

theorem main : ∀ (K : Type) [Field K] [Infinite K] (n r : ℕ), r ≤ n →
    (∀ φ : Matrix (Fin r → Fin n) (Fin r → Fin n) K,
      ((∀ g : (Matrix (Fin n) (Fin n) K)ˣ,
          tensorPow r (g : Matrix (Fin n) (Fin n) K) * φ =
            φ * tensorPow r (g : Matrix (Fin n) (Fin n) K)) ↔
        ∃ c : Equiv.Perm (Fin r) → K, φ = ∑ σ, c σ • permOp K n r σ)) ∧
    (∀ c : Equiv.Perm (Fin r) → K, ∑ σ, c σ • permOp K n r σ = 0 → ∀ σ, c σ = 0) := by
  sorry

end OMA.S_mo_508068
