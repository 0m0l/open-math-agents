import Mathlib

/-!
# Can 24 product states form a genuinely unextendible basis for three ququarts?

Source: https://arxiv.org/html/2509.26135v3#S4.SS2.SSS2
Credit: @cgaray

Let `A = B = C = ℂ⁴` with the standard Hermitian inner product and `H = A ⊗ B ⊗ C` with the
induced product inner product. Does `H` contain 24 pairwise orthogonal nonzero vectors
`aᵢ ⊗ bᵢ ⊗ cᵢ` whose common orthogonal complement contains no nonzero vector that is product
across any of the cuts `A|BC`, `B|CA`, `C|AB`? For each cut `X|YZ` this means: for every nonzero
`u ∈ X` and every nonzero `w ∈ Y ⊗ Z` (entangled `w` included) there is an `i` with
`⟨u, xᵢ⟩ ⟨w, yᵢ ⊗ zᵢ⟩ ≠ 0`, where `(xᵢ, yᵢ, zᵢ)` is the corresponding cyclic permutation of
`(aᵢ, bᵢ, cᵢ)`. Such a family is a genuinely unextendible product basis. The statement below is
the existence claim; a proof that every 24-vector orthogonal product family extends across some
cut refutes it. Demianowicz (QIP 25, 67, 2026, Section IV.2.2) leaves size 24, the lower bound
of Shi et al. (PRR 5, 033144, Eq. (2)), undecided.

Conventions: vectors of `ℂ⁴` are `Fin 4 → ℂ`, vectors of `Y ⊗ Z = ℂ⁴ ⊗ ℂ⁴` are
`Fin 4 × Fin 4 → ℂ` with `(y ⊗ z)(k, l) = y k * z l`, and `⟨u, x⟩ = ∑ₖ conj(u k) x k`
(conjugate-linear in the first slot). The inner product of product vectors factors, so
`aᵢ ⊗ bᵢ ⊗ cᵢ ⟂ aⱼ ⊗ bⱼ ⊗ cⱼ` is `⟨aᵢ,aⱼ⟩⟨bᵢ,bⱼ⟩⟨cᵢ,cⱼ⟩ = 0`, and a product vector is nonzero
exactly when its three factors are.
-/

namespace OMA.S_three_ququart_genuinely_unextendible_product_basis

/-- `⟨u, x⟩ = ∑ₖ conj(u k) x k` on `ℂ⁴`. -/
def inner4 (u x : Fin 4 → ℂ) : ℂ := ∑ k, star (u k) * x k

/-- `⟨w, y ⊗ z⟩` for `w ∈ ℂ⁴ ⊗ ℂ⁴`. -/
def innerPair (w : Fin 4 × Fin 4 → ℂ) (y z : Fin 4 → ℂ) : ℂ :=
  ∑ k, ∑ l, star (w (k, l)) * (y k * z l)

/-- No nonzero vector product across the cut `X|YZ` is orthogonal to every `xᵢ ⊗ yᵢ ⊗ zᵢ`. -/
def UnextendibleAcross {n : ℕ} (x y z : Fin n → Fin 4 → ℂ) : Prop :=
  ∀ u : Fin 4 → ℂ, u ≠ 0 → ∀ w : Fin 4 × Fin 4 → ℂ, w ≠ 0 →
    ∃ i, inner4 u (x i) * innerPair w (y i) (z i) ≠ 0

/-- There are 24 pairwise orthogonal nonzero product vectors in `ℂ⁴ ⊗ ℂ⁴ ⊗ ℂ⁴` forming a
genuinely unextendible product basis. -/
theorem main :
    ∃ a b c : Fin 24 → Fin 4 → ℂ,
      (∀ i, a i ≠ 0 ∧ b i ≠ 0 ∧ c i ≠ 0) ∧
      (∀ i j, i ≠ j → inner4 (a i) (a j) * inner4 (b i) (b j) * inner4 (c i) (c j) = 0) ∧
      UnextendibleAcross a b c ∧ UnextendibleAcross b c a ∧ UnextendibleAcross c a b := by
  sorry

end OMA.S_three_ququart_genuinely_unextendible_product_basis
