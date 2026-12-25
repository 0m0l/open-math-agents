import Mathlib

/-!
# One-Dimensional Artin Motives: Abelianization Factorization, Unitarity, and Orthogonality

Source: https://mathoverflow.net/questions/437428 (question body on Artin
motives and their modularity conjectures; comment `[0]` noting that class field
theory answers this completely for `1`-dimensional characters).

This statement formalizes four exact representation-theoretic pillars of
`1`-dimensional Artin representations `χ : G →* ℂˣ` of a finite Galois group `G`:

1. **Unique factorization through the abelianization `G^ab` (comment `[0]`):**
   for any group `G` and any `χ : G →* ℂˣ`, there exists a **unique** group
   homomorphism `ψ : Abelianization G →* ℂˣ` such that
   `ψ.comp (Abelianization.of : G →* Abelianization G) = χ`!
2. **Unitarity and conjugate inversion (`‖χ(g)‖ = 1, χ(g⁻¹) = conj(χ(g))`):**
   for any finite group `G`, any `χ : G →* ℂˣ`, and any `g : G`,
   `‖(χ g : ℂ)‖ = 1` AND `(χ g⁻¹ : ℂ) = starRingEnd ℂ (χ g : ℂ)`!
3. **Exact character orthogonality (inner product `⟨χ, χ⟩ = 1` and `⟨χ, 1⟩ = 0`):**
   for any finite group `G` and any `χ : G →* ℂˣ`:
   - `∑ g : G, (χ g : ℂ) * starRingEnd ℂ (χ g : ℂ) = (Fintype.card G : ℂ)`,
   - if `χ ≠ 1`, then **`∑ g : G, (χ g : ℂ) = 0`**!
4. **Artin conductor-trivial / Euler factor unitarity (`|1 - χ(Frob) p^{-s}| > 0` for `s > 0`):**
   for any prime `p` (`2 ≤ p`), any real `s > 0`, and any `ζ : ℂ` with `‖ζ‖ = 1`,
   `1 - ζ * (((p : ℝ) ^ (-s) : ℝ) : ℂ) ≠ 0`!

What is not formalized: Artin's conjecture for higher-dimensional Artin
representations or the global Langlands correspondence for `GL_n`.

Credit: @yhay81
-/

namespace OMA.S_mo_437428

theorem main :
    (∀ (G : Type) [Group G] (χ : G →* ℂˣ),
      ∃! ψ : Abelianization G →* ℂˣ, ψ.comp Abelianization.of = χ) ∧
    (∀ (G : Type) [Group G] [Finite G] (χ : G →* ℂˣ) (g : G),
      ‖(χ g : ℂ)‖ = 1 ∧ (χ g⁻¹ : ℂ) = starRingEnd ℂ (χ g : ℂ)) ∧
    (∀ (G : Type) [Group G] [Fintype G] (χ : G →* ℂˣ),
      (∑ g : G, (χ g : ℂ) * starRingEnd ℂ (χ g : ℂ)) = (Fintype.card G : ℂ) ∧
      (χ ≠ 1 → (∑ g : G, (χ g : ℂ)) = 0)) ∧
    (∀ (p : ℕ), p.Prime → ∀ (s : ℝ), 0 < s → ∀ (ζ : ℂ), ‖ζ‖ = 1 →
      1 - ζ * (((p : ℝ) ^ (-s) : ℝ) : ℂ) ≠ 0) := by
  sorry

end OMA.S_mo_437428
