import Mathlib

/-!
# Restriction of Automorphic Forms: Double-Coset Map and `SL_2 × SL_2 ↪ Sp_2`

Source: https://mathoverflow.net/questions/132634 (question body on
`H(ℚ) \ H(𝔸) → G(ℚ) \ G(𝔸)`; comment `[3]` confirming the quotient map;
answer `[2]` on restricting Siegel Eisenstein series from `Sp_2` to `SL_2 × SL_2`).

This statement formalizes four exact group-theoretic/symplectic pillars:

1. **Well-definedness of restriction on double cosets `Γ_H \ H / K_H → Γ \ G / K`.**
2. **Injectivity of `H(ℚ) \ H(𝔸) → G(ℚ) \ G(𝔸)` when `Γ_H = Γ ∩ H`.**
3. **`2×2` symplectic identity `Aᵀ J2 A = det(A) · J2`.**
4. **Block-diagonal embedding `SL_2 × SL_2 ↪ Sp_2` (`Mᵀ J M = J ↔ det A = 1 ∧ det B = 1`).**

What is not formalized: cuspidal automorphic representations, Siegel Eisenstein
series, or Venkatesh/Clozel-Ullmo surjectivity theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_132634

/-- Standard `2×2` symplectic matrix `J2 = !![0, 1; -1, 0]`. -/
def J2 (R : Type) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; -1, 0]

theorem main :
    (∀ (G : Type) [Group G] (H Γ K : Subgroup G) (V : Type) (f : G → V),
      (∀ γ ∈ Γ, ∀ g : G, f (γ * g) = f g) →
      (∀ k ∈ K, ∀ g : G, f (g * k) = f g) →
      (∀ γ ∈ Γ.comap H.subtype, ∀ h : H, f ((γ * h : H) : G) = f (h : G)) ∧
      (∀ k ∈ K.comap H.subtype, ∀ h : H, f ((h * k : H) : G) = f (h : G)) ∧
      (∀ h₁ h₂ : H, (∃ γ ∈ Γ.comap H.subtype, ∃ k ∈ K.comap H.subtype, h₂ = γ * h₁ * k) →
        ∃ γ ∈ Γ, ∃ k ∈ K, (h₂ : G) = γ * (h₁ : G) * k)) ∧
    (∀ (G : Type) [Group G] (H Γ : Subgroup G) (h₁ h₂ : H),
      (∃ γ ∈ Γ, (h₂ : G) = γ * (h₁ : G)) →
      ∃ γ ∈ Γ.comap H.subtype, h₂ = γ * h₁) ∧
    (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
      A.transpose * J2 R * A = A.det • J2 R) ∧
    (∀ (R : Type) [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R),
      let J := Matrix.fromBlocks (J2 R) 0 0 (J2 R)
      let M := Matrix.fromBlocks A 0 0 B
      J.transpose = -J ∧ J * J = -1 ∧ (M.transpose * J * M = J ↔ A.det = 1 ∧ B.det = 1)) := by
  sorry

end OMA.S_mo_132634
