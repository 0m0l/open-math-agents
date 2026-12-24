import Mathlib

/-!
# Two-Dimensional Irreducible Representations of `A ⋊ ℤ` and `A ⋊ ℤ/k`

Source: https://mathoverflow.net/q/357042 (Will Sawin's comment explaining why a
ramified principal series representation of the Weil group of a local field
over `𝔽_p` restricts to a cyclic tamely ramified inertia quotient of order
dividing `p^(2k) - 1`).

Let `p` be a prime, `k ≥ 1`, and `A` a finite abelian group. Suppose `ρ` is a
2-dimensional irreducible complex representation (no common eigenvector of all
`ρ g`) of a semidirect product `G = A ⋊ Γ` that is faithful on `A`:

1. (Degree-`k` Frobenius, `Γ = ℤ` acting by `a ↦ a^(p^k)`):
   `ρ|_A` is simultaneously diagonalizable over `ℂ` as a sum of two distinct
   characters `χ₁, χ₂ : A →* ℂˣ` with `χ₂ = χ₁^(p^k)` and `χ₁ = χ₂^(p^k)`;
   hence `A` is cyclic, `|A| ∣ p^(2k) - 1`, `¬ (|A| ∣ p^k - 1)`, and
   `gcd(p, |A|) = 1` (tamely ramified).
2. (Literal `Γ = ℤ/k` acting by `a ↦ a^p`):
   The same diagonalization holds with `m = p`, and in addition `k` is even,
   `|A| ∣ p^2 - 1`, `¬ (|A| ∣ p - 1)`, `|A| ∣ p^(2k) - 1`, and `gcd(p, |A|) = 1`.
3. (Converse existence):
   For every `d ≥ 1` with `d ∣ p^(2k) - 1` and `¬ (d ∣ p^k - 1)`, there exists an
   action of `ℤ` on `A = Multiplicative (ZMod d)` by `a ↦ a^(p^k)` and a
   2-dimensional irreducible complex representation of `A ⋊ ℤ` faithful on `A`.

What is not stated: the full local Langlands correspondence for `GL₂(F)`,
Weil–Deligne representations, or the classification of supersingular elliptic
curve automorphism groups mentioned in later comments.

Credit: @yhay81
-/

namespace OMA.S_mo_357042

/-- A 2-dimensional complex representation has no 1-dimensional invariant subspace. -/
def IsIrrep2 {G : Type*} [Group G] (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ) : Prop :=
  ∀ v : Fin 2 → ℂ, v ≠ 0 → ¬ (∀ g : G, ∃ c : ℂ, (ρ g).1.mulVec v = c • v)

theorem main :
    ∀ (p k : ℕ), p.Prime → 0 < k →
      (∀ (A : Type) [CommGroup A] [Fintype A]
        (φ : Multiplicative ℤ →* MulAut A),
        (∀ a : A, φ (Multiplicative.ofAdd 1) a = a ^ (p ^ k)) →
        ∀ (ρ : SemidirectProduct A (Multiplicative ℤ) φ →*
            Matrix.GeneralLinearGroup (Fin 2) ℂ),
          IsIrrep2 ρ →
          (∀ a : A, ρ (SemidirectProduct.inl a) = 1 → a = 1) →
          (∃ (B : Matrix.GeneralLinearGroup (Fin 2) ℂ) (χ₁ χ₂ : A →* ℂˣ),
            χ₁ ≠ χ₂ ∧
            (∀ a : A, χ₂ a = χ₁ a ^ (p ^ k) ∧ χ₁ a = χ₂ a ^ (p ^ k)) ∧
            (∀ a : A, (B * ρ (SemidirectProduct.inl a) * B⁻¹).1 =
              Matrix.diagonal ![(χ₁ a : ℂ), (χ₂ a : ℂ)])) ∧
          IsCyclic A ∧
          Fintype.card A ∣ p ^ (2 * k) - 1 ∧
          ¬ (Fintype.card A ∣ p ^ k - 1) ∧
          Nat.Coprime p (Fintype.card A)) ∧
      (∀ (A : Type) [CommGroup A] [Fintype A]
        (ψ : Multiplicative (ZMod k) →* MulAut A),
        (∀ a : A, ψ (Multiplicative.ofAdd 1) a = a ^ p) →
        ∀ (ρ : SemidirectProduct A (Multiplicative (ZMod k)) ψ →*
            Matrix.GeneralLinearGroup (Fin 2) ℂ),
          IsIrrep2 ρ →
          (∀ a : A, ρ (SemidirectProduct.inl a) = 1 → a = 1) →
          IsCyclic A ∧
          Even k ∧
          Fintype.card A ∣ p ^ 2 - 1 ∧
          ¬ (Fintype.card A ∣ p - 1) ∧
          Fintype.card A ∣ p ^ (2 * k) - 1 ∧
          Nat.Coprime p (Fintype.card A)) ∧
      (∀ d : ℕ, 0 < d → d ∣ p ^ (2 * k) - 1 → ¬ (d ∣ p ^ k - 1) →
        ∃ (φ : Multiplicative ℤ →* MulAut (Multiplicative (ZMod d)))
          (ρ : SemidirectProduct (Multiplicative (ZMod d)) (Multiplicative ℤ) φ →*
            Matrix.GeneralLinearGroup (Fin 2) ℂ),
          (∀ a : Multiplicative (ZMod d), φ (Multiplicative.ofAdd 1) a = a ^ (p ^ k)) ∧
          IsIrrep2 ρ ∧
          (∀ a : Multiplicative (ZMod d), ρ (SemidirectProduct.inl a) = 1 → a = 1)) := by
  sorry

end OMA.S_mo_357042
