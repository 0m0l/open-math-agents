import Mathlib

/-!
# Non-Gorenstein transfer for tautological rings under increasing markings and genus

Source: https://arxiv.org/abs/2406.10516 (Section 2, Lemmas `\ref{socles}`,
`\ref{lem:increasemarkings}`, and `\ref{lem:increasegenus}`).

For the tautological cohomology ring $RH^*(\overline{\mathcal{M}}_{g,n})$ over
$\mathbb{Q}$ (of top degree $d = 6g - 6 + 2n$):
- Lemma `\ref{socles}` shows that the forgetful pushforward
  $\pi_* : RH^{d+2}(\overline{\mathcal{M}}_{g,n+1}) \to RH^d(\overline{\mathcal{M}}_{g,n})$
  is an isomorphism because both top-degree groups are 1-dimensional over
  $\mathbb{Q}$ and the pushforward is nonzero.
- Lemma `\ref{lem:increasemarkings}` deduces that if
  $RH^*(\overline{\mathcal{M}}_{g,n})$ is not Gorenstein, then
  $RH^*(\overline{\mathcal{M}}_{g,n+1})$ is not Gorenstein, using
  $\frac{1}{2g-2+n} \pi_*(\pi^* \alpha \cdot \psi_{n+1}) = \alpha$, the
  projection formula $\pi_*(\pi^* \beta \cdot \delta) = \beta \cdot \pi_* \delta$,
  and injectivity of $\pi_*$ in top degree.
- Lemma `\ref{lem:increasegenus}` deduces that if
  $RH^*(\overline{\mathcal{M}}_g)$ is not Gorenstein, then
  $RH^*(\overline{\mathcal{M}}_{g+1})$ is not Gorenstein, attaching an
  elliptic tail via $\varphi : \overline{\mathcal{M}}_{g,1} \times \overline{\mathcal{M}}_{1,1} \to \overline{\mathcal{M}}_{g+1}$
  and applying the projection formula, the Kunneth decomposition of
  $\varphi^* \zeta$, the self-intersection formula
  $\varphi^* \varphi_*(\alpha \otimes 1) = \alpha(\delta_{1,\emptyset} - \psi_1) \otimes 1 + \alpha \otimes (-\psi_1)$,
  and $\mathrm{pr}_{1*}(\varphi^* \varphi_*(\alpha \otimes 1)) = -\frac{1}{24} \alpha \ne 0$.

Conventions mapped to Mathlib:
- `IsGorenstein gr d` asserts nondegeneracy of the Poincare pairing
  `gr k × gr (d - k) → gr d` for all `k ≤ d`.
- Part 1 formalizes the 1-dimensional socle isomorphism step of Lemma
  `\ref{socles}`: any `ℚ`-linear map between 1-dimensional submodules with a
  nonzero image element is bijective (both injective and surjective).
- Part 2 formalizes the exact transfer argument of Lemma
  `\ref{lem:increasemarkings}`, yielding both `Function.Injective pull` and the
  explicit nonzero socle-pairing-zero witness `pull β ∈ grB k`, hence
  `¬ IsGorenstein grB (d + 2)`.
- Part 3 formalizes the exact elliptic-tail transfer argument of Lemma
  `\ref{lem:increasegenus}` using Mathlib's `TensorProduct ℚ A₁ E`, yielding
  the explicit witness `φ_push (pull_π β ⊗ₜ 1) ∈ grC (k + 2)`, hence
  `¬ IsGorenstein grC (d + 6)`.
- Part 4 iterates Lemma `\ref{lem:increasemarkings}` along any chain of
  forgetful maps to show `¬ IsGorenstein (gr 0) d₀ → ∀ m, ¬ IsGorenstein (gr m) (d₀ + 2 * m)`.

Not stated: constructing the moduli spaces $\overline{\mathcal{M}}_{g,n}$,
their tautological rings $RH^*(\overline{\mathcal{M}}_{g,n})$, or verifying the
geometric axioms (projection formula, self-intersection formula, Kunneth
decomposition, and non-tautological bielliptic cycle Theorem
`\ref{biellipticnontaut}`) needed to prove Theorem `\ref{thm:main}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2406_10516

open scoped TensorProduct

/-- Gorenstein (Poincare duality) property for a graded `ℚ`-algebra of top degree `d`. -/
def IsGorenstein {R : Type} [CommRing R] [Algebra ℚ R]
    (gr : ℕ → Submodule ℚ R) (d : ℕ) : Prop :=
  ∀ k : ℕ, k ≤ d → ∀ β ∈ gr k, (∀ γ ∈ gr (d - k), β * γ = 0) → β = 0

/-- Axioms of a forgetful map `π : M̄_{g,n+1} → M̄_{g,n}` on tautological rings. -/
structure ForgetfulData {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (grA : ℕ → Submodule ℚ A) (grB : ℕ → Submodule ℚ B) (d : ℕ) where
  pull : A →ₐ[ℚ] B
  push : B →ₗ[ℚ] A
  psi : B
  coeff : ℚ
  hcoeff : coeff ≠ 0
  hpull_deg : ∀ k a, a ∈ grA k → pull a ∈ grB k
  hpush_deg : ∀ k b, b ∈ grB (k + 2) → push b ∈ grA k
  hproj : ∀ a b, push (pull a * b) = a * push b
  hsection : ∀ a, push (pull a * psi) = coeff • a
  hsocle_inj : ∀ b ∈ grB (d + 2), push b = 0 → b = 0

theorem main :
    (∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
      (U : Submodule ℚ A) (V : Submodule ℚ B) (f : U →ₗ[ℚ] V),
      Module.finrank ℚ U = 1 → Module.finrank ℚ V = 1 → (∃ u : U, f u ≠ 0) →
      Function.Injective f ∧ Function.Surjective f) ∧
    (∀ (A B : Type) [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
      (grA : ℕ → Submodule ℚ A) (grB : ℕ → Submodule ℚ B) (d : ℕ)
      (π : ForgetfulData grA grB d)
      (_hA_mul : ∀ i j a b, a ∈ grA i → b ∈ grA j → a * b ∈ grA (i + j))
      (_hB_mul : ∀ i j a b, a ∈ grB i → b ∈ grB j → a * b ∈ grB (i + j)),
      Function.Injective π.pull ∧
      (∀ k ≤ d, ∀ β ∈ grA k, β ≠ 0 → (∀ γ ∈ grA (d - k), β * γ = 0) →
        π.pull β ∈ grB k ∧ π.pull β ≠ 0 ∧ ∀ δ ∈ grB (d + 2 - k), π.pull β * δ = 0) ∧
      (¬ IsGorenstein grA d → ¬ IsGorenstein grB (d + 2))) ∧
    (∀ (A A₁ E C : Type)
      [CommRing A] [Algebra ℚ A] [CommRing A₁] [Algebra ℚ A₁]
      [CommRing E] [Algebra ℚ E] [CommRing C] [Algebra ℚ C]
      (grA : ℕ → Submodule ℚ A) (grA₁ : ℕ → Submodule ℚ A₁) (grC : ℕ → Submodule ℚ C)
      (d : ℕ) (π : ForgetfulData grA grA₁ d)
      (_hA₁_mul : ∀ i j a b, a ∈ grA₁ i → b ∈ grA₁ j → a * b ∈ grA₁ (i + j))
      (_hA₁_vanish : grA₁ (d + 4) = ⊥)
      (ψE : E) (s : A₁)
      (φ_pull : C →ₐ[ℚ] (A₁ ⊗[ℚ] E))
      (φ_push : (A₁ ⊗[ℚ] E) →ₗ[ℚ] C)
      (pr1_push : (A₁ ⊗[ℚ] E) →ₗ[ℚ] A₁)
      (_hφ_push_deg : ∀ k a, a ∈ grA₁ k → φ_push (a ⊗ₜ[ℚ] (1 : E)) ∈ grC (k + 2))
      (_hφ_proj : ∀ u ζ, φ_push u * ζ = φ_push (u * φ_pull ζ))
      (_hself : ∀ a, φ_pull (φ_push (a ⊗ₜ[ℚ] (1 : E))) = (a * s) ⊗ₜ[ℚ] (1 : E) + a ⊗ₜ[ℚ] (-ψE))
      (_hpr1_one : ∀ a, pr1_push (a ⊗ₜ[ℚ] (1 : E)) = 0)
      (_hpr1_psi : ∀ a, pr1_push (a ⊗ₜ[ℚ] ψE) = (1 / 24 : ℚ) • a)
      (_hkunneth : ∀ k ≤ d, ∀ ζ ∈ grC (d + 4 - k),
        ∃ γ₁ ∈ grA₁ (d + 4 - k), ∃ γ₂ ∈ grA₁ (d + 2 - k),
          φ_pull ζ = γ₁ ⊗ₜ[ℚ] (1 : E) + γ₂ ⊗ₜ[ℚ] ψE),
      ¬ IsGorenstein grA d → ¬ IsGorenstein grC (d + 6)) ∧
    (∀ (R : ℕ → Type) [∀ m, CommRing (R m)] [∀ m, Algebra ℚ (R m)]
      (gr : ∀ m, ℕ → Submodule ℚ (R m)) (d₀ : ℕ)
      (_πs : ∀ m, ForgetfulData (gr m) (gr (m + 1)) (d₀ + 2 * m))
      (_hmul : ∀ m i j a b, a ∈ gr m i → b ∈ gr m j → a * b ∈ gr m (i + j)),
      ¬ IsGorenstein (gr 0) d₀ → ∀ m : ℕ, ¬ IsGorenstein (gr m) (d₀ + 2 * m)) := by sorry

end OMA.S_arxiv_2406_10516
