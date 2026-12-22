import Mathlib

/-!
# MathOverflow 282156: On the coherence of a Néron-ring

Question URL: https://mathoverflow.net/questions/282156
Answer URL: https://mathoverflow.net/a/282248
Asker: Pierre
Answerer: Mark Spivakovsky

Let `A = varinjlim_{λ ∈ Λ} A_λ` be an inductive limit of geometric regular local rings
`(A_λ, m_λ)` over an infinite field `K`, where each `A_λ` is a localization of a smooth
`K`-algebra of finite type at a prime ideal, and transition maps `φ_{μ,λ} : A_λ → A_μ`
are `K`-algebra homomorphisms (not necessarily flat).

Given `λ₀ ∈ Λ` and finitely many polynomials `f₁, …, fₙ ∈ A_{λ₀}[X]` such that
`fᵢ(k) ∈ m_{A_{λ₀}}` for all `i` and all `k ∈ K`, consider polynomials `F ∈ A[X]`
satisfying condition `(#)`: for every `k ∈ K`, `F(k)` lies in the ideal of `A` generated
by the images of `f₁(k), …, fₙ(k)`.

The question asks whether there always exists a proper finitely generated ideal `I ≠ ⊤`
of `A[X]` containing every `F ∈ A[X]` that satisfies `(#)`.
-/

namespace OMA.S_mo_282156

/-- A `K`-algebra `R` is a geometric regular local ring over `K` if it is a local ring
isomorphic as a `K`-algebra to the localization of a smooth finite-type `K`-algebra at a
prime ideal. -/
def IsGeometricLocal (K : Type) [Field K] (R : Type) [CommRing R] [Algebra K R] : Prop :=
  IsLocalRing R ∧
  ∃ (B : Type) (_ : CommRing B) (_ : Algebra K B),
    Algebra.Smooth K B ∧ Algebra.FiniteType K B ∧
    ∃ (P : Ideal B) (_ : P.IsPrime), Nonempty (R ≃ₐ[K] Localization.AtPrime P)

theorem main :
    ∀ (K : Type) [Field K] [Infinite K]
      (Λ : Type) [Preorder Λ] [Nonempty Λ] [IsDirected Λ (· ≤ ·)]
      (A_sys : Λ → Type) [∀ l, CommRing (A_sys l)] [∀ l, Algebra K (A_sys l)]
      (_hgeom : ∀ l, IsGeometricLocal K (A_sys l))
      (φ : ∀ {l m : Λ}, l ≤ m → A_sys l →ₐ[K] A_sys m)
      (_hφ_id : ∀ l, φ (le_refl l) = AlgHom.id K (A_sys l))
      (_hφ_comp : ∀ {l m p : Λ} (h1 : l ≤ m) (h2 : m ≤ p),
        (φ h2).comp (φ h1) = φ (h1.trans h2))
      (A : Type) [CommRing A] [Algebra K A]
      (ι : ∀ l, A_sys l →ₐ[K] A)
      (_hι_comm : ∀ {l m : Λ} (h : l ≤ m), (ι m).comp (φ h) = ι l)
      (_hcolim : ∀ (C : Type) [CommRing C] [Algebra K C]
        (g : ∀ l, A_sys l →ₐ[K] C),
        (∀ {l m : Λ} (h : l ≤ m), (g m).comp (φ h) = g l) →
        ∃! (u : A →ₐ[K] C), ∀ l, u.comp (ι l) = g l)
      (l₀ : Λ) (n : ℕ) (f : Fin n → Polynomial (A_sys l₀)),
      (∀ (i : Fin n) (k : K),
        haveI : IsLocalRing (A_sys l₀) := (_hgeom l₀).1
        Polynomial.eval (algebraMap K (A_sys l₀) k) (f i) ∈
          IsLocalRing.maximalIdeal (A_sys l₀)) →
      ∃ I : Ideal (Polynomial A), I.FG ∧ I ≠ ⊤ ∧
        ∀ F : Polynomial A,
          (∀ k : K, Polynomial.eval (algebraMap K A k) F ∈
            Ideal.span (Set.range fun i : Fin n =>
              ι l₀ (Polynomial.eval (algebraMap K (A_sys l₀) k) (f i)))) →
          F ∈ I := by
  sorry

end OMA.S_mo_282156
