import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Functorial interpretation of formal completion (MO 352276)

Let `S = Spec R`, `X = Spec B` be an `S`-scheme (`B` an `R`-algebra), and `e : S → X` a section
(`ε : B →ₐ[R] R`) with defining ideal `I = RingHom.ker ε`.
1. For any `R`-algebra `A` (`T = Spec A → S`), the set-theoretic formal neighborhood
   `SetTheoreticPt R B ε A` consists of `R`-algebra maps `φ : B →ₐ[R] A` whose induced map
   `Spec φ` sends every prime of `A` into `e(S)` (i.e. `I ≤ p.comap φ.toRingHom` for all prime
   `p : Ideal A`, equivalently `I ≤ (nilradical A).comap φ.toRingHom`).
2. The formal completion `FormalCompPt R B ε A` is the ind-scheme colimit
   `varinjlim_n Hom_R(B ⧸ I ^ (n + 1), A)` (represented as a quotient of
   `Σ n : ℕ, (B ⧸ I ^ (n + 1)) →ₐ[R] A`).
3. Both when `I` is finitely generated (`I.FG`, for arbitrary `A`) and when `nilradical A` is
   nilpotent (e.g. `A` Artinian/Noetherian, for arbitrary `I`), `SetTheoreticPt R B ε A` is
   canonically equivalent (`Equiv`) to `FormalCompPt R B ε A`, naturally in `A`.
4. For any ideal `J : Ideal A`, the fiber of `(B →ₐ[R] A) → (B →ₐ[R] A ⧸ J)` over the
   identity section `mkₐ R J ∘ₐ (Algebra.ofId R A).comp ε` is `{ φ : B →ₐ[R] A // I ≤ J.comap φ.toRingHom }`,
   and when `J` is nilpotent this also coincides with `FormalCompPt R B ε A`.
-/

namespace OMA.S_mo_352276

universe u v w

section

variable (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B] (ε : B →ₐ[R] R)

/-- `R`-algebra maps `φ : B →ₐ[R] A` whose `Spec` image lies set-theoretically in `e(S)`. -/
abbrev SetTheoreticPt (A : Type w) [CommRing A] [Algebra R A] : Type (max v w) :=
  { φ : B →ₐ[R] A // ∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom }

/-- Points of the `n`-th infinitesimal neighborhood `Spec (B ⧸ I^(n+1))` over `A`. -/
abbrev InfinitesimalPt (A : Type w) [CommRing A] [Algebra R A] : Type (max v w) :=
  Σ n : ℕ, (B ⧸ (RingHom.ker ε.toRingHom) ^ (n + 1)) →ₐ[R] A

/-- Equivalence relation identifying infinitesimal points that induce the same map `B →ₐ[R] A`. -/
def formalCompRel (A : Type w) [CommRing A] [Algebra R A]
    (x y : InfinitesimalPt R B ε A) : Prop :=
  x.2.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (x.1 + 1))) =
    y.2.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (y.1 + 1)))

/-- Setoid for the colimit `varinjlim_n Hom_R(B ⧸ I^(n+1), A)`. -/
def formalCompSetoid (A : Type w) [CommRing A] [Algebra R A] :
    Setoid (InfinitesimalPt R B ε A) where
  r := formalCompRel R B ε A
  iseqv :=
    ⟨fun _ => rfl,
     fun h => h.symm,
     fun h₁ h₂ => h₁.trans h₂⟩

/-- The formal completion functor `X̂(A) = varinjlim_n Hom_R(B ⧸ I^(n+1), A)`. -/
abbrev FormalCompPt (A : Type w) [CommRing A] [Algebra R A] : Type (max v w) :=
  Quotient (formalCompSetoid R B ε A)

end

/-- Main theorem for MO 352276:
1. For any `R`-algebra `A`, `φ : B →ₐ[R] A` sends `Spec A` into `e(S)` iff
   `I ≤ (nilradical A).comap φ.toRingHom`.
2. If either `I.FG` (finitely generated ideal) or `IsNilpotent (nilradical A)`, then
   `SetTheoreticPt R B ε A` is canonically equivalent to `FormalCompPt R B ε A` via
   `⟦⟨n, ψ⟩⟧ ↦ ψ ∘ mkₐ R (I^(n+1))`, naturally in `R`-algebra maps `A →ₐ[R] A'`.
3. For any ideal `J : Ideal A`, the fiber of `postcomp (mkₐ R J)` over the reduced section
   `mkₐ R J ∘ₐ (Algebra.ofId R A).comp ε` is `{ φ : B →ₐ[R] A // I ≤ J.comap φ.toRingHom }`,
   which is also canonically equivalent to `FormalCompPt R B ε A` whenever `IsNilpotent J`
   and `nilradical A ≤ J` (e.g. `J = m_A` for an Artin local `R`-algebra). -/
theorem main :
    ∀ {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
      (ε : B →ₐ[R] R),
    (∀ {A : Type w} [CommRing A] [Algebra R A] (φ : B →ₐ[R] A),
      (∀ p : Ideal A, p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap φ.toRingHom) ↔
        RingHom.ker ε.toRingHom ≤ (nilradical A).comap φ.toRingHom) ∧
    (∀ {A : Type w} [CommRing A] [Algebra R A],
      (RingHom.ker ε.toRingHom).FG ∨ IsNilpotent (nilradical A) →
      ∃ e : FormalCompPt R B ε A ≃ SetTheoreticPt R B ε A,
        (∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
          (e (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
            ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1))))) ∧
    (∀ {A A' : Type w} [CommRing A] [Algebra R A] [CommRing A'] [Algebra R A']
      (f : A →ₐ[R] A') (φ : SetTheoreticPt R B ε A),
      ∀ p : Ideal A', p.IsPrime → RingHom.ker ε.toRingHom ≤ p.comap (f.comp φ.1).toRingHom) ∧
    (∀ {A : Type w} [CommRing A] [Algebra R A] (J : Ideal A) (φ : B →ₐ[R] A),
      (Ideal.Quotient.mkₐ R J).comp φ =
        (Ideal.Quotient.mkₐ R J).comp ((Algebra.ofId R A).comp ε) ↔
        RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom) ∧
    (∀ {A : Type w} [CommRing A] [Algebra R A] (J : Ideal A),
      IsNilpotent J → nilradical A ≤ J →
      ∃ eJ : FormalCompPt R B ε A ≃ { φ : B →ₐ[R] A // RingHom.ker ε.toRingHom ≤ J.comap φ.toRingHom },
        ∀ (n : ℕ) (ψ : (B ⧸ RingHom.ker ε.toRingHom ^ (n + 1)) →ₐ[R] A),
          (eJ (Quotient.mk (formalCompSetoid R B ε A) ⟨n, ψ⟩)).1 =
            ψ.comp (Ideal.Quotient.mkₐ R (RingHom.ker ε.toRingHom ^ (n + 1)))) := by
  sorry

end OMA.S_mo_352276
