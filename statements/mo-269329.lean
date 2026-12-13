import Mathlib

/-!
# Reduction of the universal adic divided power thickening

Source: https://mathoverflow.net/questions/269329

Use Fontaine's formulation in Section 2.1.2, with a principal divided power
ideal in the base. The target of the complete thickening is assumed to be
torsion-free for the generator, as is the ring of integers in the question.
Taking the base to be the p-adic integers, the generator to be p, and the
initial complete thickening to be Fontaine's ring gives the stated case.
-/

namespace OMA.S_mo_269329

universe u

open Ideal DividedPowers

variable {S T Λ : Type u} [CommRing S] [CommRing T] [CommRing Λ]

abbrev principalPower (a : S) (n : ℕ) : Ideal S := Ideal.span {a ^ n}

/-- Completeness and separatedness for the powers of a principal ideal. -/
def CompleteAt (a : S) : Prop :=
  (∀ x : S, (∀ k : ℕ, a ^ k ∣ x) → x = 0) ∧
  ∀ x : ℕ → S, (∀ i j, i ≤ j → a ^ i ∣ x i - x j) →
    ∃ y : S, ∀ i, a ^ i ∣ x i - y

/-- Compatibility with the divided powers of the principal ideal in the base. -/
def Compatible (π : Λ) (δ : DividedPowers (Ideal.span {π}))
    (s : Λ →+* S) (f : S →+* T) (γ : DividedPowers (RingHom.ker f)) : Prop :=
  ∀ m a, f (a * s π) = 0 → γ.dpow m (a * s π) = a ^ m * s (δ.dpow m π)

/-- The map on the quotients by the n-th powers of the distinguished element. -/
def reduceMap (f : S →+* T) (a : S) (b : T) (h : f a = b) (n : ℕ) :
    S ⧸ principalPower a n →+* T ⧸ principalPower b n :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp f) (by
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hz
    have hzero : Ideal.Quotient.mk (principalPower b n) (b ^ n) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [map_mul, RingHom.comp_apply, map_pow, h, hzero, zero_mul])

/-- The initiality property over the unreduced target. -/
def Initial (π : Λ) (δ : DividedPowers (Ideal.span {π}))
    (s : Λ →+* S) (b : Λ →+* T) (f : S →+* T)
    (γ : DividedPowers (RingHom.ker f)) : Prop :=
  ∀ (U : Type u) [CommRing U] (u : Λ →+* U) (g : U →+* T)
    (η : DividedPowers (RingHom.ker g)),
    g.comp u = b → Function.Surjective g → CompleteAt (u π) → Compatible π δ u g η →
    ∃! h : S →+* U, h.comp s = u ∧ g.comp h = f ∧ γ.IsDPMorphism η h

/-- Reduction carries the divided powers and the initiality property through every
positive level. Every test thickening at that level is the reduction of a complete
thickening of the unreduced target. Maps from the base are written as maps from
the original base, with its n-th power killed in the reduced rings. -/
theorem main :
    ∀ (Λ B A : Type u) [CommRing Λ] [CommRing B] [CommRing A]
      (π : Λ) (δ : DividedPowers (Ideal.span {π}))
      (b : Λ →+* B) (a : Λ →+* A) (θ : A →+* B)
      (γ : DividedPowers (RingHom.ker θ)),
      θ.comp a = b → Function.Surjective θ →
      Function.Injective (fun x : B => b π * x) → CompleteAt (b π) →
      CompleteAt (a π) → Compatible π δ a θ γ → Initial π δ a b θ γ →
      ∀ n : ℕ, 0 < n →
      let qA := Ideal.Quotient.mk (principalPower (a π) n)
      let qB := Ideal.Quotient.mk (principalPower (b π) n)
      ∃ (θn : A ⧸ principalPower (a π) n →+* B ⧸ principalPower (b π) n)
        (γn : DividedPowers (RingHom.ker θn)),
        θn.comp qA = qB.comp θ ∧ Function.Surjective θn ∧
        γ.IsDPMorphism γn qA ∧ Compatible π δ (qA.comp a) θn γn ∧
        ∀ (R : Type u) [CommRing R] (r : Λ →+* R)
          (σ : R →+* B ⧸ principalPower (b π) n)
          (η : DividedPowers (RingHom.ker σ)),
          (r π) ^ n = 0 → σ.comp r = qB.comp b → Function.Surjective σ →
          Compatible π δ r σ η →
          (∃ (U : Type u) (_ : CommRing U) (u : Λ →+* U) (g : U →+* B)
            (e : U →+* R) (ξ : DividedPowers (RingHom.ker g)),
            g.comp u = b ∧ e.comp u = r ∧ σ.comp e = qB.comp g ∧
            Function.Surjective g ∧ Function.Surjective e ∧
            RingHom.ker e = principalPower (u π) n ∧ CompleteAt (u π) ∧
            Compatible π δ u g ξ ∧ ξ.IsDPMorphism η e ∧
            (∀ y : RingHom.ker σ, ∃! x : RingHom.ker g, e x = y)) ∧
          (∃! h : A ⧸ principalPower (a π) n →+* R,
            h.comp (qA.comp a) = r ∧ σ.comp h = θn ∧ γn.IsDPMorphism η h) := by sorry

end OMA.S_mo_269329
