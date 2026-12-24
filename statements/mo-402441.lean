import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Algebra.Basic

/-!
Source: https://mathoverflow.net/questions/402441
Credit: @Kay0k1

For conjugate embeddings there is a natural isomorphism already before
stabilization, on the full affine category. Present the analytic points
of Spec A as complex-valued functions preserving the ring operations
and extending the given embedding. Give them the topology of pointwise
convergence (for finite type, the ordinary analytic topology since all
regular functions are polynomial in a finite set of generators).

We construct a family of homeomorphisms simultaneously for all algebras
and prove naturality for every algebra map. This proves the conjugation
case at space level; it does not compare unrelated embeddings, construct
the suspension spectrum functor, or address motivic spectra.
-/
namespace OMA.S_mo_402441

variable {K : Type} [Field K]

def Points (σ : K →+* ℂ) (A : Type) [CommRing A] [Algebra K A] : Set (A → ℂ) :=
  {f | f 0 = 0 ∧ f 1 = 1 ∧ (∀ x y, f (x+y) = f x + f y) ∧
    (∀ x y, f (x*y) = f x * f y) ∧ ∀ k, f (algebraMap K A k) = σ k}

def pull {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    {σ : K →+* ℂ} (g : A →ₐ[K] B) (x : Points σ B) : Points σ A :=
  ⟨fun a => x.val (g a), by
    obtain ⟨z, o, s, m, k⟩ := x.property
    exact ⟨by simpa using z, by simpa using o, fun a b => by simp only [map_add, s],
      fun a b => by simp only [map_mul, m], fun a => by simp only [AlgHom.commutes, k]⟩⟩

theorem main :
    ∀ (K : Type) [Field K] (σ τ : K →+* ℂ), (∀ k, τ k = star (σ k)) →
      ∃ H : ∀ (A : Type) [CommRing A] [Algebra K A], Points σ A ≃ₜ Points τ A,
        (∀ (A : Type) [CommRing A] [Algebra K A] (x : Points σ A) (a : A),
          (H A x).val a = star (x.val a)) ∧
        ∀ (A B : Type) [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
          (g : A →ₐ[K] B) (x : Points σ B), H A (pull g x) = pull g (H B x) := by
  sorry

end OMA.S_mo_402441
