import Mathlib

/-!
# Formally smooth morphism with a formally smooth source

Source: https://mathoverflow.net/questions/134537

Let f : X ⟶ Y be a morphism of k-schemes over a field k.
If X is formally smooth over k and f is formally smooth and surjective,
is Y necessarily formally smooth over k?
-/

namespace OMA.S_mo_134537

open AlgebraicGeometry CategoryTheory

universe u

/-- A morphism of schemes `f : X ⟶ Y` is formally smooth if for every commutative ring `R`,
every square-zero ideal `I ≤ R`, every morphism `g : Spec R ⟶ Y`, and every morphism
`h : Spec (R ⧸ I) ⟶ X` compatible with `f` and `g`, there exists a finite open cover of
`Spec R` by principal affine opens `Spec (Localization.Away r)` on each of which `h` lifts
to a `Y`-morphism `Spec (Localization.Away r) ⟶ X`. -/
def FormallySmooth {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (R : Type u) [CommRing R] (I : Ideal R), I ^ 2 = ⊥ →
    ∀ (g : Spec (CommRingCat.of R) ⟶ Y)
      (h : Spec (CommRingCat.of (R ⧸ I)) ⟶ X),
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ g = h ≫ f →
      ∃ (s : Finset R), Ideal.span (s : Set R) = ⊤ ∧
        ∀ r ∈ s,
          let Ir : Ideal (Localization.Away r) :=
            Ideal.map (algebraMap R (Localization.Away r)) I
          let qr : R ⧸ I →+* Localization.Away r ⧸ Ir :=
            Ideal.Quotient.lift I
              ((Ideal.Quotient.mk Ir).comp (algebraMap R (Localization.Away r)))
              (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha))
          ∃ l : Spec (CommRingCat.of (Localization.Away r)) ⟶ X,
            Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Ir)) ≫ l =
              Spec.map (CommRingCat.ofHom qr) ≫ h ∧
            l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r))) ≫ g

theorem main :
    ∀ (k : Type u) [Field k] (X Y : Scheme.{u})
      (pX : X ⟶ Spec (CommRingCat.of k))
      (pY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y),
      f ≫ pY = pX →
      FormallySmooth pX →
      FormallySmooth f →
      Function.Surjective f.base →
      FormallySmooth pY := by
  sorry

end OMA.S_mo_134537