import OMAStatements.S_mo_22335
import Mathlib
-- Credit: @pankajarm
-- Counterexample: Spec C -> Spec R is flat and surjective, the identity of Spec C is constant on fibers,
-- but it does not factor, since there is no ring map C -> R.

open AlgebraicGeometry CategoryTheory in
theorem OMA.S_mo_22335.counter : ¬ (∀ (X Y : Scheme.{0}) (π : X ⟶ Y), Flat π → Surjective π →
    ∀ (Z : Scheme.{0}) (f : X ⟶ Z),
    (∀ x x' : X, π x = π x' → f x = f x') →
    ∃ g : Y ⟶ Z, π ≫ g = f) := by
  intro H
  let φ : CommRingCat.of ℝ ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (algebraMap ℝ ℂ)
  have hflat : Flat (Spec.map φ) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    show RingHom.Flat (algebraMap ℝ ℂ)
    exact RingHom.Flat.of_isField (Field.toIsField ℝ) _
  have hsurj : Surjective (Spec.map φ) := by
    constructor
    intro y
    obtain ⟨x⟩ : Nonempty (Spec (CommRingCat.of ℂ)) := inferInstance
    exact ⟨x, Subsingleton.elim (α := PrimeSpectrum ℝ) _ _⟩
  obtain ⟨g, -⟩ := H _ _ (Spec.map φ) hflat hsurj _ (𝟙 _)
    (fun x x' _ => congrArg _ (Subsingleton.elim (α := PrimeSpectrum ℂ) x x'))
  let ψ : ℂ →+* ℝ := (Spec.preimage g).hom
  have h1 : ψ Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  nlinarith [sq_nonneg (ψ Complex.I)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_22335.main) := OMA.S_mo_22335.counter
