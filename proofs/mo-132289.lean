import OMAStatements.S_mo_132289
import Mathlib

open AlgebraicGeometry CategoryTheory Set

namespace MO132289

private theorem lift_iff {S X : Scheme.{0}} (s : S ⟶ X) (U : X.Opens) :
    (∃ lift : S ⟶ U.toScheme, lift ≫ U.ι = s) ↔ range s ⊆ U := by
  constructor
  · rintro ⟨lift, rfl⟩
    rintro x ⟨y, rfl⟩
    exact (lift y).property
  · intro h
    rw [← Scheme.Opens.range_ι] at h
    exact ⟨IsOpenImmersion.lift U.ι s h, IsOpenImmersion.lift_fac U.ι s h⟩

private noncomputable def points (_ : ℕ) : Scheme.{0} := Scheme.Spec.obj (Opposite.op (CommRingCat.of (ZMod 2)))

private theorem coproduct_not_compact : ¬ IsCompact (univ : Set (∐ points : Scheme.{0})) := by
  intro hc
  let f : (∐ points : Scheme.{0}) → ℕ := fun x => ((sigmaMk points).symm x).1
  have hf : Continuous f :=
    (continuous_sigma_iff.mpr (fun _ => continuous_const)).comp (sigmaMk points).symm.continuous
  have hs : Function.Surjective f := by
    intro n
    let x : points n := Classical.choice (inferInstance : Nonempty (PrimeSpectrum (ZMod 2)))
    refine ⟨sigmaMk points ⟨n, x⟩, ?_⟩
    change ((sigmaMk points).symm (sigmaMk points ⟨n, x⟩)).1 = n
    rw [Homeomorph.symm_apply_apply]
  have hk := hc.image hf
  rw [image_univ, hs.range_eq, isCompact_iff_finite] at hk
  exact infinite_univ.not_finite hk

theorem solution : type_of% @OMA.S_mo_132289.main := by
  refine ⟨fun _ _ s U _ => lift_iff s U, ⟨∐ points, ∐ points, 𝟙 _, 𝟙 _, inferInstance, by simp, ?_⟩⟩
  rintro ⟨U, hU, h⟩
  have hcover := (lift_iff (𝟙 (∐ points)) U).mp h
  have he : (U : Set (∐ points : Scheme.{0})) = univ :=
    eq_univ_of_forall (fun x => hcover ⟨x, rfl⟩)
  exact coproduct_not_compact (he ▸ hU.isCompact)

end MO132289

theorem OMA.solution : type_of% @OMA.S_mo_132289.main := MO132289.solution
