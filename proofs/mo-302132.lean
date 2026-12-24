import OMAStatements.S_mo_302132
import Mathlib
open AlgebraicGeometry CategoryTheory Limits

universe u
namespace Fab3
theorem et1 (X : Scheme.{u}) : Etale (𝟙 X) := inferInstance
abbrev R : CommRingCat.{u} := CommRingCat.of (ULift.{u} ℤ)
abbrev R' : CommRingCat.{u} := CommRingCat.of (Localization.Away (2 : ULift.{u} ℤ))
noncomputable abbrev φ : Spec R'.{u} ⟶ Spec R.{u} :=
  Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (Localization.Away (2 : ULift.{u} ℤ))))

instance : IsOpenImmersion φ.{u} := by unfold φ; infer_instance

instance : IsDomain (ULift.{u} ℤ) :=
  Function.Injective.isDomain (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).toRingHom ULift.ringEquiv.injective
instance : IsNoetherianRing (ULift.{u} ℤ) :=
  isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ).symm

theorem oi {A : Scheme.{u}} (e : A = Spec R'.{u}) : IsOpenImmersion (eqToHom e ≫ φ.{u}) := by
  subst e; simpa using (inferInstance : IsOpenImmersion φ.{u})


theorem three (i j k : ULift.{u} Bool) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False := by
  rcases i with ⟨_ | _⟩ <;> rcases j with ⟨_ | _⟩ <;> rcases k with ⟨_ | _⟩ <;> simp at hij hik hjk

noncomputable def D' : GlueData' Scheme.{u} where
  J := ULift.{u} Bool
  U _ := Spec R
  V _ _ _ := Spec R'
  f _ _ _ := φ
  t _ _ _ := 𝟙 _
  t' i j k hij hik hjk := (three i j k hij hik hjk).elim
  t_fac i j k hij hik hjk := (three i j k hij hik hjk).elim
  t_inv := by intros; simp
  cocycle i j k hij hik hjk := (three i j k hij hik hjk).elim

noncomputable def D : Scheme.GlueData.{u} where
  toGlueData := GlueData.ofGlueData' D'
  f_open i j := by
    change IsOpenImmersion (D'.f' i j)
    unfold GlueData'.f'
    split
    · infer_instance
    · exact oi _

noncomputable abbrev X : Scheme.{u} := D.{u}.glued
noncomputable abbrev f : X.{u} ⟶ Spec R.{u} := specULiftZIsTerminal.from _

theorem etale_f : Etale f.{u} := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  refine IsZariskiLocalAtSource.of_openCover (P := @Etale.{u}) D.openCover (fun i => ?_)
  have : D.openCover.f i ≫ f.{u} = 𝟙 (Spec R.{u}) := specULiftZIsTerminal.hom_ext _ _
  rw [this]
  exact et1 _

instance : Finite D.{u}.openCover.I₀ := inferInstanceAs (Finite (ULift.{u} Bool))
instance (i) : CompactSpace (D.{u}.openCover.X i) := inferInstanceAs (CompactSpace (Spec R.{u}))
instance : IsNoetherianRing R.{u} := inferInstanceAs (IsNoetherianRing (ULift.{u} ℤ))

theorem noeth : IsNoetherian X.{u} := by
  have h1 : IsLocallyNoetherian X.{u} :=
    (isLocallyNoetherian_iff_openCover D.openCover).2
      (fun i => inferInstanceAs (IsLocallyNoetherian (Spec R.{u})))
  have h2 : CompactSpace X.{u} := D.openCover.compactSpace
  exact { }

instance : Nontrivial (Localization.Away (2 : ULift.{u} ℤ)) :=
  (IsLocalization.injective (M := Submonoid.powers (2 : ULift.{u} ℤ)) _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by
      intro h; exact absurd (congrArg ULift.down h) (by decide)))).nontrivial

instance : IsDominant φ.{u} := by
  refine ⟨?_⟩
  exact IsOpen.dense φ.isOpenEmbedding.isOpen_range (Set.range_nonempty _)

theorem nonunit : ¬ IsUnit (2 : ULift.{u} ℤ) := by
  intro h
  have := h.map (ULift.ringEquiv : ULift.{u} ℤ ≃+* ℤ)
  rw [Int.isUnit_iff] at this
  rcases this with h | h <;> exact absurd h (by decide)

theorem hne : (ULift.up true : ULift.{u} Bool) ≠ ULift.up false := by simp

noncomputable def i0 : D.{u}.J := (ULift.up true : ULift.{u} Bool)
noncomputable def i1 : D.{u}.J := (ULift.up false : ULift.{u} Bool)
noncomputable def j0 : Spec R.{u} ⟶ X.{u} := D.ι i0
noncomputable def j1 : Spec R.{u} ⟶ X.{u} := D.ι i1

theorem glue : φ.{u} ≫ j0 = φ.{u} ≫ j1 := by
  have h := D.{u}.glue_condition ⟨false⟩ ⟨true⟩
  simp [D, D', GlueData.ofGlueData', GlueData'.f', hne.symm] at h
  exact (cancel_epi (eqToHom _)).1 h

theorem key (A : Scheme.{u}) (g : A ⟶ Spec R.{u}) (h : ∃ e : A = Spec R'.{u}, g = eqToHom e ≫ φ)
    (z : A) : (2 : ULift.{u} ℤ) ∉ (show PrimeSpectrum (ULift.{u} ℤ) from g z).asIdeal := by
  obtain ⟨e, rfl⟩ := h
  subst e
  intro h2
  have h3 : algebraMap (ULift.{u} ℤ) (Localization.Away (2 : ULift.{u} ℤ)) 2 ∈
      (show PrimeSpectrum (Localization.Away (2 : ULift.{u} ℤ)) from z).asIdeal := by
    exact h2
  exact (show PrimeSpectrum (Localization.Away (2 : ULift.{u} ℤ)) from z).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ h3 (IsLocalization.Away.algebraMap_isUnit _))

theorem fkey : ∃ e : D.{u}.V (i0, i1) = Spec R'.{u}, D.f i0 i1 = eqToHom e ≫ φ := by
  refine ⟨by simp [D, D', GlueData.ofGlueData', i0, i1], ?_⟩
  simp [D, D', GlueData.ofGlueData', GlueData'.f', i0, i1]

theorem notQA : ¬ Scheme.IsQuasiAffine X.{u} := by
  intro hq
  have e : j0.{u} = j1 := ext_of_isDominant φ.{u} glue
  obtain ⟨m, hm, h2⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : ULift.{u} ℤ)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact nonunit)
  let x : Spec R.{u} := (⟨m, hm.isPrime⟩ : PrimeSpectrum (ULift.{u} ℤ))
  have hx : j0.{u} x = j1 x := e ▸ rfl
  have hr := (D.{u}.ι_eq_iff i0 i1 x x).1 hx
  obtain ⟨z, hz, -⟩ := hr
  have := key _ _ fkey z
  have hz' : (D.f i0 i1) z = x := hz
  have h4 : (2 : ULift.{u} ℤ) ∈ (show PrimeSpectrum (ULift.{u} ℤ) from x).asIdeal :=
    h2 (Ideal.subset_span rfl)
  exact this (hz'.symm ▸ h4)
end Fab3

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302132.main) := by
  intro h
  exact Fab3.notQA (@h Fab3.X (Spec Fab3.R) Fab3.noeth inferInstance inferInstance Fab3.f Fab3.etale_f)
