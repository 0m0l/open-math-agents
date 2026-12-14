import OMAStatements.S_mo_302132
import Mathlib

namespace OMA.P_mo_302132

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
variable (R : CommRingCat.{u}) (r : R)

noncomputable abbrev jj : Spec (CommRingCat.of (Localization.Away r)) ⟶ Spec R :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away r)))

noncomputable abbrev FF : WalkingSpan ⥤ Scheme.{u} := span (jj R r) (jj R r)

instance FF_open {i j : WalkingSpan} (f : i ⟶ j) : IsOpenImmersion ((FF R r).map f) := by
  match i, j, f with
  | _, _, WidePushoutShape.Hom.id _ => simp only [WidePushoutShape.hom_id, CategoryTheory.Functor.map_id]; infer_instance
  | _, _, WidePushoutShape.Hom.init WalkingPair.left => simp; infer_instance
  | _, _, WidePushoutShape.Hom.init WalkingPair.right => simp; infer_instance

noncomputable abbrev XX : Scheme.{u} := colimit (FF R r)

noncomputable def ff : XX R r ⟶ Spec R :=
  colimit.desc (FF R r) (PushoutCocone.mk (𝟙 _) (𝟙 _) rfl)

theorem span_cases (i : WalkingSpan) :
    i = WalkingSpan.zero ∨ i = WalkingSpan.left ∨ i = WalkingSpan.right := by
  rcases i with _ | (_ | _)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem ι_ff_left : colimit.ι (FF R r) WalkingSpan.left ≫ ff R r = 𝟙 (Spec R) :=
  colimit.ι_desc _ _

theorem ι_ff_right : colimit.ι (FF R r) WalkingSpan.right ≫ ff R r = 𝟙 (Spec R) :=
  colimit.ι_desc _ _

theorem ι_ff_zero : colimit.ι (FF R r) WalkingSpan.zero ≫ ff R r = jj R r ≫ 𝟙 (Spec R) :=
  colimit.ι_desc _ _


theorem etale_of (i : WalkingSpan) : Etale (colimit.ι (FF R r) i ≫ ff R r) := by
  obtain rfl | rfl | rfl := span_cases i
  · rw [ι_ff_zero, Category.comp_id]; exact (show Etale (jj R r) from inferInstance)
  · rw [ι_ff_left]; exact (show Etale (𝟙 (Spec R)) from inferInstance)
  · rw [ι_ff_right]; exact (show Etale (𝟙 (Spec R)) from inferInstance)

theorem ff_etale : Etale (ff R r) := by
  have : IsZariskiLocalAtSource @Etale.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale.{u})
  refine IsZariskiLocalAtSource.of_openCover (Scheme.IsLocallyDirected.openCover (FF R r))
    (fun i => ?_)
  rw [Scheme.IsLocallyDirected.openCover_f (FF R r) i]
  exact etale_of R r i

theorem affine_of (i : WalkingSpan) : IsAffine ((FF R r).obj i) := by
  obtain rfl | rfl | rfl := span_cases i
  · simp only [span_zero]; infer_instance
  · simp only [span_left]; infer_instance
  · simp only [span_right]; infer_instance

theorem noeth [IsNoetherianRing R] : IsNoetherian (XX R r) := by
  have : ∀ i, IsAffine ((Scheme.IsLocallyDirected.openCover (FF R r)).X i) := by
    intro i
    rw [Scheme.IsLocallyDirected.openCover_X (FF R r) i]
    exact affine_of R r i
  have : Finite (Scheme.IsLocallyDirected.openCover (FF R r)).I₀ := by
    simp only [Scheme.IsLocallyDirected.openCover_I₀]
    exact inferInstanceAs (Finite (Option WalkingPair))
  rw [isNoetherian_iff_of_finite_affine_openCover
    (𝒰 := Scheme.IsLocallyDirected.openCover (FF R r))]
  have hloc : IsNoetherianRing (Localization.Away r) :=
    IsLocalization.isNoetherianRing (Submonoid.powers r) _ inferInstance
  intro i
  rw [Scheme.IsLocallyDirected.openCover_X (FF R r) i]
  obtain rfl | rfl | rfl := span_cases i
  · simp only [span_zero]
    exact isNoetherianRing_of_ringEquiv _
      (Scheme.ΓSpecIso (CommRingCat.of (Localization.Away r))).symm.commRingCatIsoToRingEquiv
  · simp only [span_left]
    exact isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  · simp only [span_right]
    exact isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv

theorem range_jj : Set.range (jj R r) = (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)) := by
  have := Scheme.Hom.opensRange_localizationAway r
  exact congrArg (fun U : (Spec R).Opens => (U : Set (Spec R))) this

theorem hw : jj R r ≫ colimit.ι (FF R r) WalkingSpan.left =
    jj R r ≫ colimit.ι (FF R r) WalkingSpan.right := by
  have a := colimit.w (FF R r) WalkingSpan.Hom.fst
  have b := colimit.w (FF R r) WalkingSpan.Hom.snd
  simp only [span_map_fst, span_map_snd] at a b
  exact a.trans b.symm

theorem not_sep [IsDomain R] (hr0 : r ≠ 0) (hru : ¬ IsUnit r) : ¬ (XX R r).IsSeparated := by
  intro hsep
  have hs : IsSeparated (terminal.from (XX R r)) := hsep.isSeparated_terminal_from
  have hdom : IsDominant (jj R r) := by
    constructor
    rw [DenseRange, range_jj]
    apply IsOpen.dense (PrimeSpectrum.basicOpen r).isOpen
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, by simpa [PrimeSpectrum.mem_basicOpen] using hr0⟩
  have heq := ext_of_isDominant_of_isSeparated (terminal.from (XX R r))
    (terminal.hom_ext _ _) (jj R r) (hw R r)
  obtain ⟨M, hM, hrM⟩ := Ideal.exists_le_maximal (Ideal.span {r})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hrM' : r ∈ M := hrM (Ideal.mem_span_singleton_self r)
  let p : Spec R := ⟨M, hM.isPrime⟩
  have hp : p ∉ Set.range (jj R r) := by
    rw [range_jj]
    intro h
    exact h hrM'
  have h1 := congrArg (fun φ : Spec R ⟶ XX R r => φ p) heq
  simp only at h1
  obtain ⟨k, fi, fj, x, hx1, hx2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (F := FF R r)
    (i := WalkingSpan.left) (j := WalkingSpan.right) (xi := p) (xj := p)).mp h1
  obtain rfl | rfl | rfl := span_cases k
  · have e : fi = WalkingSpan.Hom.fst := Subsingleton.elim _ _
    subst e
    apply hp
    refine ⟨x, ?_⟩
    exact hx1
  · change WidePushoutShape.Hom _ _ at fj
    cases fj
  · change WidePushoutShape.Hom _ _ at fi
    cases fi

end

end OMA.P_mo_302132

namespace OMA.P_mo_302132

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe w

theorem two_ne : (2 : ULift.{w} ℤ) ≠ 0 := by
  intro e
  have := congrArg ULift.down e
  norm_num at this

theorem two_nu : ¬ IsUnit (2 : ULift.{w} ℤ) := by
  intro e
  have := e.map (ULift.ringEquiv (R := ℤ))
  have h2 : (ULift.ringEquiv (R := ℤ)) 2 = 2 := map_ofNat _ 2
  rw [h2] at this
  rcases Int.isUnit_iff.mp this with h | h <;> omega

theorem disp (h : type_of% @OMA.S_mo_302132.main.{w}) : False := by
  have hdom : IsDomain (CommRingCat.of (ULift.{w} ℤ)) :=
    Function.Injective.isDomain (ULift.ringEquiv (R := ℤ)).toRingHom
      (ULift.ringEquiv (R := ℤ)).injective
  have hnoeth : IsNoetherianRing (CommRingCat.of (ULift.{w} ℤ)) :=
    isNoetherianRing_of_ringEquiv ℤ (ULift.ringEquiv (R := ℤ)).symm
  have hX : IsNoetherian (XX (CommRingCat.of (ULift.{w} ℤ)) 2) := noeth _ _
  have hQ := h hX inferInstance inferInstance (ff _ 2) (ff_etale _ 2)
  exact not_sep (CommRingCat.of (ULift.{w} ℤ)) 2 two_ne two_nu inferInstance

end OMA.P_mo_302132

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302132.main) := fun h => OMA.P_mo_302132.disp h
