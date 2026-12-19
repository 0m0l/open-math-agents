import OMAStatements.S_mo_329902

/-!
Reduction following the localization argument credited to @bigdegenenergy.

In a PID the ideal cutting out the complement has one generator, so the open is itself
basic (H1). For the remaining case, work in the fraction field. H2 gives a single
localization equal to the intersection of the localizations for a finite basic-open
cover. H3 identifies this intersection with the image of the section ring, compatibly
with restriction. Divisibility gives the inclusion into the resulting basic open, and
compatibility of the embeddings turns equality of images into surjectivity.
-/

namespace OMA.R_mo_329902_R1

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

/-- Principal ideal domains: every open is a principal open. -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (U : Opens (PrimeSpectrum R)), ∃ f : R, U = PrimeSpectrum.basicOpen f

/-- Finite intersections of principal localizations in the fraction field of a UFD.
The common denominator parameter can be taken to be a gcd of the cover parameters. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (t : Finset R), t.Nonempty → (∀ g ∈ t, g ≠ 0) →
    ∃ f : R, f ≠ 0 ∧ (∀ g ∈ t, f ∣ g) ∧
      ∀ x : FractionRing R,
        (∀ g ∈ t, ∃ (a : R) (n : ℕ),
          x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a) ↔
        ∃ (a : R) (n : ℕ),
          x * (algebraMap R (FractionRing R) f) ^ n = algebraMap R (FractionRing R) a

/-- Sections on nonempty opens embed compatibly in the fraction field. On a finite
basic-open cover, membership in the image is tested by clearing a denominator on each
member of the cover. -/
def H3 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R],
    ∃ e : ∀ (U : Opens (PrimeSpectrum.Top R)), U ≠ ⊥ →
        ((Spec.structureSheaf R).1.obj (op U)) →+* FractionRing R,
      (∀ U hU, Function.Injective (e U hU)) ∧
      (∀ (U V : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (hV : V ≠ ⊥) (h : U ≤ V)
        (s : ((Spec.structureSheaf R).1.obj (op V))),
        e U hU (((Spec.structureSheaf R).1.map (homOfLE h).op) s) = e V hV s) ∧
      (∀ (U : Opens (PrimeSpectrum.Top R)) (hU : U ≠ ⊥) (t : Finset R),
        (∀ g ∈ t, g ≠ 0) →
        (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (U : Set (PrimeSpectrum.Top R)) →
        ∀ x : FractionRing R, x ∈ Set.range (e U hU) ↔
          ∀ g ∈ t, ∃ (a : R) (n : ℕ),
            x * (algebraMap R (FractionRing R) g) ^ n = algebraMap R (FractionRing R) a)

/-- The proved PID special case. -/
theorem pid_case : H1 := by
  intro R _ _ _ U
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal
    (U : Set (PrimeSpectrum R))ᶜ).mp U.isOpen.isClosed_compl
  let f : R := Submodule.IsPrincipal.generator I
  have hf : Ideal.span ({f} : Set R) = I := Ideal.span_singleton_generator I
  refine ⟨f, SetLike.coe_injective ?_⟩
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, ← PrimeSpectrum.zeroLocus_span, hf, ← hI,
    compl_compl]

private theorem basic_restriction {R : Type} [CommRing R]
    {U : Opens (PrimeSpectrum.Top R)} {f : R} (h : U = PrimeSpectrum.basicOpen f) :
    ∃ hle : U ≤ PrimeSpectrum.basicOpen f,
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE hle).op) := by
  subst U
  refine ⟨le_rfl, ?_⟩
  let V : Opens (PrimeSpectrum.Top R) := PrimeSpectrum.basicOpen f
  let F : (Opens (PrimeSpectrum.Top R))ᵒᵖ ⥤ CommRingCat := (Spec.structureSheaf R).presheaf
  change Function.Surjective (F.map (homOfLE (le_refl V)).op)
  have he : (homOfLE (le_refl V)).op = 𝟙 (op V) := Subsingleton.elim _ _
  rw [he, F.map_id]
  intro x
  exact ⟨x, rfl⟩

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_329902.main := by
  intro h1 h2 h3 R _ _ _ _ U
  classical
  suffices hE : ∃ (f : R) (h : U ≤ PrimeSpectrum.basicOpen f),
      Function.Surjective ((Spec.structureSheaf R).1.map (homOfLE h).op) by
    refine ⟨?_, hE⟩
    obtain ⟨f, h, hs⟩ := hE
    let S : Type := (Spec.structureSheaf R).presheaf.obj (op (PrimeSpectrum.basicOpen f))
    letI : Algebra R S := StructureSheaf.openAlgebra R (op (PrimeSpectrum.basicOpen f))
    haveI : IsLocalization.Away f S := StructureSheaf.IsLocalization.to_basicOpen R f
    haveI : IsNoetherianRing S :=
      IsLocalization.isNoetherianRing (Submonoid.powers f) S inferInstance
    exact isNoetherianRing_of_surjective S _
      ((Spec.structureSheaf R).1.map (homOfLE h).op).hom hs
  by_cases hpid : IsPrincipalIdealRing R
  · letI := hpid
    obtain ⟨f, hf⟩ := h1 R U
    exact ⟨f, basic_restriction hf⟩
  by_cases hU : U = ⊥
  · exact ⟨0, basic_restriction (hU.trans PrimeSpectrum.basicOpen_zero.symm)⟩
  let W : Opens (PrimeSpectrum R) := U
  obtain ⟨t₀, ht₀⟩ := PrimeSpectrum.isCompact_isOpen_iff.mp
    ⟨NoetherianSpace.isCompact (W : Set (PrimeSpectrum R)), W.isOpen⟩
  let t := t₀.erase 0
  have ht : (PrimeSpectrum.zeroLocus (t : Set R))ᶜ = (W : Set (PrimeSpectrum R)) := by
    simpa only [t, Finset.coe_erase, PrimeSpectrum.zeroLocus_sdiff_singleton_zero] using ht₀
  have ht0 : ∀ g ∈ t, g ≠ 0 := fun _ hg => (Finset.mem_erase.mp hg).1
  have htn : t.Nonempty := by
    by_contra hn
    have hte : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hU
    change W = (⊥ : Opens (PrimeSpectrum R))
    apply SetLike.coe_injective
    simpa only [hte, Finset.coe_empty, PrimeSpectrum.zeroLocus_empty, Set.compl_univ,
      Opens.coe_bot] using ht.symm
  obtain ⟨f, hf, hdiv, hfrac⟩ := h2 R t htn ht0
  have hW : W ≤ PrimeSpectrum.basicOpen f := by
    intro p hp
    have hv : p ∈ (PrimeSpectrum.zeroLocus (t : Set R))ᶜ := by
      rw [ht]
      exact hp
    rw [Set.mem_compl_iff, PrimeSpectrum.mem_zeroLocus] at hv
    change ¬ (∀ g ∈ (t : Set R), g ∈ p.asIdeal) at hv
    push_neg at hv
    obtain ⟨g, hg, hgp⟩ := hv
    obtain ⟨a, ha⟩ := hdiv g (Finset.mem_coe.mp hg)
    apply PrimeSpectrum.basicOpen_mul_le_left f a
    rw [← ha]
    exact (PrimeSpectrum.mem_basicOpen g p).mpr hgp
  have h : U ≤ PrimeSpectrum.basicOpen f := hW
  have hV : PrimeSpectrum.basicOpen f ≠ ⊥ := by
    intro he
    exact hU (le_bot_iff.mp (h.trans he.le))
  obtain ⟨e, he_inj, he_res, he_range⟩ := h3 R
  refine ⟨f, h, ?_⟩
  intro s
  have hs : e U hU s ∈ Set.range (e U hU) := ⟨s, rfl⟩
  have hd := (hfrac _).mp ((he_range U hU t ht0 ht _).mp hs)
  have hf₁ : ∀ g ∈ ({f} : Finset R), g ≠ 0 := by simpa only [Finset.mem_singleton, forall_eq] using hf
  have hf₂ : (PrimeSpectrum.zeroLocus (({f} : Finset R) : Set R))ᶜ =
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) := by
    simpa only [Finset.coe_singleton] using (PrimeSpectrum.basicOpen_eq_zeroLocus_compl f).symm
  have hv : e U hU s ∈ Set.range (e (PrimeSpectrum.basicOpen f) hV) := by
    apply (he_range _ hV {f} hf₁ hf₂ _).mpr
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    exact hd
  obtain ⟨s', hs'⟩ := hv
  refine ⟨s', he_inj U hU ?_⟩
  exact (he_res U _ hU hV h s').trans hs'

end OMA.R_mo_329902_R1
