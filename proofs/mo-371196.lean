import OMAStatements.S_mo_371196
import Mathlib

-- Problem: mo-371196
-- Upstream: https://mathoverflow.net/questions/371196
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory AlgebraicGeometry

namespace OMA.Aux_mo_371196

universe u

lemma genericFiber {S : Scheme.{u}} (V : S.Opens) (x : S) (hx : x ∈ V) :
    GeometricallyConnected (V.ι.fiberToSpecResidueField x) := by
  have hi : IsIso (V.ι.fiberToSpecResidueField x) := by
    refine (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨?_, ⟨?_⟩⟩
    · change IsOpenImmersion (Limits.pullback.snd V.ι (S.fromSpecResidueField x))
      infer_instance
    · intro y
      change y ∈ Set.range (Limits.pullback.snd V.ι (S.fromSpecResidueField x))
      rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
      change S.fromSpecResidueField x y ∈ V
      rwa [Scheme.fromSpecResidueField_apply]
  constructor
  intro K inst y Z fst snd h
  have := h.isIso_snd_of_isIso
  exact snd.homeomorph.connectedSpace_iff.mpr inferInstance

lemma emptyFiber {S : Scheme.{u}} (V : S.Opens) (s : S) (hs : s ∉ V) :
    IsProper (V.ι.fiberToSpecResidueField s) := by
  let f := V.ι.fiberToSpecResidueField s
  have ho : IsOpenImmersion f := by
    change IsOpenImmersion (Limits.pullback.snd V.ι (S.fromSpecResidueField s))
    infer_instance
  have he : Set.range f = ∅ := by
    change Set.range (Limits.pullback.snd V.ι (S.fromSpecResidueField s)) = ∅
    rw [IsOpenImmersion.range_pullbackSnd, Scheme.Opens.opensRange_ι]
    ext y
    change S.fromSpecResidueField s y ∈ V ↔ False
    simp [hs]
  have hc : IsClosedImmersion f := by
    refine (isClosedImmersion_iff f).mpr ⟨inferInstance, f.isOpenEmbedding.isEmbedding, ?_⟩
    rw [he]
    exact isClosed_empty
  change IsProper f
  infer_instance

lemma failure {S : Scheme.{u}} [IrreducibleSpace S] (V U : S.Opens)
    (s : S) (hs : s ∉ V) (hu : s ∈ U) (hv : (V : Set S).Nonempty) :
    ¬ IsProper (V.ι ∣_ U) := by
  intro hp
  let W := (Set.range (V.ι ∣_ U))ᶜ
  have hw : IsOpen W := (V.ι ∣_ U).isClosedMap.isClosed_range.isOpen_compl
  have hn : (U.ι '' W).Nonempty := by
    refine ⟨s, ⟨s, hu⟩, ?_, rfl⟩
    rintro ⟨x, hx⟩
    apply hs
    have e := morphismRestrict_base_coe V.ι U x
    rw [hx] at e
    change s = x.1.1 at e
    rw [e]
    exact x.1.2
  obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := nonempty_preirreducible_inter
    (U.ι.isOpenEmbedding.isOpenMap W hw) V.2 hn hv
  apply hx
  refine ⟨⟨⟨x.1, h⟩, x.2⟩, Subtype.ext ?_⟩
  exact morphismRestrict_base_coe V.ι U _

lemma exampleScheme : ∃ (S : Scheme.{u}) (_ : IsLocallyNoetherian S)
    (_ : IrreducibleSpace S) (V : S.Opens) (s : S), s ∉ V ∧ (V : Set S).Nonempty := by
  let R := ULift.{u} ℤ
  have : IsDomain R := MulEquiv.isDomain ℤ ULift.ringEquiv.toMulEquiv
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have hn : ¬ IsField R := fun h => Int.not_isField (ULift.ringEquiv.symm.isField h)
  obtain ⟨M, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal R) bot_ne_top
  let s : PrimeSpectrum R := ⟨M, hm.isPrime⟩
  let V : TopologicalSpace.Opens (PrimeSpectrum R) :=
    ⟨{s}ᶜ, ((PrimeSpectrum.isClosed_singleton_iff_isMaximal s).mpr hm).isOpen_compl⟩
  refine ⟨Spec (.of R), inferInstance, inferInstance, V, s, ?_, ?_⟩
  · exact fun h => h rfl
  · refine ⟨⟨⊥, Ideal.isPrime_bot⟩, ?_⟩
    intro he
    exact Ring.ne_bot_of_isMaximal_of_not_isField hm hn
      (congrArg PrimeSpectrum.asIdeal (show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) = s from he)).symm

end OMA.Aux_mo_371196

open OMA.Aux_mo_371196

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371196.main) := by
  intro h
  obtain ⟨S, hS, hi, V, s, hs, hv⟩ := exampleScheme
  have hg : ∀ η : S, η ∈ genericPoints S →
      GeometricallyConnected (V.ι.fiberToSpecResidueField η) := by
    intro η hη
    rw [genericPoints_eq_singleton, Set.mem_singleton_iff] at hη
    subst η
    apply genericFiber
    apply ((genericPoint_spec S).mem_open_set_iff V.2).mpr
    rw [Set.univ_inter]
    exact hv
  obtain ⟨U, hu, hp⟩ := h _ S V.ι s hS inferInstance inferInstance inferInstance
    inferInstance hg (emptyFiber V s hs)
  exact failure V U s hs hu hv hp
