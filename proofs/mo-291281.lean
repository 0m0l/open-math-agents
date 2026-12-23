import OMAStatements.S_mo_291281
import Mathlib
open IsLocalRing in
theorem OMA.solution : type_of% @OMA.S_mo_291281.main := by
  intro R _ _ _ p hp
  haveI : IsLocalRing (R ⧸ p) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective
  have hsurj : Function.Surjective (Ideal.Quotient.mk p) := Ideal.Quotient.mk_surjective
  have hmap : (maximalIdeal R).map (Ideal.Quotient.mk p) = maximalIdeal (R ⧸ p) :=
    map_maximalIdeal_of_surjective _ hsurj
  have hcm : ∀ I : Ideal R, (I.map (Ideal.Quotient.mk p)).comap (Ideal.Quotient.mk p) = I ⊔ p := by
    intro I
    rw [Ideal.comap_map_of_surjective _ hsurj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  have hpm : p ≤ maximalIdeal R := IsLocalRing.le_maximalIdeal hp.ne_top
  have hmax : maximalIdeal R = (maximalIdeal (R ⧸ p)).comap (Ideal.Quotient.mk p) := by
    rw [← hmap, hcm, sup_eq_left.2 hpm]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    have hprin : (maximalIdeal (R ⧸ p)).IsPrincipal := by
      refine ⟨⟨Ideal.Quotient.mk p x, ?_⟩⟩
      rw [← hmap, hx, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        Set.image_singleton]
    by_cases hF : IsField (R ⧸ p)
    · letI := hF.toField
      infer_instance
    · have key := (IsDiscreteValuationRing.TFAE (R ⧸ p) hF).out 4 3
      exact (key.1 hprin).1
  · intro hdim hic
    by_cases hF : IsField (R ⧸ p)
    · refine ⟨0, ?_⟩
      rw [hmax, (isField_iff_maximalIdeal_eq.1 hF), ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
      simp
    · have hne : maximalIdeal (R ⧸ p) ≠ ⊥ := isField_iff_maximalIdeal_eq.not.mp hF
      have hP : IsIntegrallyClosed (R ⧸ p) ∧ ∃! P : Ideal (R ⧸ p), P ≠ ⊥ ∧ P.IsPrime := by
        refine ⟨hic, ⟨maximalIdeal (R ⧸ p), ⟨hne, inferInstance⟩, ?_⟩⟩
        rintro P ⟨hP0, hPp⟩
        exact IsLocalRing.eq_maximalIdeal (hPp.isMaximal_of_ne_bot hP0)
      have key := (IsDiscreteValuationRing.TFAE (R ⧸ p) hF).out 3 4
      have hprin := key.1 hP
      obtain ⟨⟨y, hy⟩⟩ := hprin
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, ?_⟩
      have hspan : (Ideal.span {x}).map (Ideal.Quotient.mk p) =
          Ideal.span {Ideal.Quotient.mk p x} := by
        rw [Ideal.map_span, Set.image_singleton]
      rw [hmax, show maximalIdeal (R ⧸ p) = Ideal.span {Ideal.Quotient.mk p x} from hy, ← hspan,
        hcm, sup_comm]
