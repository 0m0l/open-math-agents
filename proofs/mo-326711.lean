import OMAStatements.S_mo_326711
import Mathlib

open OMA.S_mo_326711

private lemma same {G ι : Type*} [Group G] (H : ι → Subgroup G) (x : ι → G) (a b : G) :
    a • tuplePoint H x = b • tuplePoint H x ↔ a⁻¹ * b ∈ commonStabilizer H x := by
  rw [funext_iff]
  change (∀ i, (QuotientGroup.mk (a * x i) : G ⧸ H i) = QuotientGroup.mk (b * x i)) ↔ _
  simp [QuotientGroup.eq, commonStabilizer, MulAut.conj_symm_apply, mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_326711.main := by
  constructor
  · intro G _ _ _ ι H x
    let F (a : G) : MulAction.orbit G (tuplePoint H x) := ⟨a • tuplePoint H x, ⟨a,rfl⟩⟩
    let f : G ⧸ commonStabilizer H x → MulAction.orbit G (tuplePoint H x) := Quotient.lift F (fun a b h => Subtype.ext ((same H x a b).2 (QuotientGroup.leftRel_apply.mp h)))
    have hf : Function.Bijective f := by
      constructor
      · intro u v
        induction u using QuotientGroup.induction_on with | H a =>
          induction v using QuotientGroup.induction_on with | H b =>
            intro h
            exact QuotientGroup.eq.mpr ((same H x a b).1 (congrArg Subtype.val h))
      · rintro ⟨y, a, rfl⟩
        exact ⟨QuotientGroup.mk a,rfl⟩
    refine ⟨Equiv.ofBijective f hf, ?_, fun _ _ => rfl, ?_⟩
    · apply (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
      change Continuous F
      apply Continuous.subtype_mk
      apply continuous_pi
      intro i
      exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)
    · intro g z
      induction z using QuotientGroup.induction_on with | H a => exact mul_smul g a _
  · intro G _ H K
    constructor
    · intro hall g
      obtain ⟨a, ha⟩ := hall (QuotientGroup.mk 1, QuotientGroup.mk g)
      have h₁ := congrArg Prod.fst ha
      have h₂ := congrArg Prod.snd ha
      change (QuotientGroup.mk (a * 1) : G ⧸ H) = QuotientGroup.mk 1 at h₁
      change (QuotientGroup.mk (a * 1) : G ⧸ K) = QuotientGroup.mk g at h₂
      simp [QuotientGroup.eq] at h₁ h₂
      exact ⟨a, h₁, a⁻¹ * g, h₂, by simp⟩
    · rintro hall ⟨u,v⟩
      induction u using QuotientGroup.induction_on with | H a =>
        induction v using QuotientGroup.induction_on with | H b =>
          obtain ⟨h, hh, k, hk, he⟩ := hall (a⁻¹ * b)
          refine ⟨a*h, Prod.ext ?_ ?_⟩
          · change (QuotientGroup.mk (a*h*1) : G ⧸ H) = QuotientGroup.mk a
            simpa [QuotientGroup.eq, mul_assoc] using hh
          · change (QuotientGroup.mk (a*h*1) : G ⧸ K) = QuotientGroup.mk b
            simpa [QuotientGroup.eq, mul_assoc, ← he] using (show h⁻¹ * (a⁻¹ * b) ∈ K by simpa [← he] using hk)
