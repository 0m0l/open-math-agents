import OMAStatements.S_mo_265995

namespace OMA.Sol_mo_265995

open OMA.S_mo_265995

private lemma add_zero (H : HyperellipticG2) (a : H.Pic) : H.add a H.zero = a := by
  rw [H.add_comm, H.zero_add]

private lemma neg_add (H : HyperellipticG2) (a : H.Pic) : H.add (H.neg a) a = H.zero := by
  rw [H.add_comm, H.add_neg]

private lemma add_four (H : HyperellipticG2) (a b c d : H.Pic) :
    H.add (H.add a b) (H.add c d) = H.add (H.add a c) (H.add b d) := by
  simp only [H.add_assoc]
  rw [← H.add_assoc b c d, H.add_comm b c, H.add_assoc c b d]

private lemma add_left_cancel (H : HyperellipticG2) {a b c : H.Pic}
    (h : H.add a b = H.add a c) : b = c := by
  have h' := congrArg (H.add (H.neg a)) h
  simpa only [← H.add_assoc, neg_add, H.zero_add] using h'

private lemma add_right_cancel (H : HyperellipticG2) {a b c : H.Pic}
    (h : H.add a c = H.add b c) : a = b := by
  rw [H.add_comm a c, H.add_comm b c] at h
  exact add_left_cancel H h

private lemma neg_neg (H : HyperellipticG2) (a : H.Pic) : H.neg (H.neg a) = a := by
  apply add_left_cancel H (a := H.neg a)
  rw [H.add_neg, neg_add]

private lemma neg_add_distrib (H : HyperellipticG2) (a b : H.Pic) :
    H.neg (H.add a b) = H.add (H.neg a) (H.neg b) := by
  apply add_left_cancel H (a := H.add a b)
  rw [H.add_neg, add_four H, H.add_neg a, H.add_neg b, H.zero_add]

private lemma iota_deg (H : HyperellipticG2) (P : H.Pt) : H.deg (iota H P) = 0 := by
  simp [iota, H.deg_add, H.deg_neg, H.deg_cls]

private lemma iota_infty (H : HyperellipticG2) : iota H H.infty = H.zero :=
  H.add_neg (H.cls H.infty)

private lemma iota_inj (H : HyperellipticG2) {P₁ P₂ : H.Pt} (h : iota H P₁ = iota H P₂) :
    P₁ = P₂ :=
  H.cls_inj P₁ P₂ (add_right_cancel H h)

private lemma neg_iota (H : HyperellipticG2) (P : H.Pt) :
    H.neg (iota H P) = iota H (H.τ P) := by
  apply add_left_cancel H (a := iota H P)
  rw [H.add_neg]
  unfold iota
  rw [add_four H, H.hyper_rel P, add_four H, H.add_neg, H.zero_add]

private lemma inTheta_iff_neg (H : HyperellipticG2) (x : H.Pic) :
    InTheta H x ↔ InTheta H (H.neg x) := by
  constructor
  · rintro ⟨R, rfl⟩
    exact ⟨H.τ R, neg_iota H R⟩
  · rintro ⟨R, hR⟩
    refine ⟨H.τ R, ?_⟩
    have h := congrArg H.neg hR
    rw [neg_neg, neg_iota] at h
    exact h

private lemma shift_add_canonical (H : HyperellipticG2) (A B : H.Pt) :
    H.add (deg2Shift H A B) (canonicalClass H) = H.add (H.cls A) (H.cls B) := by
  unfold deg2Shift iota canonicalClass
  rw [add_four H (H.cls A) (H.neg (H.cls H.infty)) (H.cls B), H.add_assoc]
  rw [add_four H (H.neg (H.cls H.infty)) (H.neg (H.cls H.infty)) (H.cls H.infty),
    neg_add, H.zero_add, add_zero]

private lemma neg_shift (H : HyperellipticG2) (A B : H.Pt) :
    H.neg (deg2Shift H A B) = deg2Shift H (H.τ A) (H.τ B) := by
  simp only [deg2Shift, neg_add_distrib, neg_iota]

private lemma inTranslateTheta_deg2Shift (H : HyperellipticG2) (Q₁ Q₂ : H.Pt)
    (hQ : Q₁ ≠ H.τ Q₂) (P : H.Pt) :
    InTranslateTheta H (deg2Shift H Q₁ Q₂) (iota H P) ↔ P = Q₁ ∨ P = Q₂ := by
  constructor
  · rintro ⟨R, hR⟩
    have h : deg2Shift H P (H.τ R) = deg2Shift H Q₁ Q₂ := by
      apply add_right_cancel H (c := iota H R)
      unfold deg2Shift at ⊢ hR
      rw [← neg_iota, H.add_assoc, neg_add, add_zero,
        H.add_comm (H.add (iota H Q₁) (iota H Q₂))]
      exact hR
    have h' := congrArg (fun z => H.add z (canonicalClass H)) h
    simp only [shift_add_canonical] at h'
    rcases H.deg2_unique P (H.τ R) Q₁ Q₂ hQ h' with ⟨hP, _⟩ | ⟨hP, _⟩
    · exact Or.inl hP
    · exact Or.inr hP
  · rintro (h | h)
    · subst P
      refine ⟨H.τ Q₂, ?_⟩
      unfold deg2Shift
      rw [← neg_iota, H.add_comm (iota H Q₁) (iota H Q₂), ← H.add_assoc,
        neg_add, H.zero_add]
    · subst P
      refine ⟨H.τ Q₁, ?_⟩
      unfold deg2Shift
      rw [← neg_iota, ← H.add_assoc, neg_add, H.zero_add]

private lemma inTranslateTheta_iota (H : HyperellipticG2) (Q P : H.Pt)
    (hQ : Q ≠ H.infty) :
    InTranslateTheta H (iota H Q) (iota H P) ↔ P = Q ∨ P = H.infty := by
  have h : Q ≠ H.τ H.infty := by simpa only [H.τ_infty] using hQ
  simpa only [deg2Shift, iota_infty, add_zero] using
    inTranslateTheta_deg2Shift H Q H.infty h P

private lemma part1_proof : Part1 := by
  intro H
  exact ⟨iota_deg H, iota_infty H, fun _ _ h => iota_inj H h,
    neg_iota H, inTheta_iff_neg H⟩

private lemma part2_proof : Part2 := by
  intro H Q₁ Q₂ hQ
  refine ⟨?_, ?_, neg_shift H Q₁ Q₂, inTranslateTheta_deg2Shift H Q₁ Q₂ hQ, ?_, ?_⟩
  · simp [deg2Shift, H.deg_add, iota_deg]
  · intro ha
    have h : iota H Q₁ = H.neg (iota H Q₂) := by
      apply add_right_cancel H (c := iota H Q₂)
      rw [neg_add]
      exact ha
    rw [neg_iota] at h
    exact hQ (iota_inj H h)
  · rw [neg_shift]
    have hτ : H.τ Q₁ ≠ H.τ (H.τ Q₂) := by
      intro h
      apply hQ
      simpa only [H.τ_invol] using congrArg H.τ h
    exact inTranslateTheta_deg2Shift H (H.τ Q₁) (H.τ Q₂) hτ
  · intro Q hQinfty
    have hτ : H.τ Q ≠ H.infty := by
      intro h
      apply hQinfty
      simpa only [H.τ_invol, H.τ_infty] using congrArg H.τ h
    refine ⟨fun P => inTranslateTheta_iota H Q P hQinfty, ?_⟩
    rw [neg_iota]
    exact fun P => inTranslateTheta_iota H (H.τ Q) P hτ

private lemma pull_deg (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) :
    H.deg (pullTranslateClass H Q₁ Q₂) = 2 := by
  simp [pullTranslateClass, H.deg_add, H.deg_cls]

private lemma canonical_deg (H : HyperellipticG2) : H.deg (canonicalClass H) = 2 :=
  pull_deg H H.infty H.infty

private lemma pullTranslate_sum (H : HyperellipticG2) (Q₁ Q₂ : H.Pt) :
    H.add (pullTranslateClass H Q₁ Q₂) (pullTranslateClass H (H.τ Q₁) (H.τ Q₂)) =
      H.add (canonicalClass H) (canonicalClass H) := by
  unfold pullTranslateClass canonicalClass
  rw [add_four H, H.hyper_rel Q₁, H.hyper_rel Q₂]

private lemma part3_proof : Part3 := by
  intro H Q₁ Q₂
  refine ⟨pull_deg H Q₁ Q₂, pull_deg H (H.τ Q₁) (H.τ Q₂),
    pullTranslate_sum H Q₁ Q₂, ?_⟩
  intro D hD
  rw [pullTranslate_sum] at hD
  have hdeg := congrArg H.deg hD
  simp only [H.deg_add, canonical_deg] at hdeg
  refine ⟨by omega, ?_⟩
  rw [add_four H, ← neg_add_distrib, hD, H.add_neg]

private lemma part4_proof : Part4 := by
  refine ⟨?_, ?_, ?_⟩
  · intro kJDotTheta thetaSq hAdjunction hTrivial
    omega
  · intro H
    exact ⟨canonical_deg H, fun Q₁ Q₂ => (pullTranslate_sum H Q₁ Q₂).symm⟩
  · intro degD ellD ellKsubD hRiemannRoch hDegree
    constructor <;> intro h <;> omega

end OMA.Sol_mo_265995

theorem OMA.solution : type_of% @OMA.S_mo_265995.main :=
  ⟨OMA.Sol_mo_265995.part1_proof, OMA.Sol_mo_265995.part2_proof,
    OMA.Sol_mo_265995.part3_proof, OMA.Sol_mo_265995.part4_proof⟩
