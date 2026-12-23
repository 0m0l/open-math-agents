import OMAStatements.S_mo_214931
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Proof of MathOverflow 214931

We prove the Seifert–van Kampen universal property of HNN-extensions, construct the
van der Waerden action on HNN normal forms to prove the Higman–Neumann–Neumann embedding
theorem and Britton's non-cancellation lemma, and establish the Stallings splitting
epimorphism onto `Multiplicative ℤ` and the two-ended isomorphism
`HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ`.
-/

namespace OMA.P_mo_214931

open OMA.S_mo_214931

section UniversalProperty

private def zpowHom {K : Type*} [Group K] (t : K) : Multiplicative ℤ →* K where
  toFun z := t ^ Multiplicative.toAdd z
  map_one' := by simp
  map_mul' a b := by simp [zpow_add]

private lemma hnn_conj_rel {G H : Type*} [Group G] [Group H] (α β : H →* G) (h : H) :
    hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h) := by
  apply eq_of_mul_inv_eq_one
  change QuotientGroup.mk
    (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) *
      Monoid.Coprod.inl (α h) *
      (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))⁻¹ *
      (Monoid.Coprod.inl (β h))⁻¹) = (1 : HNNExt α β)
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure ⟨h, rfl⟩)

private def hnnLift {G H K : Type*} [Group G] [Group H] [Group K]
    (α β : H →* G) (f : G →* K) (t : K)
    (hrel : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    HNNExt α β →* K :=
  QuotientGroup.lift (hnnRel α β) (Monoid.Coprod.lift f (zpowHom t)) (by
    intro x hx
    have hle : hnnRel α β ≤ (Monoid.Coprod.lift f (zpowHom t)).ker := by
      refine Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr fun h => ?_)
      change _ ∈ (Monoid.Coprod.lift f (zpowHom t)).ker
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
        Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inl,
        Monoid.Coprod.lift_apply_inr]
      have hz : zpowHom t (Multiplicative.ofAdd (1 : ℤ)) = t := by simp [zpowHom]
      rw [hz, hrel h, mul_inv_cancel]
    exact hle hx)

private lemma hnnLift_stable {G H K : Type*} [Group G] [Group H] [Group K]
    (α β : H →* G) (f : G →* K) (t : K)
    (hrel : ∀ h : H, t * f (α h) * t⁻¹ = f (β h)) :
    hnnLift α β f t hrel (hnnStable α β) = t := by
  change zpowHom t (Multiplicative.ofAdd (1 : ℤ)) = t
  simp [zpowHom]

private lemma hnn_hom_ext {G H K : Type*} [Group G] [Group H] [Group K]
    (α β : H →* G) {Φ Ψ : HNNExt α β →* K}
    (hG : Φ.comp (hnnInl α β) = Ψ.comp (hnnInl α β))
    (hT : Φ (hnnStable α β) = Ψ (hnnStable α β)) :
    Φ = Ψ := by
  apply MonoidHom.ext
  intro x
  refine QuotientGroup.induction_on x fun z => ?_
  induction z using Monoid.Coprod.induction_on with
  | inl g =>
    exact congrArg (fun φ : G →* K => φ g) hG
  | inr m =>
    have hm : m = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd m) := by
      apply Multiplicative.toAdd.injective
      simp
    have hq : (QuotientGroup.mk (Monoid.Coprod.inr m) : HNNExt α β) =
        (hnnStable α β) ^ (Multiplicative.toAdd m) := by
      conv_lhs => rw [hm]
      change (QuotientGroup.mk' (hnnRel α β)).comp Monoid.Coprod.inr
        ((Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd m)) = _
      rw [map_zpow]
      rfl
    rw [hq, map_zpow, map_zpow, hT]
  | mul z₁ z₂ ih₁ ih₂ =>
    change Φ (QuotientGroup.mk z₁ * QuotientGroup.mk z₂) =
      Ψ (QuotientGroup.mk z₁ * QuotientGroup.mk z₂)
    rw [map_mul, map_mul, ih₁, ih₂]

private lemma hnn_universal (G H : Type) [Group G] [Group H] (α β : H →* G) :
    (∀ h : H, hnnStable α β * hnnInl α β (α h) * (hnnStable α β)⁻¹ = hnnInl α β (β h)) ∧
    (∀ (K : Type) [Group K] (f : G →* K) (t : K),
      (∀ h : H, t * f (α h) * t⁻¹ = f (β h)) →
      ∃! Φ : HNNExt α β →* K,
        Φ.comp (hnnInl α β) = f ∧ Φ (hnnStable α β) = t) := by
  refine ⟨hnn_conj_rel α β, ?_⟩
  intro K _ f t hrel
  refine ⟨hnnLift α β f t hrel, ⟨by ext g; rfl, hnnLift_stable α β f t hrel⟩, ?_⟩
  rintro Ψ ⟨hΨG, hΨT⟩
  exact hnn_hom_ext α β (hΨG.trans (by ext g; rfl)) (hΨT.trans (hnnLift_stable α β f t hrel).symm)

end UniversalProperty

section RightTransversal

private def rightCosetSetoid {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) : Setoid Γ where
  r x y := x * y⁻¹ ∈ ι.range
  iseqv :=
    { refl := fun x => by simp
      symm := fun {x y} h => by
        have h' := ι.range.inv_mem h
        simpa [mul_inv_rev] using h'
      trans := fun {x y z} hxy hyz => by
        have h := ι.range.mul_mem hxy hyz
        simpa [mul_assoc] using h }

private noncomputable def rightRep {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) : Γ := by
  classical
  exact if x ∈ ι.range then 1 else Quotient.out (Quotient.mk (rightCosetSetoid ι) x)

private lemma rightRep_eq_one_iff {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    rightRep ι x = 1 ↔ x ∈ ι.range := by
  classical
  unfold rightRep
  split_ifs with hx
  · exact ⟨fun _ => hx, fun _ => rfl⟩
  · constructor
    · intro h1
      have hrel : (rightCosetSetoid ι).r (Quotient.out (Quotient.mk (rightCosetSetoid ι) x)) x :=
        Quotient.exact (Quotient.out_eq _)
      change Quotient.out (Quotient.mk (rightCosetSetoid ι) x) * x⁻¹ ∈ ι.range at hrel
      rw [h1, one_mul] at hrel
      exact (inv_inv x) ▸ ι.range.inv_mem hrel
    · intro h
      exact False.elim (hx h)

private lemma rightRep_mul_inv_mem {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    x * (rightRep ι x)⁻¹ ∈ ι.range := by
  classical
  unfold rightRep
  split_ifs with hx
  · simpa using hx
  · exact (rightCosetSetoid ι).symm (Quotient.exact (Quotient.out_eq _))

private lemma rightRep_mul_left {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (c : C) (x : Γ) :
    rightRep ι (ι c * x) = rightRep ι x := by
  classical
  have hmem : ι c * x ∈ ι.range ↔ x ∈ ι.range :=
    ⟨fun h => by simpa using ι.range.mul_mem (ι.range.inv_mem ⟨c, rfl⟩) h,
     fun h => ι.range.mul_mem ⟨c, rfl⟩ h⟩
  have hq : Quotient.mk (rightCosetSetoid ι) (ι c * x) = Quotient.mk (rightCosetSetoid ι) x := by
    apply Quotient.sound
    change (ι c * x) * x⁻¹ ∈ ι.range
    simp [mul_assoc]
  unfold rightRep
  simp only [hmem, hq]

private lemma rightRep_idem {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    rightRep ι (rightRep ι x) = rightRep ι x := by
  rcases rightRep_mul_inv_mem ι x with ⟨c, hc⟩
  have hx : x = ι c * rightRep ι x := eq_mul_of_mul_inv_eq hc.symm
  conv_rhs => rw [hx]
  exact (rightRep_mul_left ι c (rightRep ι x)).symm

private noncomputable def rightQuot {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) : C :=
  (rightRep_mul_inv_mem ι x).choose

private lemma rightQuot_mul_rightRep {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ) (x : Γ) :
    ι (rightQuot ι x) * rightRep ι x = x := by
  unfold rightQuot
  rw [(rightRep_mul_inv_mem ι x).choose_spec, inv_mul_cancel_right]

private lemma rightQuot_mul_left {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ)
    (hι : Function.Injective ι) (c : C) (x : Γ) :
    rightQuot ι (ι c * x) = c * rightQuot ι x := by
  apply hι
  apply mul_right_cancel (b := rightRep ι x)
  calc ι (rightQuot ι (ι c * x)) * rightRep ι x
      = ι (rightQuot ι (ι c * x)) * rightRep ι (ι c * x) := by rw [rightRep_mul_left]
    _ = ι c * x := rightQuot_mul_rightRep ι (ι c * x)
    _ = ι c * (ι (rightQuot ι x) * rightRep ι x) := by rw [rightQuot_mul_rightRep]
    _ = ι (c * rightQuot ι x) * rightRep ι x := by rw [map_mul, mul_assoc]

private lemma rightQuot_of_eq_mul {Γ C : Type*} [Group Γ] [Group C] (ι : C →* Γ)
    (hι : Function.Injective ι) {x : Γ} {c : C} (hx : x = ι c) :
    rightQuot ι x = c := by
  have hr : rightRep ι x = 1 := (rightRep_eq_one_iff ι x).mpr ⟨c, hx.symm⟩
  apply hι
  have h := rightQuot_mul_rightRep ι x
  rw [hr, mul_one] at h
  exact h.trans hx

end RightTransversal

section VanDerWaerdenHNN

private def IsHNNNormal {G H : Type*} [Group G] [Group H]
    (α β : H →* G) : List (Bool × G) → Prop
  | [] => True
  | [(true, g)] => rightRep α g = g
  | [(false, g)] => rightRep β g = g
  | (true, g) :: (false, g') :: rest =>
      g ≠ 1 ∧ rightRep α g = g ∧ IsHNNNormal α β ((false, g') :: rest)
  | (false, g) :: (true, g') :: rest =>
      g ≠ 1 ∧ rightRep β g = g ∧ IsHNNNormal α β ((true, g') :: rest)
  | (true, g) :: (true, g') :: rest =>
      rightRep α g = g ∧ IsHNNNormal α β ((true, g') :: rest)
  | (false, g) :: (false, g') :: rest =>
      rightRep β g = g ∧ IsHNNNormal α β ((false, g') :: rest)

private lemma isHNNNormal_tail {G H : Type*} [Group G] [Group H]
    {α β : H →* G} {a : Bool × G} {t : List (Bool × G)}
    (h : IsHNNNormal α β (a :: t)) : IsHNNNormal α β t := by
  rcases a with ⟨ε, g⟩
  cases t with
  | nil => trivial
  | cons b rest =>
    rcases b with ⟨ε', g'⟩
    cases ε <;> cases ε' <;> first | exact h.2.2 | exact h.2

private def actGFun {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (g : G)
    (p : {p : G × List (Bool × G) // IsHNNNormal α β p.2}) :
    {p : G × List (Bool × G) // IsHNNNormal α β p.2} :=
  ⟨(g * p.1.1, p.1.2), p.2⟩

private def actG {G H : Type*} [Group G] [Group H] (α β : H →* G) :
    G →* Equiv.Perm {p : G × List (Bool × G) // IsHNNNormal α β p.2} where
  toFun g :=
    { toFun := actGFun α β g
      invFun := actGFun α β g⁻¹
      left_inv := fun ⟨⟨g₀, w⟩, hw⟩ => by apply Subtype.ext; simp [actGFun]
      right_inv := fun ⟨⟨g₀, w⟩, hw⟩ => by apply Subtype.ext; simp [actGFun] }
  map_one' := Equiv.ext fun ⟨⟨g₀, w⟩, hw⟩ => by apply Subtype.ext; simp [actGFun]
  map_mul' g₁ g₂ := Equiv.ext fun ⟨⟨g₀, w⟩, hw⟩ => by apply Subtype.ext; simp [actGFun, mul_assoc]

private noncomputable def actTFun {G H : Type*} [Group G] [Group H]
    (α β : H →* G)
    (p : {p : G × List (Bool × G) // IsHNNNormal α β p.2}) :
    {p : G × List (Bool × G) // IsHNNNormal α β p.2} := by
  classical
  rcases p with ⟨⟨g₀, w⟩, hw⟩
  let r := rightRep α g₀
  let h := rightQuot α g₀
  cases w with
  | nil =>
    exact ⟨(β h, [(true, r)]), rightRep_idem α g₀⟩
  | cons a rest =>
    rcases a with ⟨ε, g₁⟩
    cases ε with
    | false =>
      exact if hr : r = 1 then ⟨(β h * g₁, rest), isHNNNormal_tail hw⟩
            else ⟨(β h, (true, r) :: (false, g₁) :: rest), ⟨hr, rightRep_idem α g₀, hw⟩⟩
    | true =>
      exact ⟨(β h, (true, r) :: (true, g₁) :: rest), ⟨rightRep_idem α g₀, hw⟩⟩

private noncomputable def actTInvFun {G H : Type*} [Group G] [Group H]
    (α β : H →* G)
    (p : {p : G × List (Bool × G) // IsHNNNormal α β p.2}) :
    {p : G × List (Bool × G) // IsHNNNormal α β p.2} := by
  classical
  rcases p with ⟨⟨g₀, w⟩, hw⟩
  let r := rightRep β g₀
  let h := rightQuot β g₀
  cases w with
  | nil =>
    exact ⟨(α h, [(false, r)]), rightRep_idem β g₀⟩
  | cons a rest =>
    rcases a with ⟨ε, g₁⟩
    cases ε with
    | true =>
      exact if hr : r = 1 then ⟨(α h * g₁, rest), isHNNNormal_tail hw⟩
            else ⟨(α h, (false, r) :: (true, g₁) :: rest), ⟨hr, rightRep_idem β g₀, hw⟩⟩
    | false =>
      exact ⟨(α h, (false, r) :: (false, g₁) :: rest), ⟨rightRep_idem β g₀, hw⟩⟩

private lemma actTInvFun_actTFun {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (hβ : Function.Injective β)
    (p : {p : G × List (Bool × G) // IsHNNNormal α β p.2}) :
    actTInvFun α β (actTFun α β p) = p := by
  classical
  rcases p with ⟨⟨g₀, w⟩, hw⟩
  have hrep_β : rightRep β (β (rightQuot α g₀)) = 1 :=
    (rightRep_eq_one_iff β _).mpr ⟨rightQuot α g₀, rfl⟩
  have hquot_β : rightQuot β (β (rightQuot α g₀)) = rightQuot α g₀ :=
    rightQuot_of_eq_mul β hβ rfl
  cases w with
  | nil =>
    have hstep : actTFun α β ⟨(g₀, []), hw⟩ =
        ⟨(β (rightQuot α g₀), [(true, rightRep α g₀)]), rightRep_idem α g₀⟩ := rfl
    rw [hstep]
    apply Subtype.ext
    simp [actTInvFun, hrep_β, hquot_β, rightQuot_mul_rightRep]
  | cons a rest =>
    rcases a with ⟨ε, g₁⟩
    cases ε with
    | false =>
      by_cases hr : rightRep α g₀ = 1
      · have hstep : actTFun α β ⟨(g₀, (false, g₁) :: rest), hw⟩ =
            ⟨(β (rightQuot α g₀) * g₁, rest), isHNNNormal_tail hw⟩ := by
          apply Subtype.ext; simp [actTFun, hr]
        rw [hstep]
        have hg₁ : rightRep β g₁ = g₁ := by
          cases rest with
          | nil => exact hw
          | cons b rest' =>
            rcases b with ⟨ε', g₂⟩
            cases ε'
            · exact hw.1
            · exact hw.2.1
        have hrep : rightRep β (β (rightQuot α g₀) * g₁) = g₁ := by
          rw [rightRep_mul_left, hg₁]
        have hquot : rightQuot β (β (rightQuot α g₀) * g₁) = rightQuot α g₀ := by
          apply hβ
          have h := rightQuot_mul_rightRep β (β (rightQuot α g₀) * g₁)
          rw [hrep] at h
          exact mul_right_cancel h
        have hg₀ : α (rightQuot α g₀) = g₀ := by
          have h := rightQuot_mul_rightRep α g₀
          rwa [hr, mul_one] at h
        cases rest with
        | nil =>
          apply Subtype.ext
          simp [actTInvFun, hrep, hquot, hg₀]
        | cons b rest' =>
          rcases b with ⟨ε', g₂⟩
          cases ε' with
          | false =>
            apply Subtype.ext
            simp [actTInvFun, hrep, hquot, hg₀]
          | true =>
            have hg₁_ne : g₁ ≠ 1 := hw.1
            apply Subtype.ext
            simp [actTInvFun, hrep, hg₁_ne, hquot, hg₀]
      · have hstep : actTFun α β ⟨(g₀, (false, g₁) :: rest), hw⟩ =
            ⟨(β (rightQuot α g₀), (true, rightRep α g₀) :: (false, g₁) :: rest),
              ⟨hr, rightRep_idem α g₀, hw⟩⟩ := by
          apply Subtype.ext; simp [actTFun, hr]
        rw [hstep]
        apply Subtype.ext
        simp [actTInvFun, hrep_β, hquot_β, rightQuot_mul_rightRep]
    | true =>
      have hstep : actTFun α β ⟨(g₀, (true, g₁) :: rest), hw⟩ =
          ⟨(β (rightQuot α g₀), (true, rightRep α g₀) :: (true, g₁) :: rest),
            ⟨rightRep_idem α g₀, hw⟩⟩ := rfl
      rw [hstep]
      apply Subtype.ext
      simp [actTInvFun, hrep_β, hquot_β, rightQuot_mul_rightRep]

private lemma actTFun_actTInvFun {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (hα : Function.Injective α)
    (p : {p : G × List (Bool × G) // IsHNNNormal α β p.2}) :
    actTFun α β (actTInvFun α β p) = p := by
  classical
  rcases p with ⟨⟨g₀, w⟩, hw⟩
  have hrep_α : rightRep α (α (rightQuot β g₀)) = 1 :=
    (rightRep_eq_one_iff α _).mpr ⟨rightQuot β g₀, rfl⟩
  have hquot_α : rightQuot α (α (rightQuot β g₀)) = rightQuot β g₀ :=
    rightQuot_of_eq_mul α hα rfl
  cases w with
  | nil =>
    have hstep : actTInvFun α β ⟨(g₀, []), hw⟩ =
        ⟨(α (rightQuot β g₀), [(false, rightRep β g₀)]), rightRep_idem β g₀⟩ := rfl
    rw [hstep]
    apply Subtype.ext
    simp [actTFun, hrep_α, hquot_α, rightQuot_mul_rightRep]
  | cons a rest =>
    rcases a with ⟨ε, g₁⟩
    cases ε with
    | true =>
      by_cases hr : rightRep β g₀ = 1
      · have hstep : actTInvFun α β ⟨(g₀, (true, g₁) :: rest), hw⟩ =
            ⟨(α (rightQuot β g₀) * g₁, rest), isHNNNormal_tail hw⟩ := by
          apply Subtype.ext; simp [actTInvFun, hr]
        rw [hstep]
        have hg₁ : rightRep α g₁ = g₁ := by
          cases rest with
          | nil => exact hw
          | cons b rest' =>
            rcases b with ⟨ε', g₂⟩
            cases ε'
            · exact hw.2.1
            · exact hw.1
        have hrep : rightRep α (α (rightQuot β g₀) * g₁) = g₁ := by
          rw [rightRep_mul_left, hg₁]
        have hquot : rightQuot α (α (rightQuot β g₀) * g₁) = rightQuot β g₀ := by
          apply hα
          have h := rightQuot_mul_rightRep α (α (rightQuot β g₀) * g₁)
          rw [hrep] at h
          exact mul_right_cancel h
        have hg₀ : β (rightQuot β g₀) = g₀ := by
          have h := rightQuot_mul_rightRep β g₀
          rwa [hr, mul_one] at h
        cases rest with
        | nil =>
          apply Subtype.ext
          simp [actTFun, hrep, hquot, hg₀]
        | cons b rest' =>
          rcases b with ⟨ε', g₂⟩
          cases ε' with
          | true =>
            apply Subtype.ext
            simp [actTFun, hrep, hquot, hg₀]
          | false =>
            have hg₁_ne : g₁ ≠ 1 := hw.1
            apply Subtype.ext
            simp [actTFun, hrep, hg₁_ne, hquot, hg₀]
      · have hstep : actTInvFun α β ⟨(g₀, (true, g₁) :: rest), hw⟩ =
            ⟨(α (rightQuot β g₀), (false, rightRep β g₀) :: (true, g₁) :: rest),
              ⟨hr, rightRep_idem β g₀, hw⟩⟩ := by
          apply Subtype.ext; simp [actTInvFun, hr]
        rw [hstep]
        apply Subtype.ext
        simp [actTFun, hrep_α, hquot_α, rightQuot_mul_rightRep]
    | false =>
      have hstep : actTInvFun α β ⟨(g₀, (false, g₁) :: rest), hw⟩ =
          ⟨(α (rightQuot β g₀), (false, rightRep β g₀) :: (false, g₁) :: rest),
            ⟨rightRep_idem β g₀, hw⟩⟩ := rfl
      rw [hstep]
      apply Subtype.ext
      simp [actTFun, hrep_α, hquot_α, rightQuot_mul_rightRep]

private noncomputable def actT {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (hα : Function.Injective α) (hβ : Function.Injective β) :
    Equiv.Perm {p : G × List (Bool × G) // IsHNNNormal α β p.2} where
  toFun := actTFun α β
  invFun := actTInvFun α β
  left_inv := actTInvFun_actTFun α β hβ
  right_inv := actTFun_actTInvFun α β hα

private lemma actTFun_actGFun {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (hα : Function.Injective α) (h : H)
    (p : {p : G × List (Bool × G) // IsHNNNormal α β p.2}) :
    actTFun α β (actGFun α β (α h) p) = actGFun α β (β h) (actTFun α β p) := by
  classical
  rcases p with ⟨⟨g₀, w⟩, hw⟩
  have hrep : rightRep α (α h * g₀) = rightRep α g₀ := rightRep_mul_left α h g₀
  have hquot : rightQuot α (α h * g₀) = h * rightQuot α g₀ := rightQuot_mul_left α hα h g₀
  cases w with
  | nil =>
    apply Subtype.ext
    simp [actTFun, actGFun, hrep, hquot, map_mul]
  | cons a rest =>
    rcases a with ⟨ε, g₁⟩
    cases ε with
    | true =>
      apply Subtype.ext
      simp [actTFun, actGFun, hrep, hquot, map_mul]
    | false =>
      by_cases hr : rightRep α g₀ = 1
      · have hr' : rightRep α (α h * g₀) = 1 := hrep.trans hr
        apply Subtype.ext
        simp [actTFun, actGFun, hr, hr', hquot, map_mul, mul_assoc]
      · apply Subtype.ext
        simp [actTFun, actGFun, hr, hrep, hquot, map_mul]

private noncomputable def vdwHom {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (hα : Function.Injective α) (hβ : Function.Injective β) :
    HNNExt α β →* Equiv.Perm {p : G × List (Bool × G) // IsHNNNormal α β p.2} :=
  hnnLift α β (actG α β) (actT α β hα hβ) (by
    intro h
    rw [mul_inv_eq_iff_eq_mul]
    exact Equiv.ext fun p => actTFun_actGFun α β hα h p)

private lemma vdwHom_evalHNNTail_pinchFree {G H : Type*} [Group G] [Group H]
    (α β : H →* G) (hα : Function.Injective α) (hβ : Function.Injective β)
    (w : List (Bool × G)) (hw : IsPinchFree α β w) :
    let p := vdwHom α β hα hβ (evalHNNTail α β w) ⟨(1, []), trivial⟩
    p.1.2.length = w.length ∧
    (∀ ε g rest, w = (ε, g) :: rest →
      (if ε then p.1.1 ∈ β.range else p.1.1 ∈ α.range) ∧
      ∃ r l', p.1.2 = (ε, r) :: l') := by
  classical
  induction w with
  | nil =>
    simp [evalHNNTail]
  | cons a rest ih =>
    rcases a with ⟨ε, g⟩
    have hrest : IsPinchFree α β rest := by
      cases rest with
      | nil => trivial
      | cons b rest' =>
        rcases b with ⟨ε', g'⟩
        cases ε <;> cases ε'
        · exact hw
        · exact hw.2
        · exact hw.2
        · exact hw
    have ih' := ih hrest
    set q := vdwHom α β hα hβ (evalHNNTail α β rest) ⟨(1, []), trivial⟩
    have hq_g : vdwHom α β hα hβ (hnnInl α β g * evalHNNTail α β rest) ⟨(1, []), trivial⟩ =
        actGFun α β g q := by
      rw [map_mul, Equiv.Perm.mul_apply]
      change actGFun α β g q = _
      rfl
    cases ε with
    | true =>
      have hact : vdwHom α β hα hβ (evalHNNTail α β ((true, g) :: rest)) ⟨(1, []), trivial⟩ =
          actTFun α β (actGFun α β g q) := by
        rw [evalHNNTail, mul_assoc, map_mul, Equiv.Perm.mul_apply, hq_g]
        change actTFun α β (actGFun α β g q) = _
        rfl
      have hstep : (actTFun α β (actGFun α β g q)).1 =
          (β (rightQuot α (g * q.1.1)), (true, rightRep α (g * q.1.1)) :: q.1.2) := by
        cases rest with
        | nil =>
          have hqnil : q.1.2 = [] := List.eq_nil_of_length_eq_zero ih'.1
          rcases q with ⟨⟨q₀, ql⟩, hql⟩
          dsimp only at hqnil ⊢
          subst hqnil
          rfl
        | cons b rest' =>
          rcases b with ⟨ε', g'⟩
          obtain ⟨hqmem, r', l', hql⟩ := ih'.2 ε' g' rest' rfl
          cases ε' with
          | true =>
            rcases q with ⟨⟨q₀, ql⟩, hql_wf⟩
            dsimp only at hql ⊢
            subst hql
            rfl
          | false =>
            have hg : g ∉ α.range := hw.1
            have hqα : q.1.1 ∈ α.range := hqmem
            have hnotmem : g * q.1.1 ∉ α.range := fun hm =>
              hg (by simpa [mul_assoc] using α.range.mul_mem hm (α.range.inv_mem hqα))
            have hrne : rightRep α (g * q.1.1) ≠ 1 := by
              rw [ne_eq, rightRep_eq_one_iff]
              exact hnotmem
            rcases q with ⟨⟨q₀, ql⟩, hql_wf⟩
            dsimp only at hql hrne ⊢
            subst hql
            simp [actTFun, actGFun, hrne]
      refine ⟨?_, ?_⟩
      · rw [hact, hstep]
        simp [ih'.1]
      · intro ε₀ g₀ rest₀ heq
        injection heq with hpair _
        injection hpair with hε _
        subst hε
        rw [hact, hstep]
        exact ⟨⟨rightQuot α (g * q.1.1), rfl⟩,
          ⟨rightRep α (g * q.1.1), q.1.2, rfl⟩⟩
    | false =>
      have hact : vdwHom α β hα hβ (evalHNNTail α β ((false, g) :: rest)) ⟨(1, []), trivial⟩ =
          actTInvFun α β (actGFun α β g q) := by
        rw [evalHNNTail, mul_assoc, map_mul, map_inv, Equiv.Perm.mul_apply, hq_g]
        change (vdwHom α β hα hβ (hnnStable α β))⁻¹ (actGFun α β g q) = _
        unfold vdwHom
        rw [hnnLift_stable]
        rfl
      have hstep : (actTInvFun α β (actGFun α β g q)).1 =
          (α (rightQuot β (g * q.1.1)), (false, rightRep β (g * q.1.1)) :: q.1.2) := by
        cases rest with
        | nil =>
          have hqnil : q.1.2 = [] := List.eq_nil_of_length_eq_zero ih'.1
          rcases q with ⟨⟨q₀, ql⟩, hql⟩
          dsimp only at hqnil ⊢
          subst hqnil
          rfl
        | cons b rest' =>
          rcases b with ⟨ε', g'⟩
          obtain ⟨hqmem, r', l', hql⟩ := ih'.2 ε' g' rest' rfl
          cases ε' with
          | false =>
            rcases q with ⟨⟨q₀, ql⟩, hql_wf⟩
            dsimp only at hql ⊢
            subst hql
            rfl
          | true =>
            have hg : g ∉ β.range := hw.1
            have hqβ : q.1.1 ∈ β.range := hqmem
            have hnotmem : g * q.1.1 ∉ β.range := fun hm =>
              hg (by simpa [mul_assoc] using β.range.mul_mem hm (β.range.inv_mem hqβ))
            have hrne : rightRep β (g * q.1.1) ≠ 1 := by
              rw [ne_eq, rightRep_eq_one_iff]
              exact hnotmem
            rcases q with ⟨⟨q₀, ql⟩, hql_wf⟩
            dsimp only at hql hrne ⊢
            subst hql
            simp [actTInvFun, actGFun, hrne]
      refine ⟨?_, ?_⟩
      · rw [hact, hstep]
        simp [ih'.1]
      · intro ε₀ g₀ rest₀ heq
        injection heq with hpair _
        injection hpair with hε _
        subst hε
        rw [hact, hstep]
        exact ⟨⟨rightQuot β (g * q.1.1), rfl⟩,
          ⟨rightRep β (g * q.1.1), q.1.2, rfl⟩⟩

private lemma hnn_embedding_and_britton (G H : Type) [Group G] [Group H] (α β : H →* G)
    (hα : Function.Injective α) (hβ : Function.Injective β) :
    Function.Injective (hnnInl α β) ∧
    (∀ (g₀ : G) (w : List (Bool × G)),
      w ≠ [] → IsPinchFree α β w →
      hnnInl α β g₀ * evalHNNTail α β w ∉ (hnnInl α β).range) := by
  let e₀ : {p : G × List (Bool × G) // IsHNNNormal α β p.2} := ⟨(1, []), trivial⟩
  constructor
  · intro g₁ g₂ h
    have hact := congrArg (fun x => (vdwHom α β hα hβ x e₀).1.1) h
    change g₁ * 1 = g₂ * 1 at hact
    simpa using hact
  · intro g₀ w hw_ne hpf ⟨g, hg⟩
    have hact := congrArg (fun x => (vdwHom α β hα hβ x e₀).1.2.length) hg
    have hlhs : (vdwHom α β hα hβ (hnnInl α β g) e₀).1.2.length = 0 := rfl
    have hrhs : (vdwHom α β hα hβ (hnnInl α β g₀ * evalHNNTail α β w) e₀).1.2.length = w.length := by
      rw [map_mul, Equiv.Perm.mul_apply]
      exact (vdwHom_evalHNNTail_pinchFree α β hα hβ w hpf).1
    rw [hlhs, hrhs] at hact
    exact hw_ne (List.eq_nil_of_length_eq_zero hact.symm)

end VanDerWaerdenHNN

section StallingsSplitting

private lemma hnn_stallings_properties (G H : Type) [Group G] [Group H] (α β : H →* G) :
    (∃ π : HNNExt α β →* Multiplicative ℤ,
      Function.Surjective π ∧
      (∀ g : G, π (hnnInl α β g) = 1) ∧
      π (hnnStable α β) = Multiplicative.ofAdd (1 : ℤ)) ∧
    (Function.Injective α → Function.Injective β →
      ∀ n : ℤ, (hnnStable α β) ^ n ∈ (hnnInl α β).range ↔ n = 0) := by
  let π : HNNExt α β →* Multiplicative ℤ :=
    hnnLift α β 1 (Multiplicative.ofAdd (1 : ℤ)) (by intro h; simp)
  have hπ_inl : ∀ g : G, π (hnnInl α β g) = 1 := fun _ => rfl
  have hπ_t : π (hnnStable α β) = Multiplicative.ofAdd (1 : ℤ) :=
    hnnLift_stable α β 1 (Multiplicative.ofAdd (1 : ℤ)) (by intro h; simp)
  have hπ_surj : Function.Surjective π := by
    intro z
    refine ⟨(hnnStable α β) ^ Multiplicative.toAdd z, ?_⟩
    rw [map_zpow, hπ_t]
    have : Multiplicative.toAdd z • (1 : ℤ) = Multiplicative.toAdd z := by simp
    change Multiplicative.ofAdd (Multiplicative.toAdd z • (1 : ℤ)) = z
    rw [this]
    rfl
  refine ⟨⟨π, hπ_surj, hπ_inl, hπ_t⟩, ?_⟩
  intro _ _ n
  constructor
  · rintro ⟨g, hg⟩
    have h1 := congrArg π hg
    rw [hπ_inl, map_zpow, hπ_t] at h1
    have h2 : Multiplicative.ofAdd (n • (1 : ℤ)) = Multiplicative.ofAdd (0 : ℤ) := h1.symm
    have h3 : n • (1 : ℤ) = 0 := Multiplicative.ofAdd.injective h2
    simpa using h3
  · rintro rfl
    exact ⟨1, by simp⟩

private lemma hnn_id_equiv (G : Type) [Group G] :
    Nonempty (HNNExt (MonoidHom.id G) (MonoidHom.id G) ≃* G × Multiplicative ℤ) := by
  let toFun : HNNExt (MonoidHom.id G) (MonoidHom.id G) →* G × Multiplicative ℤ :=
    hnnLift (MonoidHom.id G) (MonoidHom.id G) (MonoidHom.inl G (Multiplicative ℤ))
      (1, Multiplicative.ofAdd (1 : ℤ)) (by intro g; ext <;> simp)
  have hcomm_t : ∀ g : G,
      hnnStable (MonoidHom.id G) (MonoidHom.id G) * hnnInl (MonoidHom.id G) (MonoidHom.id G) g =
      hnnInl (MonoidHom.id G) (MonoidHom.id G) g * hnnStable (MonoidHom.id G) (MonoidHom.id G) := by
    intro g
    have h := hnn_conj_rel (MonoidHom.id G) (MonoidHom.id G) g
    exact (mul_inv_eq_iff_eq_mul.mp h)
  have hcomm_t_inv : ∀ g : G,
      (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ * hnnInl (MonoidHom.id G) (MonoidHom.id G) g =
      hnnInl (MonoidHom.id G) (MonoidHom.id G) g * (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ := by
    intro g
    calc (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ * hnnInl (MonoidHom.id G) (MonoidHom.id G) g
        = (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ *
            (hnnInl (MonoidHom.id G) (MonoidHom.id G) g * hnnStable (MonoidHom.id G) (MonoidHom.id G)) *
            (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ := by simp [mul_assoc]
      _ = (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ *
            (hnnStable (MonoidHom.id G) (MonoidHom.id G) * hnnInl (MonoidHom.id G) (MonoidHom.id G) g) *
            (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ := by rw [← hcomm_t g]
      _ = hnnInl (MonoidHom.id G) (MonoidHom.id G) g * (hnnStable (MonoidHom.id G) (MonoidHom.id G))⁻¹ := by
            simp
  have hcomm_zpow : ∀ (z : ℤ) (g : G),
      (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ z *
        hnnInl (MonoidHom.id G) (MonoidHom.id G) g =
      hnnInl (MonoidHom.id G) (MonoidHom.id G) g *
        (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ z := by
    intro z g
    induction z using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add, zpow_one, mul_assoc, hcomm_t g, ← mul_assoc, ih, mul_assoc]
    | pred n ih =>
      rw [zpow_sub, zpow_one, mul_assoc, hcomm_t_inv g, ← mul_assoc, ih, mul_assoc]
  let invFun : G × Multiplicative ℤ →* HNNExt (MonoidHom.id G) (MonoidHom.id G) :=
    { toFun := fun p =>
        hnnInl (MonoidHom.id G) (MonoidHom.id G) p.1 *
          (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd p.2
      map_one' := by simp
      map_mul' := fun p q => by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul, zpow_add]
        calc hnnInl (MonoidHom.id G) (MonoidHom.id G) p.1 *
              hnnInl (MonoidHom.id G) (MonoidHom.id G) q.1 *
              ((hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd p.2 *
                (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd q.2)
            = hnnInl (MonoidHom.id G) (MonoidHom.id G) p.1 *
              (hnnInl (MonoidHom.id G) (MonoidHom.id G) q.1 *
                (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd p.2) *
              (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd q.2 := by
                simp only [mul_assoc]
          _ = hnnInl (MonoidHom.id G) (MonoidHom.id G) p.1 *
              ((hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd p.2 *
                hnnInl (MonoidHom.id G) (MonoidHom.id G) q.1) *
              (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd q.2 := by
                rw [hcomm_zpow]
          _ = _ := by simp only [mul_assoc] }
  have hleft : invFun.comp toFun = MonoidHom.id _ := by
    apply hnn_hom_ext (MonoidHom.id G) (MonoidHom.id G)
    · ext g
      change invFun (toFun (hnnInl (MonoidHom.id G) (MonoidHom.id G) g)) = _
      have : toFun (hnnInl (MonoidHom.id G) (MonoidHom.id G) g) = (g, 1) := rfl
      rw [this]
      simp [invFun]
    · change invFun (toFun (hnnStable (MonoidHom.id G) (MonoidHom.id G))) = _
      have : toFun (hnnStable (MonoidHom.id G) (MonoidHom.id G)) =
          (1, Multiplicative.ofAdd (1 : ℤ)) :=
        hnnLift_stable (MonoidHom.id G) (MonoidHom.id G) _ _ _
      rw [this]
      simp [invFun]
  have hright : ∀ p : G × Multiplicative ℤ, toFun (invFun p) = p := by
    intro p
    have h1 : toFun (hnnInl (MonoidHom.id G) (MonoidHom.id G) p.1) = (p.1, 1) := rfl
    have h2 : toFun (hnnStable (MonoidHom.id G) (MonoidHom.id G)) =
        (1, Multiplicative.ofAdd (1 : ℤ)) :=
      hnnLift_stable (MonoidHom.id G) (MonoidHom.id G) _ _ _
    have hpow : ((1, Multiplicative.ofAdd (1 : ℤ)) : G × Multiplicative ℤ) ^
        Multiplicative.toAdd p.2 = (1, p.2) := by
      apply Prod.ext
      · change MonoidHom.fst G (Multiplicative ℤ) (((1, Multiplicative.ofAdd (1 : ℤ)) :
            G × Multiplicative ℤ) ^ Multiplicative.toAdd p.2) = 1
        rw [map_zpow]
        simp
      · change MonoidHom.snd G (Multiplicative ℤ) (((1, Multiplicative.ofAdd (1 : ℤ)) :
            G × Multiplicative ℤ) ^ Multiplicative.toAdd p.2) = p.2
        rw [map_zpow]
        have : Multiplicative.toAdd p.2 • (1 : ℤ) = Multiplicative.toAdd p.2 := by simp
        change Multiplicative.ofAdd (Multiplicative.toAdd p.2 • (1 : ℤ)) = p.2
        rw [this]
        rfl
    change toFun (hnnInl (MonoidHom.id G) (MonoidHom.id G) p.1 *
      (hnnStable (MonoidHom.id G) (MonoidHom.id G)) ^ Multiplicative.toAdd p.2) = p
    rw [map_mul, map_zpow, h1, h2, hpow]
    ext <;> simp
  exact ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := fun x => congrArg (fun φ : _ →* _ => φ x) hleft
    right_inv := hright
    map_mul' := toFun.map_mul
  }⟩

end StallingsSplitting

end OMA.P_mo_214931

open OMA.P_mo_214931 OMA.S_mo_214931 in
theorem OMA.solution : type_of% @OMA.S_mo_214931.main :=
  ⟨hnn_universal, hnn_embedding_and_britton, hnn_stallings_properties, hnn_id_equiv⟩
