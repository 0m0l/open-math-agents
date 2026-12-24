import OMAStatements.S_mo_401724

open scoped Manifold ContDiff
open OMA.S_mo_401724

namespace OMA_mo_401724_Proof

section RepHelpers

variable {E_G V : Type}
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {G : Type} [TopologicalSpace G] [ChartedSpace E_G G] [Group G]

private lemma rep_one (ρ : SmoothRep E_G G V) (v : V) : ρ.toFun 1 v = v := by
  rw [ρ.map_one']
  rfl

private lemma rep_mul (ρ : SmoothRep E_G G V) (g₁ g₂ : G) (v : V) :
    ρ.toFun (g₁ * g₂) v = ρ.toFun g₁ (ρ.toFun g₂ v) := by
  rw [ρ.map_mul']
  rfl

private lemma rep_inv_mul (ρ : SmoothRep E_G G V) (g : G) (v : V) :
    ρ.toFun g⁻¹ (ρ.toFun g v) = v := by
  rw [← rep_mul, inv_mul_cancel, rep_one]

private lemma rep_mul_inv (ρ : SmoothRep E_G G V) (g : G) (v : V) :
    ρ.toFun g (ρ.toFun g⁻¹ v) = v := by
  rw [← rep_mul, mul_inv_cancel, rep_one]

end RepHelpers

section BundleProofs

variable {E_P E_G E_H V : Type}
  [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M P G H : Type}
  [TopologicalSpace P] [ChartedSpace E_P P]
  [TopologicalSpace G] [ChartedSpace E_G G] [Group G]
  [TopologicalSpace H] [ChartedSpace E_H H] [Group H]

omit [TopologicalSpace G] in
private lemma part1 (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) :
    (∀ j : JetBundle PB ιH, extProj (invIso PB ιH j) = jetProjM j) ∧
    (∀ (g : G) (j : JetBundle PB ιH),
      invIso PB ιH (jetAct g j) = extAct (invIso PB ιH j) g⁻¹) := by
  constructor
  · intro j
    induction j using Quotient.inductionOn with
    | h x => rfl
  · intro g j
    induction j using Quotient.inductionOn with
    | h x =>
      change extMk PB ιH x.1 (g * x.2)⁻¹ = extMk PB ιH x.1 (x.2⁻¹ * g⁻¹)
      rw [mul_inv_rev]

omit [TopologicalSpace G] in
private lemma jetAct_one (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (j : JetBundle PB ιH) : jetAct 1 j = j := by
  induction j using Quotient.inductionOn with
  | h x =>
    change jetMk PB ιH x.1 (1 * x.2) = jetMk PB ιH x.1 x.2
    rw [one_mul]

omit [TopologicalSpace G] in
private lemma jetAct_mul (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (g₁ g₂ : G) (j : JetBundle PB ιH) :
    jetAct (g₁ * g₂) j = jetAct g₁ (jetAct g₂ j) := by
  induction j using Quotient.inductionOn with
  | h x =>
    change jetMk PB ιH x.1 (g₁ * g₂ * x.2) = jetMk PB ιH x.1 (g₁ * (g₂ * x.2))
    rw [mul_assoc]

omit [TopologicalSpace G] in
private lemma jetFiberAct_one {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j : JetFiber PB ιH m) : jetFiberAct 1 j = j :=
  Subtype.ext (jetAct_one PB ιH j.1)

omit [TopologicalSpace G] in
private lemma jetFiberAct_mul {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (g₁ g₂ : G) (j : JetFiber PB ιH m) :
    jetFiberAct (g₁ * g₂) j = jetFiberAct g₁ (jetFiberAct g₂ j) :=
  Subtype.ext (jetAct_mul PB ιH g₁ g₂ j.1)

omit [TopologicalSpace G] in
private lemma jetFiber_trans {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j₁ j₂ : JetFiber PB ιH m) : ∃ g : G, jetFiberAct g j₁ = j₂ := by
  rcases j₁ with ⟨j₁, hj₁⟩
  rcases j₂ with ⟨j₂, hj₂⟩
  induction j₁ using Quotient.inductionOn with
  | h x₁ =>
    induction j₂ using Quotient.inductionOn with
    | h x₂ =>
      change PB.proj x₁.1 = m at hj₁
      change PB.proj x₂.1 = m at hj₂
      obtain ⟨h, hh⟩ := PB.act_trans x₁.1 x₂.1 (hj₁.trans hj₂.symm)
      refine ⟨x₂.2 * (ιH h)⁻¹ * x₁.2⁻¹, Subtype.ext ?_⟩
      change jetMk PB ιH x₁.1 (x₂.2 * (ιH h)⁻¹ * x₁.2⁻¹ * x₁.2) = jetMk PB ιH x₂.1 x₂.2
      rw [inv_mul_cancel_right]
      apply Quotient.sound
      refine ⟨h, hh.symm, ?_⟩
      dsimp
      rw [inv_mul_cancel_right]

omit [TopologicalSpace G] in
private lemma jetFiber_free {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    {g₁ g₂ : G} {j : JetFiber PB ιH m} (hEq : jetFiberAct g₁ j = jetFiberAct g₂ j) :
    g₁ = g₂ := by
  have h1 : jetAct g₁ j.1 = jetAct g₂ j.1 := congrArg Subtype.val hEq
  rcases j with ⟨j, hj⟩
  dsimp at h1
  induction j using Quotient.inductionOn with
  | h x =>
    have hrel : (jetSetoid PB ιH).r (x.1, g₁ * x.2) (x.1, g₂ * x.2) := Quotient.exact h1
    rcases hrel with ⟨h, hp, hg⟩
    dsimp at hp hg
    have hh1 : h = 1 := PB.act_free x.1 h 1 (hp.symm.trans (PB.act_one x.1).symm)
    rw [hh1, map_one, mul_one] at hg
    exact mul_right_cancel hg.symm

private noncomputable def jetRatio {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j₁ j₂ : JetFiber PB ιH m) : G :=
  Classical.choose (jetFiber_trans j₁ j₂)

omit [TopologicalSpace G] in
private lemma jetFiberAct_jetRatio {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j₁ j₂ : JetFiber PB ιH m) :
    jetFiberAct (jetRatio j₁ j₂) j₁ = j₂ :=
  Classical.choose_spec (jetFiber_trans j₁ j₂)

omit [TopologicalSpace G] in
private lemma jetRatio_unique {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    {j₁ j₂ : JetFiber PB ιH m} {g : G} (hg : jetFiberAct g j₁ = j₂) :
    jetRatio j₁ j₂ = g :=
  jetFiber_free ((jetFiberAct_jetRatio j₁ j₂).trans hg.symm)

omit [TopologicalSpace G] in
private lemma jetRatio_self {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j : JetFiber PB ιH m) : jetRatio j j = 1 :=
  jetRatio_unique (jetFiberAct_one j)

omit [TopologicalSpace G] in
private lemma jetRatio_act_right {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j₁ j₂ : JetFiber PB ιH m) (g : G) :
    jetRatio j₁ (jetFiberAct g j₂) = g * jetRatio j₁ j₂ := by
  apply jetRatio_unique
  rw [jetFiberAct_mul, jetFiberAct_jetRatio]

omit [TopologicalSpace G] in
private lemma jetRatio_act_left {PB : PrincipalHBundle E_P E_H M P H} {ιH : H →* G} {m : M}
    (j₁ j₂ : JetFiber PB ιH m) (g : G) :
    jetRatio (jetFiberAct g j₁) j₂ = jetRatio j₁ j₂ * g⁻¹ := by
  apply jetRatio_unique
  rw [← jetFiberAct_mul, mul_assoc, inv_mul_cancel, mul_one, jetFiberAct_jetRatio]

private def equivJQ (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    TractorJet PB ιH ρ ≃ TractorQG PB ιH ρ where
  toFun t := Quotient.liftOn t (fun x => tractorQGMk PB ιH ρ (invIso PB ιH x.1) x.2) (by
    rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ ⟨g, hj, hv⟩
    dsimp at hj hv ⊢
    apply Quotient.sound
    refine ⟨g⁻¹, ?_, ?_⟩
    · dsimp
      rw [hj, (part1 PB ιH).2]
    · dsimp
      rw [inv_inv, hv])
  invFun t := Quotient.liftOn t (fun x => tractorJetMk PB ιH ρ ((invIso PB ιH).symm x.1) x.2) (by
    rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ ⟨g, hq, hv⟩
    dsimp at hq hv ⊢
    apply Quotient.sound
    refine ⟨g⁻¹, ?_, ?_⟩
    · dsimp
      rw [hq]
      induction q₁ using Quotient.inductionOn with
      | h x =>
        change jetMk PB ιH x.1 (x.2 * g)⁻¹ = jetMk PB ιH x.1 (g⁻¹ * x.2⁻¹)
        rw [mul_inv_rev]
    · dsimp
      exact hv)
  left_inv t := by
    induction t using Quotient.inductionOn with
    | h x =>
      change tractorJetMk PB ιH ρ ((invIso PB ιH).symm (invIso PB ιH x.1)) x.2 =
        tractorJetMk PB ιH ρ x.1 x.2
      rw [Equiv.symm_apply_apply]
  right_inv t := by
    induction t using Quotient.inductionOn with
    | h x =>
      change tractorQGMk PB ιH ρ (invIso PB ιH ((invIso PB ιH).symm x.1)) x.2 =
        tractorQGMk PB ιH ρ x.1 x.2
      rw [Equiv.apply_symm_apply]

private def extPairToPH (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (ρ : SmoothRep E_G G V) (q : ExtBundle PB ιH) (v : V) : TractorPH PB ιH ρ :=
  Quotient.liftOn q (fun x => tractorPHMk PB ιH ρ x.1 (ρ.toFun x.2 v)) (by
    rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, hp, hg⟩
    dsimp at hp hg ⊢
    apply Quotient.sound
    refine ⟨h, hp, ?_⟩
    dsimp
    rw [hg, rep_mul])

private def equivQP (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    TractorQG PB ιH ρ ≃ TractorPH PB ιH ρ where
  toFun t := Quotient.liftOn t (fun x => extPairToPH PB ιH ρ x.1 x.2) (by
    rintro ⟨q₁, v₁⟩ ⟨q₂, v₂⟩ ⟨g, hq, hv⟩
    dsimp at hq hv ⊢
    rw [hq, hv]
    induction q₁ using Quotient.inductionOn with
    | h x =>
      change tractorPHMk PB ιH ρ x.1 (ρ.toFun x.2 v₁) =
        tractorPHMk PB ιH ρ x.1 (ρ.toFun (x.2 * g) (ρ.toFun g⁻¹ v₁))
      rw [rep_mul, rep_mul_inv])
  invFun t := Quotient.liftOn t (fun x => tractorQGMk PB ιH ρ (extMk PB ιH x.1 1) x.2) (by
    rintro ⟨p₁, v₁⟩ ⟨p₂, v₂⟩ ⟨h, hp, hv⟩
    dsimp at hp hv ⊢
    apply Quotient.sound
    refine ⟨ιH h, ?_, ?_⟩
    · dsimp
      change extMk PB ιH p₂ 1 = extMk PB ιH p₁ (1 * ιH h)
      apply Quotient.sound
      refine ⟨h⁻¹, ?_, ?_⟩
      · dsimp
        rw [hp, PB.act_mul, mul_inv_cancel, PB.act_one]
      · dsimp
        rw [map_inv, inv_inv, one_mul, mul_one]
    · dsimp
      exact hv)
  left_inv t := by
    induction t using Quotient.inductionOn with
    | h x =>
      rcases x with ⟨q, v⟩
      induction q using Quotient.inductionOn with
      | h y =>
        change tractorQGMk PB ιH ρ (extMk PB ιH y.1 1) (ρ.toFun y.2 v) =
          tractorQGMk PB ιH ρ (extMk PB ιH y.1 y.2) v
        apply Quotient.sound
        refine ⟨y.2, ?_, ?_⟩
        · dsimp
          change extMk PB ιH y.1 y.2 = extMk PB ιH y.1 (1 * y.2)
          rw [one_mul]
        · dsimp
          rw [rep_inv_mul]
  right_inv t := by
    induction t using Quotient.inductionOn with
    | h x =>
      change tractorPHMk PB ιH ρ x.1 (ρ.toFun 1 x.2) = tractorPHMk PB ιH ρ x.1 x.2
      rw [rep_one]

open Classical in
private noncomputable def equivFiber (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (ρ : SmoothRep E_G G V) (m : M) :
    { t : TractorJet PB ιH ρ // tractorJetProj t = m } ≃ JetEquivFiber PB ιH ρ m := by
  let p₀ : P := Classical.choose (PB.proj_surj m)
  have hp₀ : PB.proj p₀ = m := Classical.choose_spec (PB.proj_surj m)
  let j₀ : JetFiber PB ιH m := ⟨jetMk PB ιH p₀ 1, hp₀⟩
  refine
    { toFun := fun t =>
        ⟨fun j' =>
          Quotient.liftOn t.1
            (fun x =>
              if h : jetProjM x.1 = m then ρ.toFun (jetRatio ⟨x.1, h⟩ j') x.2 else 0)
            (by
              rintro ⟨j₁, v₁⟩ ⟨j₂, v₂⟩ ⟨g, hj, hv⟩
              dsimp at hj hv ⊢
              have hproj : jetProjM j₂ = jetProjM j₁ := by
                rw [hj]
                induction j₁ using Quotient.inductionOn with
                | h y => rfl
              by_cases hm₁ : jetProjM j₁ = m
              · have hm₂ : jetProjM j₂ = m := hproj.trans hm₁
                simp only [dif_pos hm₁, dif_pos hm₂]
                let jf₁ : JetFiber PB ιH m := ⟨j₁, hm₁⟩
                let jf₂ : JetFiber PB ιH m := ⟨j₂, hm₂⟩
                have hjeq : jf₂ = jetFiberAct g jf₁ := Subtype.ext hj
                change ρ.toFun (jetRatio jf₁ j') v₁ = ρ.toFun (jetRatio jf₂ j') v₂
                rw [hjeq, jetRatio_act_left, hv, rep_mul, rep_inv_mul]
              · have hm₂ : jetProjM j₂ ≠ m := by rw [hproj]; exact hm₁
                simp only [dif_neg hm₁, dif_neg hm₂]),
          by
            intro g j'
            rcases t with ⟨t, ht⟩
            induction t using Quotient.inductionOn with
            | h x =>
              change jetProjM x.1 = m at ht
              let jx : JetFiber PB ιH m := ⟨x.1, ht⟩
              change (if h : jetProjM x.1 = m then
                  ρ.toFun (jetRatio (⟨x.1, h⟩ : JetFiber PB ιH m) (jetFiberAct g j')) x.2 else 0) =
                ρ.toFun g (if h : jetProjM x.1 = m then
                  ρ.toFun (jetRatio (⟨x.1, h⟩ : JetFiber PB ιH m) j') x.2 else 0)
              simp only [dif_pos ht]
              change ρ.toFun (jetRatio jx (jetFiberAct g j')) x.2 =
                ρ.toFun g (ρ.toFun (jetRatio jx j') x.2)
              rw [jetRatio_act_right, rep_mul]⟩
      invFun := fun φ => ⟨tractorJetMk PB ιH ρ j₀.1 (φ.1 j₀), j₀.2⟩
      left_inv := fun t => by
        rcases t with ⟨t, ht⟩
        induction t using Quotient.inductionOn with
        | h x =>
          change jetProjM x.1 = m at ht
          apply Subtype.ext
          change tractorJetMk PB ιH ρ j₀.1
            (if h : jetProjM x.1 = m then ρ.toFun (jetRatio ⟨x.1, h⟩ j₀) x.2 else 0) =
            tractorJetMk PB ιH ρ x.1 x.2
          simp only [dif_pos ht]
          symm
          apply Quotient.sound
          refine ⟨jetRatio ⟨x.1, ht⟩ j₀, ?_, rfl⟩
          exact (congrArg Subtype.val (jetFiberAct_jetRatio ⟨x.1, ht⟩ j₀)).symm
      right_inv := fun φ => by
        apply Subtype.ext
        funext j'
        change (if h : jetProjM j₀.1 = m then
          ρ.toFun (jetRatio ⟨j₀.1, h⟩ j') (φ.1 j₀) else 0) = φ.1 j'
        simp only [dif_pos j₀.2]
        have hact := φ.2 (jetRatio j₀ j') j₀
        rw [jetFiberAct_jetRatio] at hact
        exact hact.symm }

private noncomputable def equivFiberV (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (ρ : SmoothRep E_G G V) (m : M) (j₀ : JetFiber PB ιH m) :
    JetEquivFiber PB ιH ρ m ≃ₗ[ℝ] V where
  toFun φ := φ.1 j₀
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun j => ρ.toFun (jetRatio j₀ j) v, fun g j => by
      dsimp only
      rw [jetRatio_act_right, rep_mul]⟩
  left_inv φ := by
    apply Subtype.ext
    funext j
    have h := φ.2 (jetRatio j₀ j) j₀
    rw [jetFiberAct_jetRatio] at h
    exact h.symm
  right_inv v := by
    change ρ.toFun (jetRatio j₀ j₀) v = v
    rw [jetRatio_self, rep_one]

open Classical in
private lemma part2 (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    ∃ (eJQ : TractorJet PB ιH ρ ≃ TractorQG PB ιH ρ)
      (eQP : TractorQG PB ιH ρ ≃ TractorPH PB ιH ρ),
      (∀ j v, eJQ (tractorJetMk PB ιH ρ j v) = tractorQGMk PB ιH ρ (invIso PB ιH j) v) ∧
      (∀ p g v, eQP (tractorQGMk PB ιH ρ (extMk PB ιH p g) v) =
        tractorPHMk PB ιH ρ p (ρ.toFun g v)) ∧
      (∀ t, tractorQGProj (eJQ t) = tractorJetProj t) ∧
      (∀ t, tractorPHProj (eQP t) = tractorQGProj t) ∧
      (∀ m : M,
        ∃ (eF : { t : TractorJet PB ιH ρ // tractorJetProj t = m } ≃
                JetEquivFiber PB ιH ρ m),
          (∀ p g v (hm : PB.proj p = m),
            (eF ⟨tractorJetMk PB ιH ρ (jetMk PB ιH p g) v, hm⟩).1
              ⟨jetMk PB ιH p g, hm⟩ = v) ∧
          (∀ j₀ : JetFiber PB ιH m,
            ∃ eV : JetEquivFiber PB ιH ρ m ≃ₗ[ℝ] V,
              ∀ φ, eV φ = φ.1 j₀)) := by
  refine ⟨equivJQ PB ιH ρ, equivQP PB ιH ρ, ?_, ?_, ?_, ?_, ?_⟩
  · intro j v; rfl
  · intro p g v; rfl
  · intro t
    induction t using Quotient.inductionOn with
    | h x =>
      change extProj (invIso PB ιH x.1) = jetProjM x.1
      exact (part1 PB ιH).1 x.1
  · intro t
    induction t using Quotient.inductionOn with
    | h x =>
      rcases x with ⟨q, v⟩
      induction q using Quotient.inductionOn with
      | h y => rfl
  · intro m
    refine ⟨equivFiber PB ιH ρ m, ?_, ?_⟩
    · intro p g v hm
      let jpg : JetFiber PB ιH m := ⟨jetMk PB ιH p g, hm⟩
      have hm' : jetProjM (jetMk PB ιH p g) = m := hm
      exact (dif_pos hm').trans (by
        change ρ.toFun (jetRatio jpg jpg) v = v
        rw [jetRatio_self, rep_one])
    · intro j₀
      exact ⟨equivFiberV PB ιH ρ m j₀, fun _ => rfl⟩

private def equivSec (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    HEquivSec PB ιH ρ ≃ₗ[ℝ] GEquivJetSec PB ιH ρ where
  toFun f :=
    ⟨fun j => Quotient.liftOn j (fun x => ρ.toFun x.2 (f.1 x.1)) (by
      rintro ⟨p₁, g₁⟩ ⟨p₂, g₂⟩ ⟨h, hp, hg⟩
      dsimp at hp hg ⊢
      rw [hp, hg, f.2 p₁ h, rep_mul, rep_mul_inv]),
     fun g j => by
       induction j using Quotient.inductionOn with
       | h x =>
         change ρ.toFun (g * x.2) (f.1 x.1) = ρ.toFun g (ρ.toFun x.2 (f.1 x.1))
         rw [rep_mul]⟩
  map_add' f₁ f₂ := by
    apply Subtype.ext
    funext j
    induction j using Quotient.inductionOn with
    | h x =>
      change ρ.toFun x.2 (f₁.1 x.1 + f₂.1 x.1) =
        ρ.toFun x.2 (f₁.1 x.1) + ρ.toFun x.2 (f₂.1 x.1)
      exact map_add _ _ _
  map_smul' c f := by
    apply Subtype.ext
    funext j
    induction j using Quotient.inductionOn with
    | h x =>
      change ρ.toFun x.2 (c • f.1 x.1) = c • ρ.toFun x.2 (f.1 x.1)
      exact map_smul _ _ _
  invFun F :=
    ⟨fun p => F.1 (jetMk PB ιH p 1), fun p h => by
      dsimp only
      have hq : jetMk PB ιH (PB.act p h) 1 = jetAct (ιH h)⁻¹ (jetMk PB ιH p 1) := by
        symm
        apply Quotient.sound
        refine ⟨h, rfl, ?_⟩
        dsimp
        rw [mul_one, inv_mul_cancel]
      rw [hq, F.2]⟩
  left_inv f := by
    apply Subtype.ext
    funext p
    change ρ.toFun 1 (f.1 p) = f.1 p
    rw [rep_one]
  right_inv F := by
    apply Subtype.ext
    funext j
    induction j using Quotient.inductionOn with
    | h x =>
      change ρ.toFun x.2 (F.1 (jetMk PB ιH x.1 1)) = F.1 (jetMk PB ιH x.1 x.2)
      rw [← F.2]
      change F.1 (jetMk PB ιH x.1 (x.2 * 1)) = F.1 (jetMk PB ιH x.1 x.2)
      rw [mul_one]

private lemma part3 (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    ∃ eSec : HEquivSec PB ιH ρ ≃ₗ[ℝ] GEquivJetSec PB ιH ρ,
      (∀ f p g, (eSec f).1 (jetMk PB ιH p g) = ρ.toFun g (f.1 p)) ∧
      (∀ F p, (eSec.symm F).1 p = F.1 (jetMk PB ιH p 1)) :=
  ⟨equivSec PB ιH ρ, fun _ _ _ => rfl, fun _ _ => rfl⟩

private def equivCoset (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    CosetEquivMaps ιH ρ ≃ₗ[ℝ] HInvariants ιH ρ where
  toFun ψ :=
    ⟨ψ.1 (QuotientGroup.mk (1 : G)), fun h => by
      have h1 : ιH h • (QuotientGroup.mk (1 : G) : G ⧸ ιH.range) = QuotientGroup.mk (1 : G) := by
        change QuotientGroup.mk (ιH h * 1) = QuotientGroup.mk (1 : G)
        rw [mul_one]
        refine QuotientGroup.eq.mpr ?_
        rw [mul_one]
        exact MonoidHom.mem_range.mpr ⟨h⁻¹, map_inv ιH h⟩
      rw [← ψ.2 (ιH h) (QuotientGroup.mk (1 : G)), h1]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    ⟨fun x => Quotient.liftOn' x (fun g => ρ.toFun g v.1) (by
      intro g₁ g₂ hrel
      have hmem : g₁⁻¹ * g₂ ∈ ιH.range := QuotientGroup.leftRel_apply.mp hrel
      rcases MonoidHom.mem_range.mp hmem with ⟨h, hh⟩
      have hg₂ : g₂ = g₁ * ιH h := by
        rw [hh, mul_inv_cancel_left]
      rw [hg₂, rep_mul, v.2 h]),
     fun g x => by
       induction x using QuotientGroup.induction_on with
       | H g₀ =>
         change ρ.toFun (g * g₀) v.1 = ρ.toFun g (ρ.toFun g₀ v.1)
         rw [rep_mul]⟩
  left_inv ψ := by
    apply Subtype.ext
    funext x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change ρ.toFun g (ψ.1 (QuotientGroup.mk (1 : G))) = ψ.1 (QuotientGroup.mk g)
      rw [← ψ.2 g (QuotientGroup.mk (1 : G))]
      change ψ.1 (QuotientGroup.mk (g * 1)) = ψ.1 (QuotientGroup.mk g)
      rw [mul_one]
  right_inv v := by
    apply Subtype.ext
    change ρ.toFun 1 v.1 = v.1
    rw [rep_one]

omit [TopologicalSpace H] in
private lemma part6 (ιH : H →* G) (ρ : SmoothRep E_G G V) :
    (∃ eCoset : CosetEquivMaps ιH ρ ≃ₗ[ℝ] HInvariants ιH ρ,
      ∀ ψ, (eCoset ψ).1 = ψ.1 (QuotientGroup.mk (1 : G))) ∧
    (Function.Surjective (fun ψ : CosetEquivMaps ιH ρ => ψ.1 (QuotientGroup.mk (1 : G))) ↔
      ∀ (h : H) (v : V), ρ.toFun (ιH h) v = v) := by
  refine ⟨⟨equivCoset ιH ρ, fun _ => rfl⟩, ?_⟩
  constructor
  · intro hsurj h v
    obtain ⟨ψ, hψ⟩ := hsurj v
    have hv := (equivCoset ιH ρ ψ).2 h
    simpa [equivCoset, hψ] using hv
  · intro htriv v
    refine ⟨(equivCoset ιH ρ).symm ⟨v, fun h => htriv h v⟩, ?_⟩
    exact congrArg Subtype.val ((equivCoset ιH ρ).apply_symm_apply ⟨v, fun h => htriv h v⟩)

end BundleProofs

section ConnectionProofs

variable {E_P E_G E_H V : Type}
  [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
  [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
  [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {M P G H : Type}
  [TopologicalSpace P] [ChartedSpace E_P P] [IsManifold 𝓘(ℝ, E_P) ∞ P]
  [TopologicalSpace G] [ChartedSpace E_G G] [Group G] [LieGroup 𝓘(ℝ, E_G) ∞ G]
  [TopologicalSpace H] [ChartedSpace E_H H] [Group H] [LieGroup 𝓘(ℝ, E_H) ∞ H]

private lemma mdifferentiable_mul_left (g : G) :
    MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g * x) :=
  (contMDiff_mul_left (I := 𝓘(ℝ, E_G)) (n := ∞)).mdifferentiable (by simp)

private lemma mdifferentiable_mul_right (g : G) :
    MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * g) :=
  (contMDiff_mul_right (I := 𝓘(ℝ, E_G)) (n := ∞)).mdifferentiable (by simp)

private lemma mdifferentiable_inv_G :
    MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x⁻¹) :=
  (contMDiff_inv (I := 𝓘(ℝ, E_G)) (n := ∞)).mdifferentiable (by simp)

private lemma mdifferentiable_conj (g : G) :
    MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g * x * g⁻¹) :=
  (mdifferentiable_mul_right g⁻¹).comp (mdifferentiable_mul_left g)

private lemma mfderiv_inv_one (v : TangentSpace 𝓘(ℝ, E_G) (1 : G)) :
    mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x⁻¹) 1 v = -v := by
  have hmul : MDifferentiableAt (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, E_G)
      (fun p : G × G => p.1 * p.2) (1, 1) :=
    (contMDiff_mul (I := 𝓘(ℝ, E_G)) (n := ∞)).mdifferentiableAt (by simp)
  have hpair : MDifferentiableAt 𝓘(ℝ, E_G) (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G))
      (fun x : G => (x, x⁻¹)) 1 :=
    mdifferentiableAt_id.prodMk (mdifferentiable_inv_G (E_G := E_G) (G := G) 1)
  have hcomp :
      mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * x⁻¹) 1 v =
        mfderiv (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, E_G) (fun p : G × G => p.1 * p.2) (1, 1)
          (mfderiv 𝓘(ℝ, E_G) (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) (fun x : G => (x, x⁻¹)) 1 v) := by
    exact mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G))
      (I'' := 𝓘(ℝ, E_G)) 1 hmul hpair (by simp) v
  have hconst : mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * x⁻¹) 1 v = 0 := by
    have hfun : (fun x : G => x * x⁻¹) = fun _ : G => (1 : G) := by
      funext x; exact mul_inv_cancel x
    rw [hfun, mfderiv_const]
    rfl
  rw [hconst] at hcomp
  have hpmk :
      mfderiv 𝓘(ℝ, E_G) (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) (fun x : G => (x, x⁻¹)) 1 v =
        (v, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x⁻¹) 1 v) := by
    have h := congrArg (fun L => L v)
      (mfderiv_prodMk (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
        (f := id) (g := fun x : G => x⁻¹) (x := (1 : G))
        mdifferentiableAt_id (mdifferentiable_inv_G (E_G := E_G) (G := G) 1))
    rw [mfderiv_id] at h
    exact h
  let invv : TangentSpace 𝓘(ℝ, E_G) (1 : G) :=
    mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x⁻¹) 1 v
  let wpair : TangentSpace (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) ((1 : G), (1 : G)) := (v, invv)
  have hsplit := mfderiv_prod_eq_add_apply (v := wpair) hmul
  have hcomp' :
      (0 : TangentSpace 𝓘(ℝ, E_G) (1 : G)) =
        mfderiv (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, E_G) (fun p : G × G => p.1 * p.2) (1, 1) wpair :=
    hcomp.trans (congrArg
      (mfderiv (𝓘(ℝ, E_G).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, E_G) (fun p : G × G => p.1 * p.2) (1, 1)) hpmk)
  have h1 : (fun z : G => z * (1 : G)) = id := by funext z; exact mul_one z
  have h2 : (fun z : G => (1 : G) * z) = id := by funext z; exact one_mul z
  have hadd : (0 : TangentSpace 𝓘(ℝ, E_G) (1 : G)) = v + invv := by
    have h := hcomp'.trans hsplit
    rw [h1, h2, mfderiv_id] at h
    exact h
  exact eq_neg_of_add_eq_zero_right hadd.symm

private lemma Ad_mul (g₁ g₂ : G) (X : TangentSpace 𝓘(ℝ, E_G) (1 : G)) :
    Ad E_G (g₁ * g₂) X = Ad E_G g₁ (Ad E_G g₂ X) := by
  unfold Ad
  have hfun : (fun x : G => (g₁ * g₂) * x * (g₁ * g₂)⁻¹) =
      (fun y : G => g₁ * y * g₁⁻¹) ∘ (fun x : G => g₂ * x * g₂⁻¹) := by
    funext x; simp [mul_assoc]
  rw [hfun]
  exact mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    (1 : G) (mdifferentiable_conj g₁ 1) (mdifferentiable_conj g₂ 1) (by simp) X

private lemma thetaL_inv (g : G) (w : TangentSpace 𝓘(ℝ, E_G) g) :
    thetaL E_G g⁻¹ (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) Inv.inv g w) = - thetaR E_G g w := by
  unfold thetaL thetaR
  have hfun : (fun x : G => (g⁻¹)⁻¹ * x) ∘ (fun x : G => x⁻¹) =
      (fun y : G => y⁻¹) ∘ (fun x : G => x * g⁻¹) := by
    funext x; simp [mul_inv_rev]
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    g (mdifferentiable_mul_left (g⁻¹)⁻¹ g⁻¹) (mdifferentiable_inv_G (E_G := E_G) (G := G) g) rfl w
  have h2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    g (mdifferentiable_inv_G (E_G := E_G) (G := G) 1) (mdifferentiable_mul_right g⁻¹ g) (by simp) w
  have h3 := congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) F g w) hfun
  exact h1.symm.trans (h3.trans (h2.trans (mfderiv_inv_one _)))

private lemma thetaR_mul_left (g g' : G) (w : TangentSpace 𝓘(ℝ, E_G) g) :
    thetaR E_G (g' * g) (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g' * x) g w) =
      Ad E_G g' (thetaR E_G g w) := by
  unfold thetaR Ad
  have hfun : (fun x : G => x * (g' * g)⁻¹) ∘ (fun x : G => g' * x) =
      (fun y : G => g' * y * g'⁻¹) ∘ (fun x : G => x * g⁻¹) := by
    funext x; simp [mul_assoc]
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    g (mdifferentiable_mul_right (g' * g)⁻¹ (g' * g)) (mdifferentiable_mul_left g' g) rfl w
  have h2 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    g (mdifferentiable_conj g' 1) (mdifferentiable_mul_right g⁻¹ g) (by simp) w
  have h3 := congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) F g w) hfun
  exact h1.symm.trans (h3.trans h2)

private lemma thetaR_mul_right (g k : G) (w : TangentSpace 𝓘(ℝ, E_G) g) :
    thetaR E_G (g * k) (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * k) g w) =
      thetaR E_G g w := by
  unfold thetaR
  have hfun : (fun x : G => x * (g * k)⁻¹) ∘ (fun x : G => x * k) =
      (fun x : G => x * g⁻¹) := by
    funext x; simp [mul_assoc]
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    g (mdifferentiable_mul_right (g * k)⁻¹ (g * k)) (mdifferentiable_mul_right k g) rfl w
  have h3 := congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) F g w) hfun
  exact h1.symm.trans h3

private lemma thetaR_right_fund (g : G) (Y : TangentSpace 𝓘(ℝ, E_G) (1 : G)) :
    thetaR E_G g (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => x * g) 1 Y) = Y := by
  unfold thetaR
  have hfun : (fun x : G => x * g⁻¹) ∘ (fun x : G => x * g) = id := by
    funext x; simp [mul_assoc]
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    (1 : G) (mdifferentiable_mul_right g⁻¹ g) (mdifferentiable_mul_right g 1) (by simp) Y
  have h3 := congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) F 1 Y) hfun
  have hid : mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) id (1 : G) Y = Y := by rw [mfderiv_id]; rfl
  exact h1.symm.trans (h3.trans hid)

private lemma thetaR_left_fund (g : G) (X : TangentSpace 𝓘(ℝ, E_G) (1 : G)) :
    thetaR E_G g (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g * x) 1 X) = Ad E_G g X := by
  unfold thetaR Ad
  have hfun : (fun x : G => x * g⁻¹) ∘ (fun x : G => g * x) =
      (fun x : G => g * x * g⁻¹) := by
    funext x; rfl
  have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
    (1 : G) (mdifferentiable_mul_right g⁻¹ g) (mdifferentiable_mul_left g 1) (by simp) X
  have h3 := congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) F 1 X) hfun
  exact h1.symm.trans h3

omit [IsManifold 𝓘(ℝ, E_P) ∞ P] [LieGroup 𝓘(ℝ, E_H) ∞ H] in
private lemma part4 (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (hιH : ContMDiff 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) ∞ ιH) (conn : CartanConnection (E_G := E_G) PB ιH) :
    (∀ (p : P) (g : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
      omegaQ conn (p, g⁻¹) (u, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) Inv.inv g w) =
        etaJ conn (p, g) (u, w)) ∧
    (∀ (p : P) (g : G) (X : TangentSpace 𝓘(ℝ, E_H) (1 : H)),
      etaJ conn (p, g)
        (mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_P) (fun h => PB.act p h) 1 X,
         mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) (fun h => g * ιH h) 1 X) = 0) ∧
    (∀ (p : P) (g : G) (h : H) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
      etaJ conn (PB.act p h, g * ιH h)
        (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, E_P) (fun p' => PB.act p' h) p u,
         mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun g' => g' * ιH h) g w) =
        etaJ conn (p, g) (u, w)) ∧
    (∀ (p : P) (g g' : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
      etaJ conn (p, g' * g)
        (u, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => g' * x) g w) =
        Ad E_G g' (etaJ conn (p, g) (u, w))) ∧
    (∀ (p : P) (g : G) (Y : TangentSpace 𝓘(ℝ, E_G) (1 : G)),
      etaJ conn (p, g)
        (0, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => x * g) 1 Y) = -Y) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p g u w
    unfold omegaQ etaJ
    dsimp
    rw [inv_inv, thetaL_inv, sub_eq_add_neg]
  · intro p g X
    unfold etaJ
    dsimp
    let dιX : TangentSpace 𝓘(ℝ, E_G) (1 : G) := mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) ιH 1 X
    have hcomp :
        mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) (fun h : H => g * ιH h) 1 X =
          mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x : G => g * x) 1 dιX := by
      exact mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_H)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, E_G))
        (1 : H) (mdifferentiable_mul_left g 1) (hιH.mdifferentiable (by simp) 1) (map_one ιH) X
    have hre : conn.form p (mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_P) (fun h => PB.act p h) 1 X) = dιX :=
      conn.reproduces p X
    rw [hre, hcomp, thetaR_left_fund, sub_self]
  · intro p g h u w
    unfold etaJ
    dsimp
    rw [conn.equivariant p h u, ← Ad_mul, mul_inv_cancel_right, thetaR_mul_right]
  · intro p g g' u w
    unfold etaJ
    dsimp
    rw [Ad_mul, thetaR_mul_left, map_sub]
  · intro p g Y
    unfold etaJ
    change Ad E_G g (conn.form p (0 : TangentSpace 𝓘(ℝ, E_P) p)) -
      thetaR E_G g (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => x * g) 1 Y) = -Y
    rw [map_zero, map_zero, thetaR_right_fund, zero_sub]

private lemma mfderiv_rep_apply_const (ρ : SmoothRep E_G G V) (v : V) (g : G)
    (w : TangentSpace 𝓘(ℝ, E_G) g) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g v)
      (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x : G => ρ.toFun x v) g w) =
      dRep ρ (thetaR E_G g w) (ρ.toFun g v) := by
  let ev : (V →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V (ρ.toFun g v)
  have hfun : (fun x : G => ρ.toFun x v) =
      (fun A : V →L[ℝ] V => ev A) ∘ (ρ.toFun ∘ (fun x : G => x * g⁻¹)) := by
    funext x
    change ρ.toFun x v = ρ.toFun (x * g⁻¹) (ρ.toFun g v)
    rw [← rep_mul, inv_mul_cancel_right]
  have hρ : MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, V →L[ℝ] V) ρ.toFun :=
    ρ.contMDiff_toFun.mdifferentiable (by simp)
  have hev : MDifferentiable 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V) (fun A : V →L[ℝ] V => ev A) :=
    ev.differentiable.mdifferentiable
  have hρr : MDifferentiableAt 𝓘(ℝ, E_G) 𝓘(ℝ, V →L[ℝ] V)
      (ρ.toFun ∘ fun x : G => x * g⁻¹) g :=
    (hρ (g * g⁻¹)).comp g (mdifferentiable_mul_right g⁻¹ g)
  have h1 := mfderiv_comp_apply_of_eq
    (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, V →L[ℝ] V)) (I'' := 𝓘(ℝ, V))
    g (hev (ρ.toFun 1)) hρr (by simp) w
  have h2 := mfderiv_comp_apply_of_eq
    (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, V →L[ℝ] V))
    g (hρ 1) (mdifferentiable_mul_right g⁻¹ g) (by simp) w
  have hev_deriv :
      mfderiv 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V) (fun A : V →L[ℝ] V => ev A) (ρ.toFun 1) = ev := by
    rw [mfderiv_eq_fderiv, ev.fderiv]
  have h0 := congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) F g w) hfun
  have h1' := h1.trans (congrArg
    (mfderiv 𝓘(ℝ, V →L[ℝ] V) 𝓘(ℝ, V) (fun A : V →L[ℝ] V => ev A) (ρ.toFun 1)) h2)
  have h12 := h1'.trans (congrArg (fun L => L (dRep ρ (thetaR E_G g w))) hev_deriv)
  exact h0.trans h12

private lemma dRep_Ad (ρ : SmoothRep E_G G V) (g : G)
    (X : TangentSpace 𝓘(ℝ, E_G) (1 : G)) (v : V) :
    dRep ρ (Ad E_G g X) (ρ.toFun g v) = ρ.toFun g (dRep ρ X v) := by
  have hfun : (fun x : G => ρ.toFun (g * x * g⁻¹) (ρ.toFun g v)) =
      (fun y : V => ρ.toFun g y) ∘ (fun x : G => ρ.toFun x v) := by
    funext x
    change ρ.toFun (g * x * g⁻¹) (ρ.toFun g v) = ρ.toFun g (ρ.toFun x v)
    rw [← rep_mul, mul_assoc, inv_mul_cancel, mul_one, rep_mul]
  have hρ : MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, V →L[ℝ] V) ρ.toFun :=
    ρ.contMDiff_toFun.mdifferentiable (by simp)
  have hleft :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun (g * 1 * g⁻¹) (ρ.toFun g v))
        (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x : G => ρ.toFun (g * x * g⁻¹) (ρ.toFun g v)) 1 X) =
        dRep ρ (Ad E_G g X) (ρ.toFun g v) := by
    have hcomp : (fun x : G => ρ.toFun (g * x * g⁻¹) (ρ.toFun g v)) =
        (fun y : G => ρ.toFun y (ρ.toFun g v)) ∘ (fun x : G => g * x * g⁻¹) := rfl
    have hev : MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun y : G => ρ.toFun y (ρ.toFun g v)) :=
      ((ContinuousLinearMap.apply ℝ V (ρ.toFun g v)).differentiable.mdifferentiable).comp hρ
    have h1 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, E_G)) (I'' := 𝓘(ℝ, V))
      (1 : G) (hev 1) (mdifferentiable_conj g 1) (by simp) X
    have h2 := mfderiv_rep_apply_const ρ (ρ.toFun g v) 1 (Ad E_G g X)
    have hθ : thetaR E_G (1 : G) (Ad E_G g X) = Ad E_G g X := by
      unfold thetaR
      have : (fun x : G => x * (1 : G)⁻¹) = id := by funext x; simp
      rw [this, mfderiv_id]; rfl
    rw [hθ, rep_one] at h2
    have h3 :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun (g * 1 * g⁻¹) (ρ.toFun g v))
          (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x : G => ρ.toFun (g * x * g⁻¹) (ρ.toFun g v)) 1 X) =
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g v)
          (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun y : G => ρ.toFun y (ρ.toFun g v)) 1 (Ad E_G g X)) :=
      h1
    exact h3.trans h2
  have hright :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (ρ.toFun 1 v))
        (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V)
          ((fun y : V => ρ.toFun g y) ∘ (fun x : G => ρ.toFun x v)) 1 X) =
        ρ.toFun g (dRep ρ X v) := by
    have hev : MDifferentiable 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x : G => ρ.toFun x v) :=
      ((ContinuousLinearMap.apply ℝ V v).differentiable.mdifferentiable).comp hρ
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, E_G)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) 1
      ((ρ.toFun g).differentiable.mdifferentiable _) (hev 1) X
    have hlin : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V => ρ.toFun g y) (ρ.toFun 1 v) = ρ.toFun g := by
      rw [mfderiv_eq_fderiv, (ρ.toFun g).fderiv]
    have h2 := mfderiv_rep_apply_const ρ v 1 X
    have hθ : thetaR E_G (1 : G) X = X := by
      unfold thetaR
      have : (fun x : G => x * (1 : G)⁻¹) = id := by funext x; simp
      rw [this, mfderiv_id]; rfl
    rw [hθ] at h2
    have h3 :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (ρ.toFun 1 v))
          (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V)
            ((fun y : V => ρ.toFun g y) ∘ (fun x : G => ρ.toFun x v)) 1 X) =
          ρ.toFun g (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun 1 v)
            (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x : G => ρ.toFun x v) 1 X)) := by
      rw [h1, hlin]
      rfl
    rw [h3, h2, rep_one]
  have hEq :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun (g * 1 * g⁻¹) (ρ.toFun g v))
        (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun x : G => ρ.toFun (g * x * g⁻¹) (ρ.toFun g v)) 1 X) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (ρ.toFun 1 v))
        (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V)
          ((fun y : V => ρ.toFun g y) ∘ (fun x : G => ρ.toFun x v)) 1 X) := by
    exact congrArg (fun F => mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) F 1 X) hfun
  rw [← hleft, hEq, hright]

omit [IsManifold 𝓘(ℝ, E_P) ∞ P] [LieGroup 𝓘(ℝ, E_H) ∞ H] in
private lemma part5 (PB : PrincipalHBundle E_P E_H M P H) (ιH : H →* G)
    (conn : CartanConnection (E_G := E_G) PB ιH) (ρ : SmoothRep E_G G V)
    (f : P → V) (hf : ContMDiff 𝓘(ℝ, E_P) 𝓘(ℝ, V) ∞ f)
    (p : P) (g : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g) :
    tractorDeriv2 conn ρ (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) (u, w) =
      ρ.toFun g (tractorDeriv1 conn ρ f p u) := by
  unfold tractorDeriv2 tractorDeriv1 etaJ
  have hF_diff : MDifferentiableAt (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V)
      (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) := by
    have h1 : MDifferentiableAt (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V →L[ℝ] V)
        (fun x : P × G => ρ.toFun x.2) (p, g) :=
      (ρ.contMDiff_toFun.mdifferentiable (by simp) g).comp (p, g) mdifferentiableAt_snd
    have h2 : MDifferentiableAt (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V)
        (fun x : P × G => f x.1) (p, g) :=
      (hf.mdifferentiable (by simp) p).comp (p, g) mdifferentiableAt_fst
    have happ : MDifferentiable 𝓘(ℝ, (V →L[ℝ] V) × V) 𝓘(ℝ, V)
        (fun q : (V →L[ℝ] V) × V => q.1 q.2) :=
      (differentiable_fst.clm_apply differentiable_snd).mdifferentiable
    exact (happ (ρ.toFun g, f p)).comp (p, g) (h1.prodMk_space h2)
  let vw : TangentSpace (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) (p, g) := (u, w)
  have hsplit := mfderiv_prod_eq_add_apply (v := vw) hF_diff
  have hdp :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (f p))
        (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, V) (fun z : P => ρ.toFun g (f z)) p u) =
        ρ.toFun g (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
          (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, V) f p u)) := by
    have hcomp : (fun z : P => ρ.toFun g (f z)) = (fun y : V => ρ.toFun g y) ∘ f := rfl
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, E_P)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, V)) p
      ((ρ.toFun g).differentiable.mdifferentiable _) (hf.mdifferentiable (by simp) p) u
    have hlin : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun y : V => ρ.toFun g y) (f p) = ρ.toFun g := by
      rw [mfderiv_eq_fderiv, (ρ.toFun g).fderiv]
    rw [hcomp, h1, hlin]
    rfl
  have hsplitV :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (f p))
        (mfderiv (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V)
          (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) vw) =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (f p))
        (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, V) (fun z : P => ρ.toFun g (f z)) p u) +
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (f p))
        (mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, V) (fun z : G => ρ.toFun z (f p)) g w) := by
    rw [hsplit, map_add]
  change NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ.toFun g (f p))
      (mfderiv (𝓘(ℝ, E_P).prod 𝓘(ℝ, E_G)) 𝓘(ℝ, V)
        (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) vw) +
      dRep ρ (Ad E_G g (conn.form p u) - thetaR E_G g w) (ρ.toFun g (f p)) =
    ρ.toFun g (NormedSpace.fromTangentSpace (𝕜 := ℝ) (f p)
      (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, V) f p u) + dRep ρ (conn.form p u) (f p))
  rw [hsplitV, hdp, mfderiv_rep_apply_const]
  rw [map_sub, sub_apply, dRep_Ad]
  rw [map_add]
  abel

end ConnectionProofs

theorem main_proof :
    ∀ {E_P E_G E_H V : Type}
      [NormedAddCommGroup E_P] [NormedSpace ℝ E_P]
      [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
      [NormedAddCommGroup E_H] [NormedSpace ℝ E_H]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      {M P G H : Type}
      [TopologicalSpace P] [ChartedSpace E_P P] [IsManifold 𝓘(ℝ, E_P) ∞ P]
      [TopologicalSpace G] [ChartedSpace E_G G] [Group G] [LieGroup 𝓘(ℝ, E_G) ∞ G]
      [TopologicalSpace H] [ChartedSpace E_H H] [Group H] [LieGroup 𝓘(ℝ, E_H) ∞ H]
      (PB : PrincipalHBundle E_P E_H M P H)
      (ιH : H →* G),
      Function.Injective ιH →
      ContMDiff 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) ∞ ιH →
      ∀ (conn : CartanConnection (E_G := E_G) PB ιH) (ρ : SmoothRep E_G G V),
        ((∀ j : JetBundle PB ιH, extProj (invIso PB ιH j) = jetProjM j) ∧
         (∀ (g : G) (j : JetBundle PB ιH),
           invIso PB ιH (jetAct g j) = extAct (invIso PB ιH j) g⁻¹)) ∧
        (∃ (eJQ : TractorJet PB ιH ρ ≃ TractorQG PB ιH ρ)
           (eQP : TractorQG PB ιH ρ ≃ TractorPH PB ιH ρ),
          (∀ j v, eJQ (tractorJetMk PB ιH ρ j v) = tractorQGMk PB ιH ρ (invIso PB ιH j) v) ∧
          (∀ p g v, eQP (tractorQGMk PB ιH ρ (extMk PB ιH p g) v) =
            tractorPHMk PB ιH ρ p (ρ.toFun g v)) ∧
          (∀ t, tractorQGProj (eJQ t) = tractorJetProj t) ∧
          (∀ t, tractorPHProj (eQP t) = tractorQGProj t) ∧
          (∀ m : M,
            ∃ (eF : { t : TractorJet PB ιH ρ // tractorJetProj t = m } ≃
                    JetEquivFiber PB ιH ρ m),
              (∀ p g v (hm : PB.proj p = m),
                (eF ⟨tractorJetMk PB ιH ρ (jetMk PB ιH p g) v, hm⟩).1
                  ⟨jetMk PB ιH p g, hm⟩ = v) ∧
              (∀ j₀ : JetFiber PB ιH m,
                ∃ eV : JetEquivFiber PB ιH ρ m ≃ₗ[ℝ] V,
                  ∀ φ, eV φ = φ.1 j₀))) ∧
        (∃ eSec : HEquivSec PB ιH ρ ≃ₗ[ℝ] GEquivJetSec PB ιH ρ,
          (∀ f p g, (eSec f).1 (jetMk PB ιH p g) = ρ.toFun g (f.1 p)) ∧
          (∀ F p, (eSec.symm F).1 p = F.1 (jetMk PB ιH p 1))) ∧
        ((∀ (p : P) (g : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            omegaQ conn (p, g⁻¹) (u, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) Inv.inv g w) =
              etaJ conn (p, g) (u, w)) ∧
         (∀ (p : P) (g : G) (X : TangentSpace 𝓘(ℝ, E_H) (1 : H)),
            etaJ conn (p, g)
              (mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_P) (fun h => PB.act p h) 1 X,
               mfderiv 𝓘(ℝ, E_H) 𝓘(ℝ, E_G) (fun h => g * ιH h) 1 X) = 0) ∧
         (∀ (p : P) (g : G) (h : H) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            etaJ conn (PB.act p h, g * ιH h)
              (mfderiv 𝓘(ℝ, E_P) 𝓘(ℝ, E_P) (fun p' => PB.act p' h) p u,
               mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun g' => g' * ιH h) g w) =
              etaJ conn (p, g) (u, w)) ∧
         (∀ (p : P) (g g' : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            etaJ conn (p, g' * g)
              (u, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => g' * x) g w) =
              Ad E_G g' (etaJ conn (p, g) (u, w))) ∧
         (∀ (p : P) (g : G) (Y : TangentSpace 𝓘(ℝ, E_G) (1 : G)),
            etaJ conn (p, g)
              (0, mfderiv 𝓘(ℝ, E_G) 𝓘(ℝ, E_G) (fun x => x * g) 1 Y) = -Y)) ∧
        (∀ (f : P → V), ContMDiff 𝓘(ℝ, E_P) 𝓘(ℝ, V) ∞ f →
          ∀ (p : P) (g : G) (u : TangentSpace 𝓘(ℝ, E_P) p) (w : TangentSpace 𝓘(ℝ, E_G) g),
            tractorDeriv2 conn ρ (fun x : P × G => ρ.toFun x.2 (f x.1)) (p, g) (u, w) =
              ρ.toFun g (tractorDeriv1 conn ρ f p u)) ∧
        ((∃ eCoset : CosetEquivMaps ιH ρ ≃ₗ[ℝ] HInvariants ιH ρ,
            ∀ ψ, (eCoset ψ).1 = ψ.1 (QuotientGroup.mk (1 : G))) ∧
         (Function.Surjective (fun ψ : CosetEquivMaps ιH ρ => ψ.1 (QuotientGroup.mk (1 : G))) ↔
            ∀ (h : H) (v : V), ρ.toFun (ιH h) v = v)) := by
  intro E_P E_G E_H V _ _ _ _ _ _ _ _ M P G H _ _ _ _ _ _ _ _ _ _ _ PB ιH _ hιH conn ρ
  exact ⟨part1 PB ιH, part2 PB ιH ρ, part3 PB ιH ρ, part4 PB ιH hιH conn,
    fun f hf p g u w => part5 PB ιH conn ρ f hf p g u w, part6 ιH ρ⟩

end OMA_mo_401724_Proof

theorem OMA.solution : type_of% @OMA.S_mo_401724.main :=
  OMA_mo_401724_Proof.main_proof
