import OMAStatements.S_mo_275294
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace MO275294

open OMA.S_mo_275294

/-! ### Section 1: Base change of a `twoChartGlue` scheme -/

private lemma twoChartGlue_ι_glueHom {U₀ U₁ V S : Scheme.{0}}
    (f₀ : V ⟶ U₀) (f₁ : V ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (t : V ⟶ V) (ht : t ≫ t = 𝟙 V)
    (g₀ : U₀ ⟶ S) (g₁ : U₁ ⟶ S) (hg : f₀ ≫ g₀ = t ≫ f₁ ≫ g₁) (b : Bool) :
    (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι b ≫ twoChartGlueHom f₀ f₁ t ht g₀ g₁ hg =
      match b with | false => g₀ | true => g₁ := by
  unfold twoChartGlueHom
  dsimp only
  cases b
  · exact Scheme.Cover.ι_glueMorphisms
      (twoChartGlue U₀ U₁ V f₀ f₁ t ht).openCover
      (fun b => match b with | false => g₀ | true => g₁) _ false
  · exact Scheme.Cover.ι_glueMorphisms
      (twoChartGlue U₀ U₁ V f₀ f₁ t ht).openCover
      (fun b => match b with | false => g₀ | true => g₁) _ true

private lemma twoChartGlue_glue_eq {U₀ U₁ V : Scheme.{0}}
    (f₀ : V ⟶ U₀) (f₁ : V ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (t : V ⟶ V) (ht : t ≫ t = 𝟙 V) :
    f₀ ≫ (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι false =
      t ≫ f₁ ≫ (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι true := by
  have h := (twoChartGlue U₀ U₁ V f₀ f₁ t ht).glue_condition false true
  simpa only [twoChartGlue, Category.assoc] using h.symm

private lemma twoChartGlue_hom_ext {U₀ U₁ V Y : Scheme.{0}}
    (f₀ : V ⟶ U₀) (f₁ : V ⟶ U₁) [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    (t : V ⟶ V) (ht : t ≫ t = 𝟙 V)
    {g h : (twoChartGlue U₀ U₁ V f₀ f₁ t ht).glued ⟶ Y}
    (h₀ : (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι false ≫ g =
      (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι false ≫ h)
    (h₁ : (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι true ≫ g =
      (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι true ≫ h) :
    g = h := by
  apply (twoChartGlue U₀ U₁ V f₀ f₁ t ht).openCover.hom_ext
  intro b
  cases b
  · exact h₀
  · exact h₁

private noncomputable def twoChartBaseChangeIso
    {S S' U₀ U₁ V U₀' U₁' V' : Scheme.{0}} {s : S' ⟶ S}
    {f₀ : V ⟶ U₀} {f₁ : V ⟶ U₁} [IsOpenImmersion f₀] [IsOpenImmersion f₁]
    {t : V ⟶ V} {ht : t ≫ t = 𝟙 V}
    {f₀' : V' ⟶ U₀'} {f₁' : V' ⟶ U₁'} [IsOpenImmersion f₀'] [IsOpenImmersion f₁']
    {t' : V' ⟶ V'} {ht' : t' ≫ t' = 𝟙 V'}
    {π₀ : U₀ ⟶ S} {π₁ : U₁ ⟶ S} {hπ : f₀ ≫ π₀ = t ≫ f₁ ≫ π₁}
    {π₀' : U₀' ⟶ S'} {π₁' : U₁' ⟶ S'} {hπ' : f₀' ≫ π₀' = t' ≫ f₁' ≫ π₁'}
    {p₀ : U₀' ⟶ U₀} {p₁ : U₁' ⟶ U₁} {pV : V' ⟶ V}
    (hp₀ : IsPullback p₀ π₀' π₀ s)
    (hp₁ : IsPullback p₁ π₁' π₁ s)
    (hpV₀ : IsPullback pV f₀' f₀ p₀)
    (hpV₁ : IsPullback pV f₁' f₁ p₁)
    (htp : t' ≫ pV = pV ≫ t) :
    { e : (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').glued ≅
        pullback (twoChartGlueHom f₀ f₁ t ht π₀ π₁ hπ) s //
      e.hom ≫ pullback.snd _ _ = twoChartGlueHom f₀' f₁' t' ht' π₀' π₁' hπ' } := by
  let ι₀ : U₀ ⟶ (twoChartGlue U₀ U₁ V f₀ f₁ t ht).glued :=
    (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι false
  let ι₁ : U₁ ⟶ (twoChartGlue U₀ U₁ V f₀ f₁ t ht).glued :=
    (twoChartGlue U₀ U₁ V f₀ f₁ t ht).ι true
  let ι₀' : U₀' ⟶ (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').glued :=
    (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').ι false
  let ι₁' : U₁' ⟶ (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').glued :=
    (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').ι true
  let π := twoChartGlueHom f₀ f₁ t ht π₀ π₁ hπ
  let π' := twoChartGlueHom f₀' f₁' t' ht' π₀' π₁' hπ'
  have hι₀π : ι₀ ≫ π = π₀ := twoChartGlue_ι_glueHom f₀ f₁ t ht π₀ π₁ hπ false
  have hι₁π : ι₁ ≫ π = π₁ := twoChartGlue_ι_glueHom f₀ f₁ t ht π₀ π₁ hπ true
  have hι₀'π' : ι₀' ≫ π' = π₀' := twoChartGlue_ι_glueHom f₀' f₁' t' ht' π₀' π₁' hπ' false
  have hι₁'π' : ι₁' ≫ π' = π₁' := twoChartGlue_ι_glueHom f₀' f₁' t' ht' π₀' π₁' hπ' true
  have hglue : f₀ ≫ ι₀ = t ≫ f₁ ≫ ι₁ := twoChartGlue_glue_eq f₀ f₁ t ht
  have hglue' : f₀' ≫ ι₀' = t' ≫ f₁' ≫ ι₁' := twoChartGlue_glue_eq f₀' f₁' t' ht'
  have hg_p : f₀' ≫ (p₀ ≫ ι₀) = t' ≫ f₁' ≫ (p₁ ≫ ι₁) := by
    rw [← Category.assoc, ← hpV₀.w, Category.assoc, hglue,
      ← Category.assoc, ← Category.assoc, ← htp, Category.assoc t', hpV₁.w, Category.assoc,
      Category.assoc]
  let p := twoChartGlueHom f₀' f₁' t' ht' (p₀ ≫ ι₀) (p₁ ≫ ι₁) hg_p
  have hι₀'p : ι₀' ≫ p = p₀ ≫ ι₀ := twoChartGlue_ι_glueHom f₀' f₁' t' ht' _ _ hg_p false
  have hι₁'p : ι₁' ≫ p = p₁ ≫ ι₁ := twoChartGlue_ι_glueHom f₀' f₁' t' ht' _ _ hg_p true
  have hpπ : p ≫ π = π' ≫ s := by
    apply twoChartGlue_hom_ext f₀' f₁' t' ht'
    · change (ι₀' ≫ p) ≫ π = (ι₀' ≫ π') ≫ s
      rw [hι₀'p, Category.assoc, hι₀π, hι₀'π', hp₀.w]
    · change (ι₁' ≫ p) ≫ π = (ι₁' ≫ π') ≫ s
      rw [hι₁'p, Category.assoc, hι₁π, hι₁'π', hp₁.w]
  let φ : (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').glued ⟶ pullback π s := pullback.lift p π' hpπ
  let 𝒰 : (pullback π s).OpenCover :=
    (twoChartGlue U₀ U₁ V f₀ f₁ t ht).openCover.pullback₁ (pullback.fst π s)
  let q₀ : pullback (pullback.fst π s) ι₀ ⟶ U₀' :=
    hp₀.lift
      (pullback.snd (pullback.fst π s) ι₀)
      (pullback.fst (pullback.fst π s) ι₀ ≫ pullback.snd π s)
      (by
        rw [← hι₀π, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
          Category.assoc])
  let q₁ : pullback (pullback.fst π s) ι₁ ⟶ U₁' :=
    hp₁.lift
      (pullback.snd (pullback.fst π s) ι₁)
      (pullback.fst (pullback.fst π s) ι₁ ≫ pullback.snd π s)
      (by
        rw [← hι₁π, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
          Category.assoc])
  let wMap : ∀ b : 𝒰.I₀, 𝒰.X b ⟶ (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').glued := fun b =>
    match b with
    | false => (q₀ : 𝒰.X false ⟶ U₀') ≫ ι₀'
    | true => (q₁ : 𝒰.X true ⟶ U₁') ≫ ι₁'
  have hq_glue : ∀ (i j : 𝒰.I₀),
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ wMap i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ wMap j := by
    intro i j
    let D := twoChartGlue U₀ U₁ V f₀ f₁ t ht
    let fi : pullback (pullback.fst π s) (D.ι i) ⟶ pullback π s := pullback.fst _ _
    let fj : pullback (pullback.fst π s) (D.ι j) ⟶ pullback π s := pullback.fst _ _
    let a : pullback fi fj ⟶ D.U i :=
      pullback.fst fi fj ≫ pullback.snd (pullback.fst π s) (D.ι i)
    let b : pullback fi fj ⟶ D.U j :=
      pullback.snd fi fj ≫ pullback.snd (pullback.fst π s) (D.ι j)
    have hab : a ≫ D.ι i = b ≫ D.ι j := by
      dsimp only [a, b, fi, fj]
      rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
        ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ pullback.fst π s) (pullback.condition (f := pullback.fst (pullback.fst π s) (D.ι i))
        (g := pullback.fst (pullback.fst π s) (D.ι j)))
    let hV_eq := (D.vPullbackConeIsLimit i j).lift (PullbackCone.mk a b hab)
    have hVa : hV_eq ≫ D.f i j = a := (D.vPullbackConeIsLimit i j).fac _ .left
    have hVb : hV_eq ≫ D.t i j ≫ D.f j i = b := (D.vPullbackConeIsLimit i j).fac _ .right
    have hsnd_eq :
        pullback.fst fi fj ≫ pullback.fst (pullback.fst π s) (D.ι i) ≫ pullback.snd π s =
        pullback.snd fi fj ≫ pullback.fst (pullback.fst π s) (D.ι j) ≫ pullback.snd π s := by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ pullback.snd π s) (pullback.condition (f := fi) (g := fj))
    have hq0_p0 : q₀ ≫ p₀ = pullback.snd (pullback.fst π s) ι₀ := hp₀.lift_fst _ _ _
    have hq1_p1 : q₁ ≫ p₁ = pullback.snd (pullback.fst π s) ι₁ := hp₁.lift_fst _ _ _
    have hq0_π0 : q₀ ≫ π₀' = pullback.fst (pullback.fst π s) ι₀ ≫ pullback.snd π s :=
      hp₀.lift_snd _ _ _
    have hq1_π1 : q₁ ≫ π₁' = pullback.fst (pullback.fst π s) ι₁ ≫ pullback.snd π s :=
      hp₁.lift_snd _ _ _
    cases i <;> cases j
    · have ha_eq : a = b := by
        have h1 : hV_eq = a := (Category.comp_id hV_eq).symm.trans hVa
        have h2 : hV_eq = b :=
          (Category.comp_id hV_eq).symm.trans
            ((congrArg (hV_eq ≫ ·) (Category.comp_id (𝟙 U₀))).symm.trans hVb)
        exact h1.symm.trans h2
      have hq_eq : pullback.fst fi fj ≫ q₀ = pullback.snd fi fj ≫ q₀ :=
        hp₀.hom_ext
          ((Category.assoc (pullback.fst fi fj) q₀ p₀).trans
            ((congrArg (pullback.fst fi fj ≫ ·) hq0_p0).trans
              (ha_eq.trans ((congrArg (pullback.snd fi fj ≫ ·) hq0_p0).symm.trans
                (Category.assoc (pullback.snd fi fj) q₀ p₀).symm))))
          ((Category.assoc (pullback.fst fi fj) q₀ π₀').trans
            ((congrArg (pullback.fst fi fj ≫ ·) hq0_π0).trans
              (hsnd_eq.trans ((congrArg (pullback.snd fi fj ≫ ·) hq0_π0).symm.trans
                (Category.assoc (pullback.snd fi fj) q₀ π₀').symm))))
      exact congrArg (· ≫ ι₀') hq_eq
    · have hVa' : hV_eq ≫ f₀ = a := hVa
      have hVb' : hV_eq ≫ t ≫ f₁ = b := hVb
      let wV : pullback fi fj ⟶ V' :=
        hpV₀.lift hV_eq (pullback.fst fi fj ≫ q₀)
          (hVa'.trans ((congrArg (pullback.fst fi fj ≫ ·) hq0_p0).symm.trans
            (Category.assoc (pullback.fst fi fj) q₀ p₀).symm))
      have hw0 : wV ≫ pV = hV_eq := hpV₀.lift_fst _ _ _
      have hw1 : wV ≫ f₀' = pullback.fst fi fj ≫ q₀ := hpV₀.lift_snd _ _ _
      have hw2 : wV ≫ t' ≫ f₁' = pullback.snd fi fj ≫ q₁ := by
        apply hp₁.hom_ext
        · have hl : (wV ≫ t' ≫ f₁') ≫ p₁ = b :=
            (calc (wV ≫ t' ≫ f₁') ≫ p₁
                = wV ≫ t' ≫ (f₁' ≫ p₁) := by simp only [Category.assoc]
              _ = wV ≫ t' ≫ (pV ≫ f₁) := by rw [← hpV₁.w]
              _ = wV ≫ (t' ≫ pV) ≫ f₁ := by simp only [Category.assoc]
              _ = wV ≫ (pV ≫ t) ≫ f₁ := by rw [htp]
              _ = (wV ≫ pV) ≫ t ≫ f₁ := by simp only [Category.assoc]).trans
              ((congrArg (· ≫ t ≫ f₁) hw0).trans hVb')
          exact hl.trans ((congrArg (pullback.snd fi fj ≫ ·) hq1_p1).symm.trans
            (Category.assoc (pullback.snd fi fj) q₁ p₁).symm)
        · have hl : (wV ≫ t' ≫ f₁') ≫ π₁' = (pullback.fst fi fj ≫ q₀) ≫ π₀' := by
            calc (wV ≫ t' ≫ f₁') ≫ π₁'
                = wV ≫ (t' ≫ f₁' ≫ π₁') := by simp only [Category.assoc]
              _ = wV ≫ (f₀' ≫ π₀') := by rw [← hπ']
              _ = (wV ≫ f₀') ≫ π₀' := by simp only [Category.assoc]
              _ = (pullback.fst fi fj ≫ q₀) ≫ π₀' := by rw [hw1]
          exact hl.trans ((Category.assoc (pullback.fst fi fj) q₀ π₀').trans
            ((congrArg (pullback.fst fi fj ≫ ·) hq0_π0).trans
              (hsnd_eq.trans ((congrArg (pullback.snd fi fj ≫ ·) hq1_π1).symm.trans
                (Category.assoc (pullback.snd fi fj) q₁ π₁').symm))))
      calc (pullback.fst fi fj ≫ q₀) ≫ ι₀'
          = (wV ≫ f₀') ≫ ι₀' := by rw [hw1]
        _ = wV ≫ (f₀' ≫ ι₀') := Category.assoc _ _ _
        _ = wV ≫ (t' ≫ f₁' ≫ ι₁') := by rw [hglue']
        _ = (wV ≫ t' ≫ f₁') ≫ ι₁' := by simp only [Category.assoc]
        _ = (pullback.snd fi fj ≫ q₁) ≫ ι₁' := by rw [hw2]
    · have hVa' : hV_eq ≫ f₁ = a := hVa
      have hVb' : hV_eq ≫ t ≫ f₀ = b := hVb
      let wV : pullback fi fj ⟶ V' :=
        hpV₁.lift hV_eq (pullback.fst fi fj ≫ q₁)
          (hVa'.trans ((congrArg (pullback.fst fi fj ≫ ·) hq1_p1).symm.trans
            (Category.assoc (pullback.fst fi fj) q₁ p₁).symm))
      have hw0 : wV ≫ pV = hV_eq := hpV₁.lift_fst _ _ _
      have hw1 : wV ≫ f₁' = pullback.fst fi fj ≫ q₁ := hpV₁.lift_snd _ _ _
      have hw2 : wV ≫ t' ≫ f₀' = pullback.snd fi fj ≫ q₀ := by
        apply hp₀.hom_ext
        · have hl : (wV ≫ t' ≫ f₀') ≫ p₀ = b :=
            (calc (wV ≫ t' ≫ f₀') ≫ p₀
                = wV ≫ t' ≫ (f₀' ≫ p₀) := by simp only [Category.assoc]
              _ = wV ≫ t' ≫ (pV ≫ f₀) := by rw [← hpV₀.w]
              _ = wV ≫ (t' ≫ pV) ≫ f₀ := by simp only [Category.assoc]
              _ = wV ≫ (pV ≫ t) ≫ f₀ := by rw [htp]
              _ = (wV ≫ pV) ≫ t ≫ f₀ := by simp only [Category.assoc]).trans
              ((congrArg (· ≫ t ≫ f₀) hw0).trans hVb')
          exact hl.trans ((congrArg (pullback.snd fi fj ≫ ·) hq0_p0).symm.trans
            (Category.assoc (pullback.snd fi fj) q₀ p₀).symm)
        · have hrev : f₁' ≫ π₁' = t' ≫ f₀' ≫ π₀' := by
            rw [hπ', ← Category.assoc, ← Category.assoc, ht', Category.id_comp]
          have hl : (wV ≫ t' ≫ f₀') ≫ π₀' = (pullback.fst fi fj ≫ q₁) ≫ π₁' := by
            calc (wV ≫ t' ≫ f₀') ≫ π₀'
                = wV ≫ (t' ≫ f₀' ≫ π₀') := by simp only [Category.assoc]
              _ = wV ≫ (f₁' ≫ π₁') := by rw [← hrev]
              _ = (wV ≫ f₁') ≫ π₁' := by simp only [Category.assoc]
              _ = (pullback.fst fi fj ≫ q₁) ≫ π₁' := by rw [hw1]
          exact hl.trans ((Category.assoc (pullback.fst fi fj) q₁ π₁').trans
            ((congrArg (pullback.fst fi fj ≫ ·) hq1_π1).trans
              (hsnd_eq.trans ((congrArg (pullback.snd fi fj ≫ ·) hq0_π0).symm.trans
                (Category.assoc (pullback.snd fi fj) q₀ π₀').symm))))
      have hrev_ι : f₁' ≫ ι₁' = t' ≫ f₀' ≫ ι₀' := by
        rw [hglue', ← Category.assoc, ← Category.assoc, ht', Category.id_comp]
      calc (pullback.fst fi fj ≫ q₁) ≫ ι₁'
          = (wV ≫ f₁') ≫ ι₁' := by rw [hw1]
        _ = wV ≫ (f₁' ≫ ι₁') := Category.assoc _ _ _
        _ = wV ≫ (t' ≫ f₀' ≫ ι₀') := by rw [hrev_ι]
        _ = (wV ≫ t' ≫ f₀') ≫ ι₀' := by simp only [Category.assoc]
        _ = (pullback.snd fi fj ≫ q₀) ≫ ι₀' := by rw [hw2]
    · have ha_eq : a = b := by
        have h1 : hV_eq = a := (Category.comp_id hV_eq).symm.trans hVa
        have h2 : hV_eq = b :=
          (Category.comp_id hV_eq).symm.trans
            ((congrArg (hV_eq ≫ ·) (Category.comp_id (𝟙 U₁))).symm.trans hVb)
        exact h1.symm.trans h2
      have hq_eq : pullback.fst fi fj ≫ q₁ = pullback.snd fi fj ≫ q₁ :=
        hp₁.hom_ext
          ((Category.assoc (pullback.fst fi fj) q₁ p₁).trans
            ((congrArg (pullback.fst fi fj ≫ ·) hq1_p1).trans
              (ha_eq.trans ((congrArg (pullback.snd fi fj ≫ ·) hq1_p1).symm.trans
                (Category.assoc (pullback.snd fi fj) q₁ p₁).symm))))
          ((Category.assoc (pullback.fst fi fj) q₁ π₁').trans
            ((congrArg (pullback.fst fi fj ≫ ·) hq1_π1).trans
              (hsnd_eq.trans ((congrArg (pullback.snd fi fj ≫ ·) hq1_π1).symm.trans
                (Category.assoc (pullback.snd fi fj) q₁ π₁').symm))))
      exact congrArg (· ≫ ι₁') hq_eq
  let ψ : pullback π s ⟶ (twoChartGlue U₀' U₁' V' f₀' f₁' t' ht').glued :=
    𝒰.glueMorphisms wMap hq_glue
  refine ⟨⟨φ, ψ, ?_, ?_⟩, pullback.lift_snd p π' hpπ⟩
  · apply twoChartGlue_hom_ext f₀' f₁' t' ht'
    · let l₀ : U₀' ⟶ pullback (pullback.fst π s) ι₀ :=
        pullback.lift (ι₀' ≫ φ) p₀ (by simp only [φ, Category.assoc, pullback.lift_fst, hι₀'p])
      have hfac : ι₀' ≫ φ = l₀ ≫ 𝒰.f false := (pullback.lift_fst _ _ _).symm
      rw [Category.comp_id]
      calc (ι₀' ≫ φ) ≫ ψ = (l₀ ≫ 𝒰.f false) ≫ ψ := congrArg (· ≫ ψ) hfac
        _ = l₀ ≫ (𝒰.f false ≫ ψ) := Category.assoc _ _ _
        _ = l₀ ≫ (q₀ ≫ ι₀') := congrArg (l₀ ≫ ·) (Scheme.Cover.ι_glueMorphisms 𝒰 wMap hq_glue false)
        _ = (l₀ ≫ q₀) ≫ ι₀' := (Category.assoc _ _ _).symm
        _ = ι₀' := by
            have hq_id : l₀ ≫ q₀ = 𝟙 U₀' :=
              hp₀.hom_ext
                (by rw [Category.assoc, hp₀.lift_fst, pullback.lift_snd, Category.id_comp])
                (by rw [Category.assoc, hp₀.lift_snd, pullback.lift_fst_assoc, Category.assoc,
                  pullback.lift_snd, hι₀'π', Category.id_comp])
            rw [hq_id, Category.id_comp]
    · let l₁ : U₁' ⟶ pullback (pullback.fst π s) ι₁ :=
        pullback.lift (ι₁' ≫ φ) p₁ (by simp only [φ, Category.assoc, pullback.lift_fst, hι₁'p])
      have hfac : ι₁' ≫ φ = l₁ ≫ 𝒰.f true := (pullback.lift_fst _ _ _).symm
      rw [Category.comp_id]
      calc (ι₁' ≫ φ) ≫ ψ = (l₁ ≫ 𝒰.f true) ≫ ψ := congrArg (· ≫ ψ) hfac
        _ = l₁ ≫ (𝒰.f true ≫ ψ) := Category.assoc _ _ _
        _ = l₁ ≫ (q₁ ≫ ι₁') := congrArg (l₁ ≫ ·) (Scheme.Cover.ι_glueMorphisms 𝒰 wMap hq_glue true)
        _ = (l₁ ≫ q₁) ≫ ι₁' := (Category.assoc _ _ _).symm
        _ = ι₁' := by
            have hq_id : l₁ ≫ q₁ = 𝟙 U₁' :=
              hp₁.hom_ext
                (by rw [Category.assoc, hp₁.lift_fst, pullback.lift_snd, Category.id_comp])
                (by rw [Category.assoc, hp₁.lift_snd, pullback.lift_fst_assoc, Category.assoc,
                  pullback.lift_snd, hι₁'π', Category.id_comp])
            rw [hq_id, Category.id_comp]
  · apply 𝒰.hom_ext
    intro b
    rw [Category.comp_id, ← Category.assoc, Scheme.Cover.ι_glueMorphisms]
    apply pullback.hom_ext
    · cases b
      · change ((q₀ ≫ ι₀') ≫ pullback.lift p π' hpπ) ≫ pullback.fst π s =
          pullback.fst (pullback.fst π s) ι₀ ≫ pullback.fst π s
        rw [Category.assoc, pullback.lift_fst, Category.assoc, hι₀'p, ← Category.assoc, hp₀.lift_fst]
        exact pullback.condition.symm
      · change ((q₁ ≫ ι₁') ≫ pullback.lift p π' hpπ) ≫ pullback.fst π s =
          pullback.fst (pullback.fst π s) ι₁ ≫ pullback.fst π s
        rw [Category.assoc, pullback.lift_fst, Category.assoc, hι₁'p, ← Category.assoc, hp₁.lift_fst]
        exact pullback.condition.symm
    · cases b
      · change ((q₀ ≫ ι₀') ≫ pullback.lift p π' hpπ) ≫ pullback.snd π s =
          pullback.fst (pullback.fst π s) ι₀ ≫ pullback.snd π s
        rw [Category.assoc, pullback.lift_snd, Category.assoc, hι₀'π', hp₀.lift_snd]
      · change ((q₁ ≫ ι₁') ≫ pullback.lift p π' hpπ) ≫ pullback.snd π s =
          pullback.fst (pullback.fst π s) ι₁ ≫ pullback.snd π s
        rw [Category.assoc, pullback.lift_snd, Category.assoc, hι₁'π', hp₁.lift_snd]

/-! ### Section 2: Tensor-product pullback helpers and base change for `P1`, `Conic` -/

private lemma isPullback_spec_of_ringEquiv {R A B C : Type 0}
    [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B]
    (e : A ⊗[R] B ≃+* C) (φ : A →+* C) (ψ : B →+* C)
    (hφ : ∀ a, φ a = e (a ⊗ₜ[R] 1)) (hψ : ∀ b, ψ b = e (1 ⊗ₜ[R] b)) :
    IsPullback
      (Spec.map (CommRingCat.ofHom φ))
      (Spec.map (CommRingCat.ofHom ψ))
      (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
  let iso : Spec (CommRingCat.of C) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
        (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
    Scheme.Spec.mapIso e.toCommRingCatIso.op ≪≫
      (pullbackSpecIso (CommRingCat.of R) (CommRingCat.of A) (CommRingCat.of B)).symm
  have hfst : iso.hom ≫ pullback.fst _ _ = Spec.map (CommRingCat.ofHom φ) := by
    simp only [iso, Iso.trans_hom, Category.assoc]
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (pullbackSpecIso (CommRingCat.of R) (CommRingCat.of A) (CommRingCat.of B)).inv ≫
        pullback.fst _ _ = Spec.map (CommRingCat.ofHom φ)
    rw [pullbackSpecIso_inv_fst, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; ext a
    exact (hφ a).symm
  have hsnd : iso.hom ≫ pullback.snd _ _ = Spec.map (CommRingCat.ofHom ψ) := by
    simp only [iso, Iso.trans_hom, Category.assoc]
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      (pullbackSpecIso (CommRingCat.of R) (CommRingCat.of A) (CommRingCat.of B)).inv ≫
        pullback.snd _ _ = Spec.map (CommRingCat.ofHom ψ)
    rw [pullbackSpecIso_inv_snd, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; ext b
    exact (hψ b).symm
  exact IsPullback.of_iso (IsPullback.of_hasPullback _ _) iso.symm
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← hfst, Iso.inv_hom_id_assoc])
    (by rw [Iso.symm_hom, Iso.refl_hom, Category.comp_id, ← hsnd, Iso.inv_hom_id_assoc])
    (by simp) (by simp)

private lemma isPullback_spec_away {A B : Type 0} [CommRing A] [CommRing B]
    (g : A →+* B) (f : A) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (IsLocalization.Away.lift (S := Localization.Away f) (P := Localization.Away (g f)) f
          (g := (algebraMap B (Localization.Away (g f))).comp g)
          (IsLocalization.Away.algebraMap_isUnit (g f)))))
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away (g f)))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f))))
      (Spec.map (CommRingCat.ofHom g)) := by
  letI : Algebra A B := g.toAlgebra
  let locMap : Localization.Away f →+* Localization.Away (g f) :=
    IsLocalization.Away.lift (S := Localization.Away f) (P := Localization.Away (g f)) f
      (g := (algebraMap B (Localization.Away (g f))).comp g)
      (IsLocalization.Away.algebraMap_isUnit (g f))
  let toAlg : Localization.Away f ⊗[A] B →ₐ[A] Localization.Away (g f) :=
    Algebra.TensorProduct.lift
      ({ toRingHom := locMap
         commutes' := fun a => IsLocalization.Away.lift_eq f _ a } :
        Localization.Away f →ₐ[A] Localization.Away (g f))
      (IsScalarTower.toAlgHom A B (Localization.Away (g f)))
      (fun _ _ => Commute.all _ _)
  let invFun : Localization.Away (g f) →+* Localization.Away f ⊗[A] B :=
    IsLocalization.Away.lift (S := Localization.Away (g f)) (P := Localization.Away f ⊗[A] B) (g f)
      (g := Algebra.TensorProduct.includeRight.toRingHom)
      (by
        change IsUnit ((1 : Localization.Away f) ⊗ₜ[A] algebraMap A B f)
        rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          ← Algebra.algebraMap_eq_smul_one]
        exact (IsLocalization.Away.algebraMap_isUnit f).map
          (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := Localization.Away f) (B := B)).toRingHom)
  let e : Localization.Away f ⊗[A] B ≃+* Localization.Away (g f) :=
    RingEquiv.ofRingHom toAlg.toRingHom invFun
      (by
        apply IsLocalization.ringHom_ext (Submonoid.powers (g f))
        ext b
        change toAlg (invFun (algebraMap B (Localization.Away (g f)) b)) =
          algebraMap B (Localization.Away (g f)) b
        rw [show invFun (algebraMap B (Localization.Away (g f)) b) = 1 ⊗ₜ[A] b from
          IsLocalization.Away.lift_eq (g f) _ b]
        change (Algebra.TensorProduct.lift (R := A) (A := Localization.Away f) (B := B) _ _ _)
          ((1 : Localization.Away f) ⊗ₜ[A] b) = _
        simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl)
      (by
        apply RingHom.ext
        intro x
        change invFun (toAlg x) = x
        induction x using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp [map_add, hx, hy]
        | tmul s b =>
          have h1 : toAlg (s ⊗ₜ[A] b) = locMap s * algebraMap B (Localization.Away (g f)) b := by
            simp [toAlg]
          rw [h1, map_mul]
          have hb : invFun (algebraMap B (Localization.Away (g f)) b) = 1 ⊗ₜ[A] b :=
            IsLocalization.Away.lift_eq (g f) _ b
          have hs : invFun (locMap s) = s ⊗ₜ[A] 1 := by
            have hcomp : invFun.comp locMap = (Algebra.TensorProduct.includeLeft (R := A) (S := A) (A := Localization.Away f) (B := B)).toRingHom := by
              apply IsLocalization.ringHom_ext (Submonoid.powers f)
              ext a
              change invFun (locMap (algebraMap A (Localization.Away f) a)) =
                algebraMap A (Localization.Away f) a ⊗ₜ[A] 1
              rw [show locMap (algebraMap A (Localization.Away f) a) =
                algebraMap B (Localization.Away (g f)) (g a) from
                  IsLocalization.Away.lift_eq f _ a]
              rw [show invFun (algebraMap B (Localization.Away (g f)) (g a)) =
                (1 : Localization.Away f) ⊗ₜ[A] algebraMap A B a from
                  IsLocalization.Away.lift_eq (g f) _ (g a)]
              rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
                ← Algebra.algebraMap_eq_smul_one]
            exact congrFun (congrArg DFunLike.coe hcomp) s
          rw [hs, hb, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
  exact isPullback_spec_of_ringEquiv e locMap (algebraMap B (Localization.Away (g f)))
    (fun a => by simp [e, toAlg])
    (fun b => by simp [e, toAlg])

private noncomputable def conicBaseChangeRingEquiv (L : Type 0) [Field L] [Algebra ℚ L] :
    conicRing ℚ ⊗[ℚ] L ≃+* conicRing L := by
  let toQ : conicRing ℚ →ₐ[ℚ] conicRing L :=
    Ideal.Quotient.liftₐ (conicIdeal ℚ)
      (MvPolynomial.aeval fun i : Fin 2 =>
        Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i))
      (by
        intro p hp
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
          (fun a x _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hp
        intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf
        have h0 : Ideal.Quotient.mk (conicIdeal L)
            (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
        simpa only [map_add, map_one, map_pow, MvPolynomial.aeval_X] using h0)
  let toFun : conicRing ℚ ⊗[ℚ] L →ₐ[ℚ] conicRing L :=
    Algebra.TensorProduct.lift toQ (IsScalarTower.toAlgHom ℚ L (conicRing L))
      (fun _ _ => Commute.all _ _)
  letI : Algebra L (conicRing ℚ ⊗[ℚ] L) := Algebra.TensorProduct.rightAlgebra
  let invMv : MvPolynomial (Fin 2) L →ₐ[L] conicRing ℚ ⊗[ℚ] L :=
    MvPolynomial.aeval fun i : Fin 2 =>
      Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i) ⊗ₜ[ℚ] (1 : L)
  have hker : ∀ p ∈ conicIdeal L, invMv.toRingHom p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ (map_zero _)
      (fun x y _ _ ha hb => by
        change invMv.toRingHom (x + y) = 0
        rw [map_add, ha, hb, add_zero])
      (fun a x _ hb => by
        change invMv.toRingHom (a • x) = 0
        rw [smul_eq_mul, map_mul, hb, ← map_zero invMv.toRingHom, ← map_mul, mul_zero]) hp
    intro f hf; rw [Set.mem_singleton_iff] at hf; subst hf
    have h0 : Ideal.Quotient.mk (conicIdeal ℚ)
        (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    let inc : conicRing ℚ →+* conicRing ℚ ⊗[ℚ] L :=
      (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := conicRing ℚ) (B := L)).toRingHom
    have hX : ∀ i : Fin 2, invMv.toRingHom (MvPolynomial.X i) =
        inc (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i)) := fun i => by
      change (MvPolynomial.aeval _) (MvPolynomial.X i) = _
      exact MvPolynomial.aeval_X _ i
    have hq0 : (1 : conicRing ℚ) + Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 0) ^ 2 +
        Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1) ^ 2 = 0 := by
      simpa only [map_add, map_one, map_pow] using h0
    calc invMv.toRingHom (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
        = invMv.toRingHom 1 + invMv.toRingHom (MvPolynomial.X 0) ^ 2 +
            invMv.toRingHom (MvPolynomial.X 1) ^ 2 := by
          rw [invMv.toRingHom.map_add, invMv.toRingHom.map_add,
            invMv.toRingHom.map_pow, invMv.toRingHom.map_pow]
      _ = inc 1 + inc (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 0)) ^ 2 +
            inc (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1)) ^ 2 := by
          rw [invMv.toRingHom.map_one, inc.map_one, hX 0, hX 1]
      _ = inc (1 + Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 0) ^ 2 +
            Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1) ^ 2) := by
          simp only [sq, map_add, map_mul]
      _ = 0 := by rw [hq0, inc.map_zero]
  let invFun : conicRing L →+* conicRing ℚ ⊗[ℚ] L :=
    Ideal.Quotient.lift (conicIdeal L) invMv.toRingHom hker
  have hinv_alg : ∀ r : L, invFun (algebraMap L (conicRing L) r) = (1 : conicRing ℚ) ⊗ₜ[ℚ] r := by
    intro r
    change invMv (MvPolynomial.C r) = (1 : conicRing ℚ) ⊗ₜ[ℚ] r
    exact invMv.commutes r
  have hinv_X : ∀ i : Fin 2, invFun (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i)) =
      Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i) ⊗ₜ[ℚ] (1 : L) := by
    intro i
    change invMv (MvPolynomial.X i) = _
    exact MvPolynomial.aeval_X _ i
  have htoQ_X : ∀ i : Fin 2, toQ (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i)) =
      Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i) := by
    intro i
    change MvPolynomial.aeval _ (MvPolynomial.X i) = _
    exact MvPolynomial.aeval_X _ i
  exact RingEquiv.ofRingHom toFun.toRingHom invFun
    (by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change toFun (invFun (algebraMap L (conicRing L) r)) = algebraMap L (conicRing L) r
        rw [hinv_alg]; simp [toFun]
      · intro i
        change toFun (invFun (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i))) = _
        rw [hinv_X]; simp [toFun, htoQ_X])
    (by
      apply RingHom.ext
      intro x
      change invFun (toFun x) = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul a r =>
        have ht : toFun (a ⊗ₜ[ℚ] r) = toQ a * algebraMap L (conicRing L) r := by simp [toFun]
        rw [ht, map_mul, hinv_alg]
        have ha : invFun (toQ a) = a ⊗ₜ[ℚ] (1 : L) := by
          clear ht r
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
          induction p using MvPolynomial.induction_on with
          | C q =>
            change invFun (toQ (algebraMap ℚ (conicRing ℚ) q)) =
              algebraMap ℚ (conicRing ℚ) q ⊗ₜ[ℚ] (1 : L)
            rw [toQ.commutes, IsScalarTower.algebraMap_apply ℚ L (conicRing L), hinv_alg,
              Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
              ← Algebra.algebraMap_eq_smul_one]
          | add p₁ p₂ h₁ h₂ =>
            have hq : Ideal.Quotient.mk (conicIdeal ℚ) (p₁ + p₂) =
                Ideal.Quotient.mk (conicIdeal ℚ) p₁ + Ideal.Quotient.mk (conicIdeal ℚ) p₂ :=
              map_add _ p₁ p₂
            have hta : toQ (Ideal.Quotient.mk (conicIdeal ℚ) p₁ +
                  Ideal.Quotient.mk (conicIdeal ℚ) p₂) =
                toQ (Ideal.Quotient.mk (conicIdeal ℚ) p₁) +
                  toQ (Ideal.Quotient.mk (conicIdeal ℚ) p₂) := map_add toQ _ _
            rw [hq, hta, invFun.map_add, h₁, h₂, TensorProduct.add_tmul]
          | mul_X p i hp =>
            have hq : Ideal.Quotient.mk (conicIdeal ℚ) (p * MvPolynomial.X i) =
                Ideal.Quotient.mk (conicIdeal ℚ) p *
                  Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i) :=
              map_mul _ p (MvPolynomial.X i)
            have htm : toQ (Ideal.Quotient.mk (conicIdeal ℚ) p *
                  Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i)) =
                toQ (Ideal.Quotient.mk (conicIdeal ℚ) p) *
                  toQ (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X i)) := map_mul toQ _ _
            rw [hq, htm, invFun.map_mul, hp, htoQ_X, hinv_X,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [ha, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

private noncomputable def polyBaseChangeRingEquiv (L : Type 0) [Field L] [Algebra ℚ L] :
    Polynomial ℚ ⊗[ℚ] L ≃+* Polynomial L := by
  let toFun : Polynomial ℚ ⊗[ℚ] L →ₐ[ℚ] Polynomial L :=
    Algebra.TensorProduct.lift (Polynomial.mapAlgHom (Algebra.ofId ℚ L))
      (IsScalarTower.toAlgHom ℚ L (Polynomial L))
      (fun _ _ => Commute.all _ _)
  letI : Algebra L (Polynomial ℚ ⊗[ℚ] L) := Algebra.TensorProduct.rightAlgebra
  let invFun : Polynomial L →ₐ[L] Polynomial ℚ ⊗[ℚ] L :=
    Polynomial.aeval (R := L) (A := Polynomial ℚ ⊗[ℚ] L) (Polynomial.X ⊗ₜ[ℚ] (1 : L))
  exact RingEquiv.ofRingHom toFun.toRingHom invFun.toRingHom
    (by
      apply Polynomial.ringHom_ext
      · intro r
        change toFun (invFun (Polynomial.C r)) = Polynomial.C r
        have h : invFun (Polynomial.C r) = (1 : Polynomial ℚ) ⊗ₜ[ℚ] r :=
          invFun.commutes r
        rw [h]; simp [toFun]
      · change toFun (invFun Polynomial.X) = Polynomial.X
        simp [toFun, invFun])
    (by
      apply RingHom.ext
      intro x
      change invFun (toFun x) = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp [map_add, hx, hy]
      | tmul p r =>
        have ht : toFun (p ⊗ₜ[ℚ] r) =
            Polynomial.map (algebraMap ℚ L) p * Polynomial.C r := by simp [toFun]
        rw [ht, map_mul, show invFun (Polynomial.C r) = (1 : Polynomial ℚ) ⊗ₜ[ℚ] r from
          invFun.commutes r]
        have hp : invFun (Polynomial.map (algebraMap ℚ L) p) = p ⊗ₜ[ℚ] (1 : L) := by
          have hcomp : invFun.toRingHom.comp (Polynomial.mapRingHom (algebraMap ℚ L)) =
              (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := Polynomial ℚ) (B := L)).toRingHom := by
            apply Polynomial.ringHom_ext
            · intro q
              simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
                AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                Algebra.TensorProduct.includeLeft_apply]
              have h1 : invFun (Polynomial.C (algebraMap ℚ L q)) =
                  (1 : Polynomial ℚ) ⊗ₜ[ℚ] algebraMap ℚ L q :=
                AlgHom.commutes invFun (algebraMap ℚ L q)
              rw [h1, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
                TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
              rfl
            · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
                AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
                Algebra.TensorProduct.includeLeft_apply]
              exact Polynomial.aeval_X (R := L) (A := Polynomial ℚ ⊗[ℚ] L) _
          exact congrFun (congrArg DFunLike.coe hcomp) p
        rw [hp, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])

private lemma spec_away_congr_isPullback {A B : Type 0} [CommRing A] [CommRing B]
    (g : A →+* B) (x : A) (y : B) (hxy : g x = y) :
    IsPullback
      (Spec.map (CommRingCat.ofHom
        (IsLocalization.Away.lift (S := Localization.Away x) (P := Localization.Away y) x
          (g := (algebraMap B (Localization.Away y)).comp g)
          (by rw [RingHom.comp_apply, hxy]; exact IsLocalization.Away.algebraMap_isUnit y))))
      (Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away y))))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away x))))
      (Spec.map (CommRingCat.ofHom g)) := by
  subst hxy
  exact isPullback_spec_away g x

private noncomputable def mkInv (R : Type 0) [CommRing R] (x : R) : Localization.Away x :=
  ↑(IsLocalization.map_units (Localization.Away x)
    (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)).unit⁻¹

private lemma mul_mkInv (R : Type 0) [CommRing R] (x : R) :
    algebraMap R (Localization.Away x) x * mkInv R x = 1 :=
  (IsLocalization.map_units (Localization.Away x)
    (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)).unit.mul_inv

private lemma mkInv_isUnit (R : Type 0) [CommRing R] (x : R) :
    IsUnit (mkInv R x) :=
  (IsLocalization.map_units (Localization.Away x)
    (⟨x, Submonoid.mem_powers x⟩ : Submonoid.powers x)).unit⁻¹.isUnit

private lemma p1BaseChangeExists (L : Type 0) [Field L] [Algebra ℚ L] :
    ∃ e : P1 L ≅ pullback (p1Str ℚ) (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))),
      e.hom ≫ pullback.snd _ _ = p1Str L := by
  let eP : Polynomial ℚ ⊗[ℚ] L ≃+* Polynomial L := polyBaseChangeRingEquiv L
  let gP : Polynomial ℚ →+* Polynomial L := Polynomial.mapRingHom (algebraMap ℚ L)
  have hφ : ∀ a, gP a = eP (a ⊗ₜ[ℚ] 1) := by
    intro a; simp [gP, eP, polyBaseChangeRingEquiv]
  have hψ : ∀ r, algebraMap L (Polynomial L) r = eP (1 ⊗ₜ[ℚ] r) := by
    intro r; simp [eP, polyBaseChangeRingEquiv]
  have hpP : IsPullback
      (Spec.map (CommRingCat.ofHom gP))
      (Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))) :=
    isPullback_spec_of_ringEquiv eP gP (algebraMap L (Polynomial L)) hφ hψ
  let pV_hom : p1LocRing ℚ →+* p1LocRing L :=
    IsLocalization.Away.lift (S := p1LocRing ℚ) (P := p1LocRing L)
      (Polynomial.X : Polynomial ℚ)
      (g := (algebraMap (Polynomial L) (p1LocRing L)).comp gP)
      (by
        change IsUnit (algebraMap (Polynomial L) (p1LocRing L) (gP Polynomial.X))
        rw [show gP Polynomial.X = Polynomial.X from Polynomial.map_X _]
        exact IsLocalization.Away.algebraMap_isUnit Polynomial.X)
  have hpV : IsPullback
      (Spec.map (CommRingCat.ofHom pV_hom))
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (p1LocRing L))))
      (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (p1LocRing ℚ))))
      (Spec.map (CommRingCat.ofHom gP)) :=
    spec_away_congr_isPullback gP Polynomial.X Polynomial.X (Polynomial.map_X _)
  have htp : (p1TransitionMap L).1 ≫ Spec.map (CommRingCat.ofHom pV_hom) =
      Spec.map (CommRingCat.ofHom pV_hom) ≫ (p1TransitionMap ℚ).1 := by
    change Spec.map (CommRingCat.ofHom (p1TransitionHom L).toRingHom) ≫
        Spec.map (CommRingCat.ofHom pV_hom) =
      Spec.map (CommRingCat.ofHom pV_hom) ≫
        Spec.map (CommRingCat.ofHom (p1TransitionHom ℚ).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial ℚ))
    apply Polynomial.ringHom_ext
    · intro r
      change (p1TransitionHom L) (pV_hom (algebraMap (Polynomial ℚ) (p1LocRing ℚ) (Polynomial.C r))) =
        pV_hom ((p1TransitionHom ℚ) (algebraMap (Polynomial ℚ) (p1LocRing ℚ) (Polynomial.C r)))
      have h1 : pV_hom (algebraMap (Polynomial ℚ) (p1LocRing ℚ) (Polynomial.C r)) =
          algebraMap L (p1LocRing L) (algebraMap ℚ L r) := by
        dsimp only [pV_hom]; rw [IsLocalization.Away.lift_eq]
        simp [gP, IsScalarTower.algebraMap_apply L (Polynomial L) (p1LocRing L)]
      have h2 : (p1TransitionHom ℚ) (algebraMap (Polynomial ℚ) (p1LocRing ℚ) (Polynomial.C r)) =
          algebraMap (Polynomial ℚ) (p1LocRing ℚ) (Polynomial.C r) :=
        (p1TransitionHom ℚ).commutes r
      rw [h1, h2, h1, (p1TransitionHom L).commutes]
    · change (p1TransitionHom L) (pV_hom (algebraMap (Polynomial ℚ) (p1LocRing ℚ) Polynomial.X)) =
        pV_hom ((p1TransitionHom ℚ) (algebraMap (Polynomial ℚ) (p1LocRing ℚ) Polynomial.X))
      have hX_map : pV_hom (algebraMap (Polynomial ℚ) (p1LocRing ℚ) Polynomial.X) =
          algebraMap (Polynomial L) (p1LocRing L) Polynomial.X := by
        dsimp only [pV_hom]; rw [IsLocalization.Away.lift_eq]; simp [gP]
      have hXL : (p1TransitionHom L) (algebraMap (Polynomial L) (p1LocRing L) Polynomial.X) =
          mkInv (Polynomial L) Polynomial.X := by
        unfold p1TransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
        change IsLocalization.Away.lift (S := p1LocRing L) Polynomial.X _ _ = _
        rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X _
      have hXQ : (p1TransitionHom ℚ) (algebraMap (Polynomial ℚ) (p1LocRing ℚ) Polynomial.X) =
          mkInv (Polynomial ℚ) Polynomial.X := by
        unfold p1TransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
        change IsLocalization.Away.lift (S := p1LocRing ℚ) Polynomial.X _ _ = _
        rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X _
      rw [hX_map, hXL, hXQ]
      apply (IsLocalization.map_units (p1LocRing L)
        (⟨Polynomial.X, Submonoid.mem_powers _⟩ :
          Submonoid.powers (Polynomial.X : Polynomial L))).mul_left_cancel
      have hr : algebraMap (Polynomial L) (p1LocRing L) Polynomial.X *
          pV_hom (mkInv (Polynomial ℚ) Polynomial.X) = 1 := by
        rw [← hX_map, ← map_mul, mul_mkInv, map_one]
      exact (mul_mkInv (Polynomial L) Polynomial.X).trans hr.symm
  have hπQ : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (p1LocRing ℚ))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) =
      (p1TransitionMap ℚ).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (p1LocRing ℚ))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ))) := by
    change Spec.map _ ≫ Spec.map _ =
      Spec.map (CommRingCat.ofHom (p1TransitionHom ℚ).toRingHom) ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact ((p1TransitionHom ℚ).commutes r).symm
  have hπL : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (p1LocRing L))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) =
      (p1TransitionMap L).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap (Polynomial L) (p1LocRing L))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L (Polynomial L))) := by
    change Spec.map _ ≫ Spec.map _ =
      Spec.map (CommRingCat.ofHom (p1TransitionHom L).toRingHom) ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact ((p1TransitionHom L).commutes r).symm
  let res := twoChartBaseChangeIso (ht := (p1TransitionMap ℚ).2.1) (ht' := (p1TransitionMap L).2.1)
    (hπ := hπQ) (hπ' := hπL) hpP hpP hpV hpV htp
  exact ⟨res.1, res.2⟩

private lemma conicBaseChangeExists (L : Type 0) [Field L] [Algebra ℚ L] :
    ∃ e : Conic L ≅ pullback (conicStr ℚ) (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))),
      e.hom ≫ pullback.snd _ _ = conicStr L := by
  let eC : conicRing ℚ ⊗[ℚ] L ≃+* conicRing L := conicBaseChangeRingEquiv L
  let gC : conicRing ℚ →+* conicRing L := eC.toRingHom.comp (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ) (A := conicRing ℚ) (B := L)).toRingHom
  have hφ : ∀ a, gC a = eC (a ⊗ₜ[ℚ] 1) := fun _ => rfl
  have hψ : ∀ r, algebraMap L (conicRing L) r = eC (1 ⊗ₜ[ℚ] r) := by
    intro r
    have h1 := eC.apply_symm_apply (algebraMap L (conicRing L) r)
    have h2 : eC.symm (algebraMap L (conicRing L) r) = (1 : conicRing ℚ) ⊗ₜ[ℚ] r := by
      unfold eC conicBaseChangeRingEquiv
      simp only [RingEquiv.ofRingHom_symm_apply]
      letI : Algebra L (conicRing ℚ ⊗[ℚ] L) := Algebra.TensorProduct.rightAlgebra
      exact MvPolynomial.aeval_C (R := L) (S₁ := conicRing ℚ ⊗[ℚ] L) _ r
    rw [h2] at h1; exact h1.symm
  have hpC : IsPullback
      (Spec.map (CommRingCat.ofHom gC))
      (Spec.map (CommRingCat.ofHom (algebraMap L (conicRing L))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))))
      (Spec.map (CommRingCat.ofHom (algebraMap ℚ L))) :=
    isPullback_spec_of_ringEquiv eC gC (algebraMap L (conicRing L)) hφ hψ
  have hgU : gC (conicU ℚ) = conicU L := by
    unfold gC eC conicBaseChangeRingEquiv
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeLeft_apply, RingEquiv.ofRingHom_apply,
      AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    change (MvPolynomial.aeval (R := ℚ) (S₁ := conicRing L)
      (fun i : Fin 2 => Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i)))
      (MvPolynomial.X (R := ℚ) (0 : Fin 2)) = _
    exact MvPolynomial.aeval_X (R := ℚ) (S₁ := conicRing L)
      (fun i : Fin 2 => Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i)) 0
  let pV_hom : conicLocRing ℚ →+* conicLocRing L :=
    IsLocalization.Away.lift (S := conicLocRing ℚ) (P := conicLocRing L) (conicU ℚ)
      (g := (algebraMap (conicRing L) (conicLocRing L)).comp gC)
      (by rw [RingHom.comp_apply, hgU]; exact IsLocalization.Away.algebraMap_isUnit (conicU L))
  have hpV : IsPullback
      (Spec.map (CommRingCat.ofHom pV_hom))
      (Spec.map (CommRingCat.ofHom (algebraMap (conicRing L) (conicLocRing L))))
      (Spec.map (CommRingCat.ofHom (algebraMap (conicRing ℚ) (conicLocRing ℚ))))
      (Spec.map (CommRingCat.ofHom gC)) :=
    spec_away_congr_isPullback gC (conicU ℚ) (conicU L) hgU
  have htp : (conicTransitionMap L).1 ≫ Spec.map (CommRingCat.ofHom pV_hom) =
      Spec.map (CommRingCat.ofHom pV_hom) ≫ (conicTransitionMap ℚ).1 := by
    change Spec.map (CommRingCat.ofHom (conicTransitionHom L).toRingHom) ≫
        Spec.map (CommRingCat.ofHom pV_hom) =
      Spec.map (CommRingCat.ofHom pV_hom) ≫
        Spec.map (CommRingCat.ofHom (conicTransitionHom ℚ).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers (conicU ℚ))
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 : pV_hom (algebraMap (conicRing ℚ) (conicLocRing ℚ)
          (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C r))) =
          algebraMap L (conicLocRing L) (algebraMap ℚ L r) := by
        dsimp only [pV_hom]; rw [IsLocalization.Away.lift_eq]
        have hgCr : gC (algebraMap ℚ (conicRing ℚ) r) =
            algebraMap L (conicRing L) (algebraMap ℚ L r) := by
          unfold gC eC conicBaseChangeRingEquiv
          simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
            Algebra.TensorProduct.includeLeft_apply, RingEquiv.ofRingHom_apply,
            AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
            AlgHom.commutes]
          exact IsScalarTower.algebraMap_apply ℚ L (conicRing L) r
        rw [RingHom.comp_apply, show Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C r) =
          algebraMap ℚ (conicRing ℚ) r from rfl, hgCr]
        exact (IsScalarTower.algebraMap_apply L (conicRing L) (conicLocRing L) _).symm
      have h2 : (conicTransitionHom ℚ) (algebraMap (conicRing ℚ) (conicLocRing ℚ)
          (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C r))) =
          algebraMap (conicRing ℚ) (conicLocRing ℚ)
            (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C r)) :=
        (conicTransitionHom ℚ).commutes r
      change (conicTransitionHom L) (pV_hom (algebraMap (conicRing ℚ) (conicLocRing ℚ)
          (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C r)))) =
        pV_hom ((conicTransitionHom ℚ) (algebraMap (conicRing ℚ) (conicLocRing ℚ)
          (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C r))))
      rw [h1, h2, h1, (conicTransitionHom L).commutes]
    · intro i
      have hu_map : pV_hom (algebraMap (conicRing ℚ) (conicLocRing ℚ) (conicU ℚ)) =
          algebraMap (conicRing L) (conicLocRing L) (conicU L) := by
        dsimp only [pV_hom]; rw [IsLocalization.Away.lift_eq]; simp [hgU]
      have hui_map : pV_hom (mkInv (conicRing ℚ) (conicU ℚ)) =
          mkInv (conicRing L) (conicU L) := by
        apply (IsLocalization.map_units (conicLocRing L)
          (⟨conicU L, Submonoid.mem_powers _⟩ : Submonoid.powers (conicU L))).mul_left_cancel
        have hl : algebraMap (conicRing L) (conicLocRing L) (conicU L) *
            pV_hom (mkInv (conicRing ℚ) (conicU ℚ)) = 1 := by
          rw [← hu_map, ← map_mul, mul_mkInv, map_one]
        exact hl.trans (mul_mkInv (conicRing L) (conicU L)).symm
      have hv_map : pV_hom (algebraMap (conicRing ℚ) (conicLocRing ℚ)
          (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1))) =
          algebraMap (conicRing L) (conicLocRing L)
            (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1)) := by
        dsimp only [pV_hom]; rw [IsLocalization.Away.lift_eq]
        rw [RingHom.comp_apply]; congr 1
        unfold gC eC conicBaseChangeRingEquiv
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeLeft_apply, RingEquiv.ofRingHom_apply,
          AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        change (MvPolynomial.aeval (R := ℚ) (S₁ := conicRing L)
          (fun i : Fin 2 => Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i)))
          (MvPolynomial.X (R := ℚ) (1 : Fin 2)) = _
        exact MvPolynomial.aeval_X (R := ℚ) (S₁ := conicRing L)
          (fun i : Fin 2 => Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X i)) 1
      fin_cases i
      · change (conicTransitionHom L) (pV_hom (algebraMap (conicRing ℚ) (conicLocRing ℚ) (conicU ℚ))) =
          pV_hom ((conicTransitionHom ℚ) (algebraMap (conicRing ℚ) (conicLocRing ℚ) (conicU ℚ)))
        have hL : (conicTransitionHom L) (algebraMap (conicRing L) (conicLocRing L) (conicU L)) =
            mkInv (conicRing L) (conicU L) := by
          unfold conicTransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
          change IsLocalization.Away.lift (S := conicLocRing L) (conicU L) _ _ = _
          rw [IsLocalization.Away.lift_eq]
          change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
          simp only [MvPolynomial.aeval_X, ↓reduceIte]; rfl
        have hQ : (conicTransitionHom ℚ) (algebraMap (conicRing ℚ) (conicLocRing ℚ) (conicU ℚ)) =
            mkInv (conicRing ℚ) (conicU ℚ) := by
          unfold conicTransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
          change IsLocalization.Away.lift (S := conicLocRing ℚ) (conicU ℚ) _ _ = _
          rw [IsLocalization.Away.lift_eq]
          change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
          simp only [MvPolynomial.aeval_X, ↓reduceIte]; rfl
        rw [hu_map, hL, hQ, hui_map]
      · change (conicTransitionHom L) (pV_hom (algebraMap (conicRing ℚ) (conicLocRing ℚ)
            (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1)))) =
          pV_hom ((conicTransitionHom ℚ) (algebraMap (conicRing ℚ) (conicLocRing ℚ)
            (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1))))
        have hL : (conicTransitionHom L) (algebraMap (conicRing L) (conicLocRing L)
            (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1))) =
            algebraMap (conicRing L) (conicLocRing L)
              (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1)) *
              mkInv (conicRing L) (conicU L) := by
          unfold conicTransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
          change IsLocalization.Away.lift (S := conicLocRing L) (conicU L) _ _ = _
          rw [IsLocalization.Away.lift_eq]
          change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
          simp only [MvPolynomial.aeval_X, if_neg (by decide : (1 : Fin 2) ≠ 0)]; rfl
        have hQ : (conicTransitionHom ℚ) (algebraMap (conicRing ℚ) (conicLocRing ℚ)
            (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1))) =
            algebraMap (conicRing ℚ) (conicLocRing ℚ)
              (Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1)) *
              mkInv (conicRing ℚ) (conicU ℚ) := by
          unfold conicTransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
          change IsLocalization.Away.lift (S := conicLocRing ℚ) (conicU ℚ) _ _ = _
          rw [IsLocalization.Away.lift_eq]
          change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
          simp only [MvPolynomial.aeval_X, if_neg (by decide : (1 : Fin 2) ≠ 0)]; rfl
        rw [hv_map, hL, hQ, map_mul, hv_map, hui_map]
  have hπQ : Spec.map (CommRingCat.ofHom (algebraMap (conicRing ℚ) (conicLocRing ℚ))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))) =
      (conicTransitionMap ℚ).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap (conicRing ℚ) (conicLocRing ℚ))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))) := by
    change Spec.map _ ≫ Spec.map _ =
      Spec.map (CommRingCat.ofHom (conicTransitionHom ℚ).toRingHom) ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact ((conicTransitionHom ℚ).commutes r).symm
  have hπL : Spec.map (CommRingCat.ofHom (algebraMap (conicRing L) (conicLocRing L))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L (conicRing L))) =
      (conicTransitionMap L).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap (conicRing L) (conicLocRing L))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap L (conicRing L))) := by
    change Spec.map _ ≫ Spec.map _ =
      Spec.map (CommRingCat.ofHom (conicTransitionHom L).toRingHom) ≫ Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map; apply CommRingCat.hom_ext; apply RingHom.ext; intro r
    exact ((conicTransitionHom L).commutes r).symm
  let res := twoChartBaseChangeIso (ht := (conicTransitionMap ℚ).2.1) (ht' := (conicTransitionMap L).2.1)
    (hπ := hπQ) (hπ' := hπL) hpC hpC hpV hpV htp
  exact ⟨res.1, res.2⟩

/-! ### Section 3: Isomorphism `Conic L ≅ P1 L` over `Spec L` for `L = AlgebraicClosure ℚ` -/

private noncomputable def specPairCover {A : Type 0} [CommRing A]
    (a b : A) (hab : IsUnit (a + b)) : (Spec (CommRingCat.of A)).OpenCover where
  I₀ := Bool
  X
    | false => Spec (CommRingCat.of (Localization.Away a))
    | true => Spec (CommRingCat.of (Localization.Away b))
  f
    | false => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))
    | true => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun j => by cases j <;> dsimp <;> infer_instance⟩
    by_cases ha : a ∈ x.asIdeal
    · by_cases hb : b ∈ x.asIdeal
      · exfalso
        exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem (x.asIdeal.add_mem ha hb) hab)
      · refine ⟨true, ?_⟩
        have hx : x ∈ (Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of A) (Localization.Away b)))).opensRange := by
          rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) b]; exact hb
        exact hx
    · refine ⟨false, ?_⟩
      have hx : x ∈ (Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of A) (Localization.Away a)))).opensRange := by
        rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of A) a]; exact ha
      exact hx

private lemma locAwayMulUnitL {A : Type 0} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) a) :=
  IsUnit.of_mul_eq_one (algebraMap A (Localization.Away (a * b)) b * mkInv A (a * b)) (by
    rw [← mul_assoc, ← map_mul, mul_mkInv])

private lemma locAwayMulUnitR {A : Type 0} [CommRing A] (a b : A) :
    IsUnit (algebraMap A (Localization.Away (a * b)) b) :=
  IsUnit.of_mul_eq_one (algebraMap A (Localization.Away (a * b)) a * mkInv A (a * b)) (by
    rw [← mul_assoc, ← map_mul, mul_comm b a, mul_mkInv])

private noncomputable def locAwayMulL {A : Type 0} [CommRing A] (a b : A) :
    Localization.Away a →+* Localization.Away (a * b) :=
  IsLocalization.Away.lift (S := Localization.Away a) (P := Localization.Away (a * b)) a
    (g := algebraMap A (Localization.Away (a * b))) (locAwayMulUnitL a b)

private noncomputable def locAwayMulR {A : Type 0} [CommRing A] (a b : A) :
    Localization.Away b →+* Localization.Away (a * b) :=
  IsLocalization.Away.lift (S := Localization.Away b) (P := Localization.Away (a * b)) b
    (g := algebraMap A (Localization.Away (a * b))) (locAwayMulUnitR a b)

private noncomputable def specPairGlue {A : Type 0} [CommRing A] {Y : Scheme.{0}}
    (a b : A) (hab : IsUnit (a + b))
    (g₀ : Spec (CommRingCat.of (Localization.Away a)) ⟶ Y)
    (g₁ : Spec (CommRingCat.of (Localization.Away b)) ⟶ Y)
    (hg : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫ g₀ =
      Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫ g₁) :
    Spec (CommRingCat.of A) ⟶ Y :=
  let 𝒰 := specPairCover a b hab
  𝒰.glueMorphisms (fun j => match j with | false => g₀ | true => g₁) (by
    intro i j
    have hpb : IsPullback
        (Spec.map (CommRingCat.ofHom (locAwayMulL a b)))
        (Spec.map (CommRingCat.ofHom (locAwayMulR a b)))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
        (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) := by
      let toAlg : Localization.Away a ⊗[A] Localization.Away b →ₐ[A] Localization.Away (a * b) :=
        Algebra.TensorProduct.lift
          ({ toRingHom := locAwayMulL a b
             commutes' := fun r => IsLocalization.Away.lift_eq a _ r } :
            Localization.Away a →ₐ[A] Localization.Away (a * b))
          ({ toRingHom := locAwayMulR a b
             commutes' := fun r => IsLocalization.Away.lift_eq b _ r } :
            Localization.Away b →ₐ[A] Localization.Away (a * b))
          (fun _ _ => Commute.all _ _)
      let invH : Localization.Away (a * b) →+* Localization.Away a ⊗[A] Localization.Away b :=
        IsLocalization.Away.lift (S := Localization.Away (a * b))
          (P := Localization.Away a ⊗[A] Localization.Away b) (a * b)
          (g := (Algebra.TensorProduct.includeLeft (R := A) (S := A)
            (A := Localization.Away a) (B := Localization.Away b)).toRingHom.comp
              (algebraMap A (Localization.Away a)))
          (by
            rw [RingHom.comp_apply, map_mul, map_mul]
            refine ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a).map
              (Algebra.TensorProduct.includeLeft (R := A) (S := A)
                (A := Localization.Away a) (B := Localization.Away b)).toRingHom).mul ?_
            have h_b : ∀ x : A, (Algebra.TensorProduct.includeLeft (R := A) (S := A)
                  (A := Localization.Away a) (B := Localization.Away b))
                  (algebraMap A (Localization.Away a) x) =
                (Algebra.TensorProduct.includeRight (R := A)
                  (A := Localization.Away a) (B := Localization.Away b))
                  (algebraMap A (Localization.Away b) x) := fun x => by
              change (algebraMap A (Localization.Away a) x) ⊗ₜ[A] (1 : Localization.Away b) =
                (1 : Localization.Away a) ⊗ₜ[A] (algebraMap A (Localization.Away b) x)
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                TensorProduct.smul_tmul, TensorProduct.tmul_smul]
            have _ := h_b b
            have hb_eq : (Algebra.TensorProduct.includeLeft (R := A) (S := A)
                  (A := Localization.Away a) (B := Localization.Away b))
                  (algebraMap A (Localization.Away a) b) =
                (Algebra.TensorProduct.includeRight (R := A)
                  (A := Localization.Away a) (B := Localization.Away b))
                  (algebraMap A (Localization.Away b) b) := by
              change (algebraMap A (Localization.Away a) b) ⊗ₜ[A] (1 : Localization.Away b) =
                (1 : Localization.Away a) ⊗ₜ[A] (algebraMap A (Localization.Away b) b)
              rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                TensorProduct.smul_tmul, TensorProduct.tmul_smul]
            rw [show (Algebra.TensorProduct.includeLeft (R := A) (S := A)
                  (A := Localization.Away a) (B := Localization.Away b)).toRingHom
                  (algebraMap A (Localization.Away a) b) =
                (Algebra.TensorProduct.includeRight (R := A)
                  (A := Localization.Away a) (B := Localization.Away b))
                  (algebraMap A (Localization.Away b) b) from hb_eq]
            exact (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away b) b).map _)
      let eAB : Localization.Away a ⊗[A] Localization.Away b ≃+* Localization.Away (a * b) :=
        RingEquiv.ofRingHom toAlg.toRingHom invH
          (by
            apply IsLocalization.ringHom_ext (Submonoid.powers (a * b))
            ext r
            change toAlg (invH (algebraMap A (Localization.Away (a * b)) r)) =
              algebraMap A (Localization.Away (a * b)) r
            have hi : invH (algebraMap A (Localization.Away (a * b)) r) =
                algebraMap A (Localization.Away a) r ⊗ₜ[A] (1 : Localization.Away b) :=
              IsLocalization.Away.lift_eq (a * b) _ r
            rw [hi]
            simp only [toAlg, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
            change locAwayMulL a b (algebraMap A (Localization.Away a) r) =
              algebraMap A (Localization.Away (a * b)) r
            exact IsLocalization.Away.lift_eq a _ r)
          (by
            apply RingHom.ext; intro x
            change invH (toAlg x) = x
            induction x using TensorProduct.induction_on with
            | zero => simp
            | add x y hx hy => simp [map_add, hx, hy]
            | tmul s t =>
              have hs : invH (locAwayMulL a b s) = s ⊗ₜ[A] 1 := by
                have hc : invH.comp (locAwayMulL a b) =
                    (Algebra.TensorProduct.includeLeft (R := A) (S := A)
                      (A := Localization.Away a) (B := Localization.Away b)).toRingHom := by
                  apply IsLocalization.ringHom_ext (Submonoid.powers a)
                  ext r
                  change invH (locAwayMulL a b (algebraMap A _ r)) =
                    algebraMap A (Localization.Away a) r ⊗ₜ[A] 1
                  rw [locAwayMulL, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
                  rfl
                exact congrFun (congrArg DFunLike.coe hc) s
              have ht : invH (locAwayMulR a b t) = 1 ⊗ₜ[A] t := by
                have hc : invH.comp (locAwayMulR a b) =
                    (Algebra.TensorProduct.includeRight (R := A)
                      (A := Localization.Away a) (B := Localization.Away b)).toRingHom := by
                  apply IsLocalization.ringHom_ext (Submonoid.powers b)
                  ext r
                  change invH (locAwayMulR a b (algebraMap A _ r)) =
                    1 ⊗ₜ[A] algebraMap A (Localization.Away b) r
                  rw [locAwayMulR, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
                  change algebraMap A (Localization.Away a) r ⊗ₜ[A] (1 : Localization.Away b) =
                    (1 : Localization.Away a) ⊗ₜ[A] algebraMap A (Localization.Away b) r
                  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
                    TensorProduct.smul_tmul, TensorProduct.tmul_smul]
                exact congrFun (congrArg DFunLike.coe hc) t
              change invH (locAwayMulL a b s * locAwayMulR a b t) = s ⊗ₜ[A] t
              rw [map_mul, hs, ht, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
      exact isPullback_spec_of_ringEquiv eAB (locAwayMulL a b) (locAwayMulR a b)
        (fun s => by simp only [eAB, RingEquiv.ofRingHom_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, toAlg, Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl)
        (fun t => by simp only [eAB, RingEquiv.ofRingHom_apply, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, toAlg, Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl)
    cases i <;> cases j
    · dsimp only [𝒰, specPairCover]
      have : pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))))
          (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a)))) =
          pullback.snd _ _ := (cancel_mono _).mp pullback.condition
      rw [this]
    · dsimp only [𝒰, specPairCover]
      let e := hpb.isoPullback
      refine (cancel_epi e.hom).mp ?_
      rw [← Category.assoc, hpb.isoPullback_hom_fst, ← Category.assoc, hpb.isoPullback_hom_snd]
      exact hg
    · dsimp only [𝒰, specPairCover]
      let e := hpb.flip.isoPullback
      refine (cancel_epi e.hom).mp ?_
      rw [← Category.assoc, hpb.flip.isoPullback_hom_fst, ← Category.assoc,
        hpb.flip.isoPullback_hom_snd]
      exact hg.symm
    · dsimp only [𝒰, specPairCover]
      have : pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b))))
          (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b)))) =
          pullback.snd _ _ := (cancel_mono _).mp pullback.condition
      rw [this])

private lemma specPairGlue_fac_left {A : Type 0} [CommRing A] {Y : Scheme.{0}}
    (a b : A) (hab : IsUnit (a + b))
    (g₀ : Spec (CommRingCat.of (Localization.Away a)) ⟶ Y)
    (g₁ : Spec (CommRingCat.of (Localization.Away b)) ⟶ Y)
    (hg : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫ g₀ =
      Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫ g₁) :
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫
      specPairGlue a b hab g₀ g₁ hg = g₀ := by
  unfold specPairGlue
  exact (specPairCover a b hab).ι_glueMorphisms
    (fun j => match j with | false => g₀ | true => g₁) _ false

private lemma specPairGlue_fac_right {A : Type 0} [CommRing A] {Y : Scheme.{0}}
    (a b : A) (hab : IsUnit (a + b))
    (g₀ : Spec (CommRingCat.of (Localization.Away a)) ⟶ Y)
    (g₁ : Spec (CommRingCat.of (Localization.Away b)) ⟶ Y)
    (hg : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫ g₀ =
      Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫ g₁) :
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b))) ≫
      specPairGlue a b hab g₀ g₁ hg = g₁ := by
  unfold specPairGlue
  exact (specPairCover a b hab).ι_glueMorphisms
    (fun j => match j with | false => g₀ | true => g₁) _ true

private lemma specPair_hom_ext {A : Type 0} [CommRing A] {Y : Scheme.{0}}
    (a b : A) (hab : IsUnit (a + b))
    {f g : Spec (CommRingCat.of A) ⟶ Y}
    (h₀ : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g)
    (h₁ : Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b))) ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b))) ≫ g) :
    f = g := by
  apply (specPairCover a b hab).hom_ext
  intro j; cases j
  · exact h₀
  · exact h₁

/-- Parametrized mutual `L`-algebra isomorphism between `L[t, (1-α²t²)⁻¹]` and
`(L[u,v]/(1+u²+v²))[(1+cu)⁻¹]` for `c² = -1`, `α ≠ 0`, `2 ≠ 0`. -/
private structure ParamChartData (L : Type 0) [Field L] [Algebra ℚ L] (c α : L) where
  φ : Localization.Away (1 - Polynomial.C (α ^ 2) * Polynomial.X ^ 2 : Polynomial L) →ₐ[L]
    Localization.Away (1 + algebraMap L (conicRing L) c * conicU L)
  ψ : Localization.Away (1 + algebraMap L (conicRing L) c * conicU L) →ₐ[L]
    Localization.Away (1 - Polynomial.C (α ^ 2) * Polynomial.X ^ 2 : Polynomial L)
  hφ_X : φ (algebraMap (Polynomial L) _ Polynomial.X) =
    algebraMap L _ α⁻¹ *
      algebraMap (conicRing L) _ (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1)) *
      mkInv (conicRing L) (1 + algebraMap L (conicRing L) c * conicU L)
  hψ_u : ψ (algebraMap (conicRing L) _ (conicU L)) =
    algebraMap L _ (-c) *
      algebraMap (Polynomial L) _ (1 + Polynomial.C (α ^ 2) * Polynomial.X ^ 2) *
      mkInv (Polynomial L) (1 - Polynomial.C (α ^ 2) * Polynomial.X ^ 2)
  hψ_v : ψ (algebraMap (conicRing L) _ (Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1))) =
    algebraMap L _ (2 * α) * algebraMap (Polynomial L) _ Polynomial.X *
      mkInv (Polynomial L) (1 - Polynomial.C (α ^ 2) * Polynomial.X ^ 2)
  hφψ : φ.comp ψ = AlgHom.id L _
  hψφ : ψ.comp φ = AlgHom.id L _

private noncomputable def mkParamChart {L : Type 0} [Field L] [Algebra ℚ L]
    (h2 : (2 : L) ≠ 0) (c α : L) (hc : c ^ 2 = -1) (hα : α ≠ 0) :
    ParamChartData L c α := by
  let uL : conicRing L := conicU L
  let vL : conicRing L := Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1)
  let p : conicRing L := 1 + algebraMap L (conicRing L) c * uL
  let q : Polynomial L := 1 - Polynomial.C (α ^ 2) * Polynomial.X ^ 2
  let qBar : Polynomial L := 1 + Polynomial.C (α ^ 2) * Polynomial.X ^ 2
  have hrel : 1 + uL ^ 2 + vL ^ 2 = 0 := by
    have h0 : Ideal.Quotient.mk (conicIdeal L)
        (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_add, map_one, map_pow, uL, vL] using h0
  let tImg : Localization.Away p :=
    algebraMap L _ α⁻¹ * algebraMap (conicRing L) _ vL * mkInv (conicRing L) p
  let φBase : Polynomial L →ₐ[L] Localization.Away p := Polynomial.aeval tImg
  have hφ_q_eq : φBase q = algebraMap L _ 2 * mkInv (conicRing L) p := by
    have hc_a : algebraMap L (conicRing L) c ^ 2 = -1 := by
      rw [← map_pow, hc, map_neg, map_one]
    have hp_sq : p ^ 2 - vL ^ 2 = algebraMap L (conicRing L) 2 * p := by
      have hid : p ^ 2 - vL ^ 2 - algebraMap L (conicRing L) 2 * p =
          -(1 + uL ^ 2 + vL ^ 2) + (algebraMap L (conicRing L) c ^ 2 + 1) * uL ^ 2 := by
        simp only [p, map_ofNat]; ring
      rw [hrel, hc_a] at hid; linear_combination hid
    have hα_mul : algebraMap L (Localization.Away p) (α ^ 2) *
        algebraMap L (Localization.Away p) α⁻¹ ^ 2 = 1 := by
      rw [← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ hα, one_pow, map_one]
    have hp1 : algebraMap (conicRing L) (Localization.Away p) p * mkInv (conicRing L) p = 1 :=
      mul_mkInv (conicRing L) p
    have h1 : φBase q =
        1 - (algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) ^ 2 := by
      simp only [φBase, q, map_sub, map_one, map_mul, map_pow, Polynomial.aeval_C,
        Polynomial.aeval_X, tImg]
      rw [← map_pow (algebraMap L (Localization.Away p)) α 2]
      calc 1 - algebraMap L (Localization.Away p) (α ^ 2) *
            (algebraMap L _ α⁻¹ * algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) ^ 2
          = 1 - (algebraMap L _ (α ^ 2) * algebraMap L _ α⁻¹ ^ 2) *
              (algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) ^ 2 := by ring
        _ = 1 - (algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) ^ 2 := by
            rw [hα_mul, one_mul]
    rw [h1]
    calc 1 - (algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) ^ 2
        = (algebraMap (conicRing L) _ p * mkInv (conicRing L) p) ^ 2 -
            (algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) ^ 2 := by
          rw [hp1, one_pow]
      _ = algebraMap (conicRing L) _ (p ^ 2 - vL ^ 2) * mkInv (conicRing L) p ^ 2 := by
          simp only [map_sub, map_pow]; ring
      _ = algebraMap L _ 2 * (algebraMap (conicRing L) _ p * mkInv (conicRing L) p) *
            mkInv (conicRing L) p := by
          rw [hp_sq, map_mul, ← IsScalarTower.algebraMap_apply L (conicRing L)]; ring
      _ = algebraMap L _ 2 * mkInv (conicRing L) p := by rw [hp1, mul_one]
  have hφ_unit : IsUnit (φBase q) := by
    rw [hφ_q_eq]; exact ((Ne.isUnit h2).map _).mul (mkInv_isUnit (conicRing L) p)
  let φ : Localization.Away q →ₐ[L] Localization.Away p :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away q) q hφ_unit
  let uImg : Localization.Away q :=
    algebraMap L _ (-c) * algebraMap (Polynomial L) _ qBar * mkInv (Polynomial L) q
  let vImg : Localization.Away q :=
    algebraMap L _ (2 * α) * algebraMap (Polynomial L) _ Polynomial.X * mkInv (Polynomial L) q
  let ψBase : conicRing L →ₐ[L] Localization.Away q :=
    Ideal.Quotient.liftₐ (conicIdeal L)
      (MvPolynomial.aeval fun i : Fin 2 => if i = 0 then uImg else vImg)
      (by
        intro f hf
        refine Submodule.span_induction ?_ (map_zero _)
          (fun x y _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun a x _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
        intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
        simp only [map_add, map_one, map_pow, MvPolynomial.aeval_X, ↓reduceIte,
          if_neg (by decide : (1 : Fin 2) ≠ 0)]
        have hc_q : algebraMap L (Localization.Away q) (-c) ^ 2 = -1 := by
          rw [← map_pow, neg_sq, hc, map_neg, map_one]
        have hq1 : algebraMap (Polynomial L) (Localization.Away q) q * mkInv (Polynomial L) q = 1 :=
          mul_mkInv (Polynomial L) q
        have hpol : algebraMap (Polynomial L) (Localization.Away q) q ^ 2 -
            algebraMap (Polynomial L) _ qBar ^ 2 +
            (algebraMap L _ (2 * α) * algebraMap (Polynomial L) _ Polynomial.X) ^ 2 = 0 := by
          have hC : algebraMap (Polynomial L) (Localization.Away q) (Polynomial.C α) =
              algebraMap L (Localization.Away q) α := by
            rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply L (Polynomial L)]
          simp only [q, qBar, map_sub, map_add, map_one, map_mul, map_pow, map_ofNat, hC]
          ring
        calc 1 + uImg ^ 2 + vImg ^ 2
            = (algebraMap (Polynomial L) _ q * mkInv (Polynomial L) q) ^ 2 +
                algebraMap L _ (-c) ^ 2 *
                  (algebraMap (Polynomial L) _ qBar * mkInv (Polynomial L) q) ^ 2 +
                (algebraMap L _ (2 * α) * algebraMap (Polynomial L) _ Polynomial.X *
                  mkInv (Polynomial L) q) ^ 2 := by
              rw [hq1, one_pow]; simp only [uImg, vImg]; ring
          _ = (algebraMap (Polynomial L) _ q ^ 2 -
                algebraMap (Polynomial L) _ qBar ^ 2 +
                (algebraMap L _ (2 * α) * algebraMap (Polynomial L) _ Polynomial.X) ^ 2) *
                mkInv (Polynomial L) q ^ 2 := by
              rw [hc_q]; ring
          _ = 0 := by rw [hpol, zero_mul])
  have hψ_u_base : ψBase uL = uImg := by
    change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then uImg else vImg) (MvPolynomial.X 0) = _
    simp only [MvPolynomial.aeval_X, ↓reduceIte]
  have hψ_v_base : ψBase vL = vImg := by
    change MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then uImg else vImg) (MvPolynomial.X 1) = _
    simp only [MvPolynomial.aeval_X, if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have hψ_p_eq : ψBase p = algebraMap L _ 2 * mkInv (Polynomial L) q := by
    have hc_q : algebraMap L (Localization.Away q) c ^ 2 = -1 := by
      rw [← map_pow, hc, map_neg, map_one]
    have hq1 : algebraMap (Polynomial L) (Localization.Away q) q * mkInv (Polynomial L) q = 1 :=
      mul_mkInv (Polynomial L) q
    have h1 : ψBase p = 1 + algebraMap L _ c * uImg := by
      simp only [p, map_add, map_one, map_mul, ψBase.commutes, hψ_u_base]
    rw [h1, show (1 : Localization.Away q) =
      algebraMap (Polynomial L) _ q * mkInv (Polynomial L) q from hq1.symm]
    calc algebraMap (Polynomial L) _ q * mkInv (Polynomial L) q +
          algebraMap L _ c *
            (algebraMap L _ (-c) * algebraMap (Polynomial L) _ qBar * mkInv (Polynomial L) q)
        = (algebraMap (Polynomial L) _ q -
            algebraMap L _ c ^ 2 * algebraMap (Polynomial L) _ qBar) *
            mkInv (Polynomial L) q := by
          simp only [map_neg]; ring
      _ = algebraMap (Polynomial L) _ (q + qBar) * mkInv (Polynomial L) q := by
          rw [hc_q, map_add (algebraMap (Polynomial L) (Localization.Away q)) q qBar]; ring
      _ = algebraMap L _ 2 * mkInv (Polynomial L) q := by
          have : q + qBar = algebraMap L (Polynomial L) 2 := by
            simp only [q, qBar, Polynomial.algebraMap_eq, map_ofNat]; ring
          rw [this, ← IsScalarTower.algebraMap_apply L (Polynomial L)]
  have hψ_unit : IsUnit (ψBase p) := by
    rw [hψ_p_eq]; exact ((Ne.isUnit h2).map _).mul (mkInv_isUnit (Polynomial L) q)
  let ψ : Localization.Away p →ₐ[L] Localization.Away q :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away p) p hψ_unit
  have hφ_X : φ (algebraMap (Polynomial L) _ Polynomial.X) = tImg := by
    change IsLocalization.Away.lift q hφ_unit (algebraMap (Polynomial L) _ Polynomial.X) = tImg
    rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X tImg
  have hψ_u : ψ (algebraMap (conicRing L) _ uL) = uImg := by
    change IsLocalization.Away.lift p hψ_unit (algebraMap (conicRing L) _ uL) = uImg
    rw [IsLocalization.Away.lift_eq]; exact hψ_u_base
  have hψ_v : ψ (algebraMap (conicRing L) _ vL) = vImg := by
    change IsLocalization.Away.lift p hψ_unit (algebraMap (conicRing L) _ vL) = vImg
    rw [IsLocalization.Away.lift_eq]; exact hψ_v_base
  have hφ_q : φ (algebraMap (Polynomial L) _ q) = algebraMap L _ 2 * mkInv (conicRing L) p := by
    change IsLocalization.Away.lift q hφ_unit (algebraMap (Polynomial L) _ q) = _
    rw [IsLocalization.Away.lift_eq]; exact hφ_q_eq
  have hφ_qinv : φ (mkInv (Polynomial L) q) =
      algebraMap L _ (2⁻¹ : L) * algebraMap (conicRing L) _ p := by
    have hφ_unit' : IsUnit (φ (algebraMap (Polynomial L) _ q)) := by
      rw [hφ_q]; exact ((Ne.isUnit h2).map _).mul (mkInv_isUnit (conicRing L) p)
    apply hφ_unit'.mul_left_cancel
    have hl : φ (algebraMap (Polynomial L) _ q) * φ (mkInv (Polynomial L) q) = 1 := by
      rw [← map_mul, mul_mkInv, map_one]
    have hr : φ (algebraMap (Polynomial L) _ q) *
        (algebraMap L _ (2⁻¹ : L) * algebraMap (conicRing L) _ p) = 1 := by
      rw [hφ_q]
      calc algebraMap L _ 2 * mkInv (conicRing L) p *
            (algebraMap L _ (2⁻¹ : L) * algebraMap (conicRing L) _ p)
          = (algebraMap L _ 2 * algebraMap L _ (2⁻¹ : L)) *
              (algebraMap (conicRing L) _ p * mkInv (conicRing L) p) := by ring
        _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h2, map_one, mul_mkInv, one_mul]
    exact hl.trans hr.symm
  have hψ_p : ψ (algebraMap (conicRing L) _ p) = algebraMap L _ 2 * mkInv (Polynomial L) q := by
    change IsLocalization.Away.lift p hψ_unit (algebraMap (conicRing L) _ p) = _
    rw [IsLocalization.Away.lift_eq]; exact hψ_p_eq
  have hψ_pinv : ψ (mkInv (conicRing L) p) =
      algebraMap L _ (2⁻¹ : L) * algebraMap (Polynomial L) _ q := by
    have hψ_unit' : IsUnit (ψ (algebraMap (conicRing L) _ p)) := by
      rw [hψ_p]; exact ((Ne.isUnit h2).map _).mul (mkInv_isUnit (Polynomial L) q)
    apply hψ_unit'.mul_left_cancel
    have hl : ψ (algebraMap (conicRing L) _ p) * ψ (mkInv (conicRing L) p) = 1 := by
      rw [← map_mul, mul_mkInv, map_one]
    have hr : ψ (algebraMap (conicRing L) _ p) *
        (algebraMap L _ (2⁻¹ : L) * algebraMap (Polynomial L) _ q) = 1 := by
      rw [hψ_p]
      calc algebraMap L _ 2 * mkInv (Polynomial L) q *
            (algebraMap L _ (2⁻¹ : L) * algebraMap (Polynomial L) _ q)
          = (algebraMap L _ 2 * algebraMap L _ (2⁻¹ : L)) *
              (algebraMap (Polynomial L) _ q * mkInv (Polynomial L) q) := by ring
        _ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h2, map_one, mul_mkInv, one_mul]
    exact hl.trans hr.symm
  have hφψ : φ.comp ψ = AlgHom.id L _ := by
    apply IsLocalization.algHom_ext (Submonoid.powers p)
    apply AlgHom.coe_ringHom_injective
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change φ (ψ (algebraMap L (Localization.Away p) r)) = algebraMap L _ r
      rw [ψ.commutes, φ.commutes]
    · intro i; fin_cases i
      · change φ (ψ (algebraMap (conicRing L) _ uL)) = algebraMap (conicRing L) _ uL
        have hqBar : φ (algebraMap (Polynomial L) _ qBar) =
            algebraMap L _ 2 * algebraMap L _ c *
              algebraMap (conicRing L) _ uL * mkInv (conicRing L) p := by
          have : qBar = algebraMap L (Polynomial L) 2 - q := by
            simp only [q, qBar, Polynomial.algebraMap_eq, map_ofNat]; ring
          rw [this, map_sub, map_sub, ← IsScalarTower.algebraMap_apply L (Polynomial L),
            φ.commutes, hφ_q]
          calc algebraMap L (Localization.Away p) 2 - algebraMap L _ 2 * mkInv (conicRing L) p
              = algebraMap L _ 2 *
                  (algebraMap (conicRing L) _ p * mkInv (conicRing L) p -
                    mkInv (conicRing L) p) := by rw [mul_mkInv]; ring
            _ = algebraMap L _ 2 * algebraMap L _ c *
                  algebraMap (conicRing L) _ uL * mkInv (conicRing L) p := by
                simp only [p, map_add, map_one, map_mul,
                  ← IsScalarTower.algebraMap_apply L (conicRing L)]; ring
        rw [hψ_u, map_mul, map_mul, φ.commutes, hqBar, hφ_qinv]
        have hc2 : algebraMap L (Localization.Away p) (-c) * algebraMap L _ c = 1 := by
          rw [← map_mul, show (-c) * c = -(c ^ 2) by ring, hc, neg_neg, map_one]
        have h2i : algebraMap L (Localization.Away p) 2 * algebraMap L _ (2⁻¹ : L) = 1 := by
          rw [← map_mul, mul_inv_cancel₀ h2, map_one]
        calc algebraMap L _ (-c) *
              (algebraMap L _ 2 * algebraMap L _ c *
                algebraMap (conicRing L) _ uL * mkInv (conicRing L) p) *
              (algebraMap L _ (2⁻¹ : L) * algebraMap (conicRing L) _ p)
            = (algebraMap L _ (-c) * algebraMap L _ c) *
                (algebraMap L _ 2 * algebraMap L _ (2⁻¹ : L)) *
                (algebraMap (conicRing L) _ p * mkInv (conicRing L) p) *
                algebraMap (conicRing L) _ uL := by ring
          _ = algebraMap (conicRing L) _ uL := by rw [hc2, h2i, mul_mkInv]; ring
      · change φ (ψ (algebraMap (conicRing L) _ vL)) = algebraMap (conicRing L) _ vL
        rw [hψ_v, map_mul, map_mul, φ.commutes, hφ_X, hφ_qinv]
        have h2a : algebraMap L (Localization.Away p) (2 * α) *
            algebraMap L _ α⁻¹ * algebraMap L _ (2⁻¹ : L) = 1 := by
          rw [← map_mul, ← map_mul]
          have : 2 * α * α⁻¹ * 2⁻¹ = 1 := by field_simp [h2, hα]
          rw [this, map_one]
        calc algebraMap L _ (2 * α) *
              (algebraMap L _ α⁻¹ * algebraMap (conicRing L) _ vL * mkInv (conicRing L) p) *
              (algebraMap L _ (2⁻¹ : L) * algebraMap (conicRing L) _ p)
            = (algebraMap L _ (2 * α) * algebraMap L _ α⁻¹ * algebraMap L _ (2⁻¹ : L)) *
                (algebraMap (conicRing L) _ p * mkInv (conicRing L) p) *
                algebraMap (conicRing L) _ vL := by ring
          _ = algebraMap (conicRing L) _ vL := by rw [h2a, mul_mkInv]; ring
  have hψφ : ψ.comp φ = AlgHom.id L _ := by
    apply IsLocalization.algHom_ext (Submonoid.powers q)
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext
    · intro r
      change ψ (φ (algebraMap L (Localization.Away q) r)) = algebraMap L _ r
      rw [φ.commutes, ψ.commutes]
    · change ψ (φ (algebraMap (Polynomial L) _ Polynomial.X)) =
        algebraMap (Polynomial L) _ Polynomial.X
      rw [hφ_X, map_mul, map_mul, ψ.commutes, hψ_v, hψ_pinv]
      have h2a : algebraMap L (Localization.Away q) α⁻¹ *
          algebraMap L _ (2 * α) * algebraMap L _ (2⁻¹ : L) = 1 := by
        rw [← map_mul, ← map_mul]
        have : α⁻¹ * (2 * α) * 2⁻¹ = 1 := by field_simp [h2, hα]
        rw [this, map_one]
      calc algebraMap L _ α⁻¹ *
            (algebraMap L _ (2 * α) * algebraMap (Polynomial L) _ Polynomial.X *
              mkInv (Polynomial L) q) *
            (algebraMap L _ (2⁻¹ : L) * algebraMap (Polynomial L) _ q)
          = (algebraMap L _ α⁻¹ * algebraMap L _ (2 * α) * algebraMap L _ (2⁻¹ : L)) *
              (algebraMap (Polynomial L) _ q * mkInv (Polynomial L) q) *
              algebraMap (Polynomial L) _ Polynomial.X := by ring
        _ = algebraMap (Polynomial L) _ Polynomial.X := by rw [h2a, mul_mkInv]; ring
  exact ⟨φ, ψ, hφ_X, hψ_u, hψ_v, hφψ, hψφ⟩

set_option maxHeartbeats 800000 in
private lemma conicIsoP1OverL (L : Type 0) [Field L] [Algebra ℚ L] [IsAlgClosed L] :
    ∃ e : Conic L ≅ P1 L, e.hom ≫ p1Str L = conicStr L := by
  have h2 : (2 : L) ≠ 0 := by
    have : (algebraMap ℚ L) 2 ≠ 0 := fun h => by
      have := (algebraMap ℚ L).injective (h.trans (map_zero _).symm)
      norm_num at this
    simpa using this
  obtain ⟨I, hI⟩ := IsAlgClosed.exists_eq_mul_self (-1 : L)
  have hI2 : I ^ 2 = -1 := by rw [sq]; exact hI.symm
  have hI_ne : I ≠ 0 := fun h => by rw [h, zero_pow (by decide)] at hI2; norm_num at hI2
  have hI_inv : I⁻¹ = -I := inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hI2, neg_neg])
  let A := conicRing L
  let P := Polynomial L
  let uL : A := conicU L
  let vL : A := Ideal.Quotient.mk (conicIdeal L) (MvPolynomial.X 1)
  let pPos : A := 1 + algebraMap L A I * uL
  let pNeg : A := 1 + algebraMap L A (-I) * uL
  let qPos : P := 1 - Polynomial.C ((1 : L) ^ 2) * Polynomial.X ^ 2
  let qNeg : P := 1 - Polynomial.C (I ^ 2) * Polynomial.X ^ 2
  let rPos : P := 1 - Polynomial.C ((-1 : L) ^ 2) * Polynomial.X ^ 2
  let rNeg : P := 1 - Polynomial.C (I ^ 2) * Polynomial.X ^ 2
  have hrel : 1 + uL ^ 2 + vL ^ 2 = 0 := by
    have h0 : Ideal.Quotient.mk (conicIdeal L)
        (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_add, map_one, map_pow, uL, vL] using h0
  have hp_sum : IsUnit (pPos + pNeg) := by
    have : pPos + pNeg = algebraMap L A 2 := by simp only [pPos, pNeg, map_neg, map_ofNat]; ring
    rw [this]; exact (Ne.isUnit h2).map _
  have hq_sum : IsUnit (qPos + qNeg) := by
    have : qPos + qNeg = algebraMap L P 2 := by
      simp only [qPos, qNeg, one_pow, hI2, map_neg, map_one, map_ofNat]
      ring
    rw [this]; exact (Ne.isUnit h2).map _
  have hr_sum : IsUnit (rPos + rNeg) := by
    have : rPos + rNeg = algebraMap L P 2 := by
      simp only [rPos, rNeg, neg_sq, one_pow, hI2, map_neg, map_one, map_ofNat]
      ring
    rw [this]; exact (Ne.isUnit h2).map _
  have hpPos_mul_pNeg : pPos * pNeg = -(vL ^ 2) := by
    have hIc : algebraMap L A I ^ 2 = -1 := by rw [← map_pow, hI2, map_neg, map_one]
    have : pPos * pNeg + vL ^ 2 =
        (1 + uL ^ 2 + vL ^ 2) - (algebraMap L A I ^ 2 + 1) * uL ^ 2 := by
      simp only [pPos, pNeg, map_neg]; ring
    rw [hrel, hIc] at this; linear_combination this
  have hqPos_bar : (1 + Polynomial.C ((1 : L) ^ 2) * Polynomial.X ^ 2 : P) = qNeg := by
    simp only [qNeg, one_pow, hI2, map_neg, map_one]; ring
  have hqNeg_bar : (1 + Polynomial.C (I ^ 2) * Polynomial.X ^ 2 : P) = qPos := by
    simp only [qPos, one_pow, hI2, map_neg, map_one]; ring
  have hrPos_bar : (1 + Polynomial.C ((-1 : L) ^ 2) * Polynomial.X ^ 2 : P) = rNeg := by
    simp only [rNeg, neg_sq, one_pow, hI2, map_neg, map_one]; ring
  have hrNeg_bar : (1 + Polynomial.C (I ^ 2) * Polynomial.X ^ 2 : P) = rPos := by
    simp only [rPos, neg_sq, one_pow, hI2, map_neg, map_one]; ring
  let P₁ := mkParamChart h2 I 1 hI2 one_ne_zero
  let P₂ := mkParamChart h2 (-I) I (by rw [neg_sq, hI2]) hI_ne
  let P₃ := mkParamChart h2 (-I) (-1) (by rw [neg_sq, hI2]) (by norm_num)
  let P₄ := mkParamChart h2 I I hI2 hI_ne
  let ιC₀ : Spec (CommRingCat.of A) ⟶ Conic L := (conicGlue L).ι false
  let ιC₁ : Spec (CommRingCat.of A) ⟶ Conic L := (conicGlue L).ι true
  let ιP₀ : Spec (CommRingCat.of P) ⟶ P1 L := (p1Glue L).ι false
  let ιP₁ : Spec (CommRingCat.of P) ⟶ P1 L := (p1Glue L).ι true
  have hglueC : Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ ιC₀ =
      (conicTransitionMap L).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ ιC₁ :=
    twoChartGlue_glue_eq _ _ _ _
  have hglueP : Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ιP₀ =
      (p1TransitionMap L).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ιP₁ :=
    twoChartGlue_glue_eq _ _ _ _
  have hιC₀_str : ιC₀ ≫ conicStr L = Spec.map (CommRingCat.ofHom (algebraMap L A)) :=
    twoChartGlue_ι_glueHom _ _ _ _ _ _ _ false
  have hιC₁_str : ιC₁ ≫ conicStr L = Spec.map (CommRingCat.ofHom (algebraMap L A)) :=
    twoChartGlue_ι_glueHom _ _ _ _ _ _ _ true
  have hιP₀_str : ιP₀ ≫ p1Str L = Spec.map (CommRingCat.ofHom (algebraMap L P)) :=
    twoChartGlue_ι_glueHom _ _ _ _ _ _ _ false
  have hιP₁_str : ιP₁ ≫ p1Str L = Spec.map (CommRingCat.ofHom (algebraMap L P)) :=
    twoChartGlue_ι_glueHom _ _ _ _ _ _ _ true
  have hp1T_X : (p1TransitionHom L) (algebraMap P (p1LocRing L) Polynomial.X) =
      mkInv P Polynomial.X := by
    unfold p1TransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
    change IsLocalization.Away.lift (S := p1LocRing L) Polynomial.X _ _ = _
    rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X _
  have hcT_u : (conicTransitionHom L) (algebraMap A (conicLocRing L) uL) = mkInv A uL := by
    unfold conicTransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
    change IsLocalization.Away.lift (S := conicLocRing L) (conicU L) _ _ = _
    rw [IsLocalization.Away.lift_eq]
    change MvPolynomial.aeval _ (MvPolynomial.X 0) = _
    simp only [MvPolynomial.aeval_X, ↓reduceIte]; rfl
  have hcT_v : (conicTransitionHom L) (algebraMap A (conicLocRing L) vL) =
      algebraMap A (conicLocRing L) vL * mkInv A uL := by
    unfold conicTransitionHom; dsimp only [AlgHom.coe_mk, RingHom.coe_mk]
    change IsLocalization.Away.lift (S := conicLocRing L) (conicU L) _ _ = _
    rw [IsLocalization.Away.lift_eq]
    change MvPolynomial.aeval _ (MvPolynomial.X 1) = _
    simp only [MvPolynomial.aeval_X, if_neg (by decide : (1 : Fin 2) ≠ 0)]; rfl
  have mkConicChartHom : ∀ (a b : A) (hab : IsUnit (a + b)) (α β : P)
      (fL : Localization.Away α →ₐ[L] Localization.Away a)
      (fR : Localization.Away β →ₐ[L] Localization.Away b)
      (hprod : locAwayMulL a b (fL (algebraMap P _ Polynomial.X)) *
        locAwayMulR a b (fR (algebraMap P _ Polynomial.X)) = 1),
      { g : Spec (CommRingCat.of A) ⟶ P1 L //
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away a))) ≫ g =
          Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away α))) ≫ ιP₀ ∧
        Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away b))) ≫ g =
          Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away β))) ≫ ιP₁ } := by
    intro a b hab α β fL fR hprod
    let xL := locAwayMulL a b (fL (algebraMap P _ Polynomial.X))
    let xR := locAwayMulR a b (fR (algebraMap P _ Polynomial.X))
    let hunit : IsUnit ((Polynomial.aeval xL : P →ₐ[L] Localization.Away (a * b)) Polynomial.X) := by
      rw [Polynomial.aeval_X]; exact IsUnit.of_mul_eq_one xR hprod
    let hLift : p1LocRing L →+* Localization.Away (a * b) :=
      IsLocalization.Away.lift (S := p1LocRing L) Polynomial.X hunit
    have hL_fac : hLift.comp (algebraMap P (p1LocRing L)) =
        (locAwayMulL a b).comp (fL.toRingHom.comp (algebraMap P (Localization.Away α))) := by
      apply Polynomial.ringHom_ext
      · intro r
        change hLift (algebraMap P (p1LocRing L) (Polynomial.C r)) =
          locAwayMulL a b (fL (algebraMap L _ r))
        rw [IsLocalization.Away.lift_eq]
        change (Polynomial.aeval xL) (Polynomial.C r) = _
        rw [Polynomial.aeval_C, fL.commutes,
          IsScalarTower.algebraMap_apply L A (Localization.Away a) r]
        dsimp only [locAwayMulL]; rw [IsLocalization.Away.lift_eq]
        exact (IsScalarTower.algebraMap_apply L A _ r).symm
      · change hLift (algebraMap P (p1LocRing L) Polynomial.X) = xL
        rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X xL
    have hR_fac : (hLift.comp (p1TransitionHom L).toRingHom).comp (algebraMap P (p1LocRing L)) =
        (locAwayMulR a b).comp (fR.toRingHom.comp (algebraMap P (Localization.Away β))) := by
      apply Polynomial.ringHom_ext
      · intro r
        change hLift ((p1TransitionHom L) (algebraMap L (p1LocRing L) r)) =
          locAwayMulR a b (fR (algebraMap L _ r))
        rw [(p1TransitionHom L).commutes, fR.commutes]
        rw [IsScalarTower.algebraMap_apply L P (p1LocRing L) r,
          IsLocalization.Away.lift_eq]
        change (Polynomial.aeval xL) (Polynomial.C r) = _
        rw [Polynomial.aeval_C,
          IsScalarTower.algebraMap_apply L A (Localization.Away b) r]
        dsimp only [locAwayMulR]; rw [IsLocalization.Away.lift_eq]
        exact (IsScalarTower.algebraMap_apply L A _ r).symm
      · change hLift ((p1TransitionHom L) (algebraMap P (p1LocRing L) Polynomial.X)) = xR
        rw [hp1T_X]
        apply (IsUnit.of_mul_eq_one xR hprod).mul_left_cancel
        have hX1 : hLift (algebraMap P (p1LocRing L) Polynomial.X) = xL := by
          rw [IsLocalization.Away.lift_eq]; exact Polynomial.aeval_X xL
        have h1 : xL * hLift (mkInv P Polynomial.X) = 1 := by
          rw [← hX1, ← map_mul, mul_mkInv, map_one]
        exact h1.trans hprod.symm
    let hg : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
          (Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away α))) ≫ ιP₀) =
        Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
          (Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away β))) ≫ ιP₁) := by
      have h1 : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
            Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away α))) =
          Spec.map (CommRingCat.ofHom hLift) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) := by
        rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; exact hL_fac.symm
      have h2 : Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
            Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away β))) =
          Spec.map (CommRingCat.ofHom hLift) ≫
            (p1TransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) := by
        rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        change Spec.map (CommRingCat.ofHom ((locAwayMulR a b).comp
            (fR.toRingHom.comp (algebraMap P (Localization.Away β))))) =
          Spec.map (CommRingCat.ofHom hLift) ≫
            Spec.map (CommRingCat.ofHom (p1TransitionHom L).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L)))
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; exact hR_fac.symm
      calc Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
            Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away α))) ≫ ιP₀
          = (Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
              Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away α)))) ≫ ιP₀ := by
            simp only [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom hLift) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L)))) ≫ ιP₀ := by rw [h1]
        _ = Spec.map (CommRingCat.ofHom hLift) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ιP₀ := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom hLift) ≫
              (p1TransitionMap L).1 ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ιP₁ := by rw [hglueP]
        _ = (Spec.map (CommRingCat.ofHom hLift) ≫
              (p1TransitionMap L).1 ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L)))) ≫ ιP₁ := by
            simp only [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
              Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away β)))) ≫ ιP₁ := by rw [← h2]
        _ = Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
              Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away β))) ≫ ιP₁ := by
            simp only [Category.assoc]
    exact ⟨specPairGlue a b hab _ _ hg,
      specPairGlue_fac_left a b hab _ _ hg,
      specPairGlue_fac_right a b hab _ _ hg⟩
  have hprod0 : locAwayMulL pPos pNeg (P₁.φ (algebraMap P _ Polynomial.X)) *
      locAwayMulR pPos pNeg (P₃.φ (algebraMap P _ Polynomial.X)) = 1 := by
    rw [P₁.hφ_X, P₃.hφ_X]
    simp only [map_mul, inv_one, map_one, one_mul, map_neg, inv_neg, neg_mul]
    have hvL : locAwayMulL pPos pNeg (algebraMap A _ vL) = algebraMap A _ vL := by
      dsimp only [locAwayMulL]; rw [IsLocalization.Away.lift_eq]
    have hvR : locAwayMulR pPos pNeg (algebraMap A _ vL) = algebraMap A _ vL := by
      dsimp only [locAwayMulR]; rw [IsLocalization.Away.lift_eq]
    have hpL : algebraMap A (Localization.Away (pPos * pNeg)) pPos *
        locAwayMulL pPos pNeg (mkInv A pPos) = 1 := by
      have : locAwayMulL pPos pNeg (algebraMap A _ pPos) = algebraMap A _ pPos := by
        dsimp only [locAwayMulL]; rw [IsLocalization.Away.lift_eq]
      rw [← this, ← map_mul, mul_mkInv, map_one]
    have hpR : algebraMap A (Localization.Away (pPos * pNeg)) pNeg *
        locAwayMulR pPos pNeg (mkInv A pNeg) = 1 := by
      have : locAwayMulR pPos pNeg (algebraMap A _ pNeg) = algebraMap A _ pNeg := by
        dsimp only [locAwayMulR]; rw [IsLocalization.Away.lift_eq]
      rw [← this, ← map_mul, mul_mkInv, map_one]
    rw [hvL, hvR]
    apply (IsLocalization.map_units (Localization.Away (pPos * pNeg))
      (⟨pPos * pNeg, Submonoid.mem_powers _⟩ : Submonoid.powers (pPos * pNeg))).mul_left_cancel
    rw [mul_one, map_mul]
    calc algebraMap A _ pPos * algebraMap A _ pNeg *
          (algebraMap A _ vL * locAwayMulL pPos pNeg (mkInv A pPos) *
            -(algebraMap A _ vL * locAwayMulR pPos pNeg (mkInv A pNeg)))
        = -(algebraMap A _ vL ^ 2) *
            (algebraMap A _ pPos * locAwayMulL pPos pNeg (mkInv A pPos)) *
            (algebraMap A _ pNeg * locAwayMulR pPos pNeg (mkInv A pNeg)) := by ring
      _ = algebraMap A _ (-(vL ^ 2)) := by rw [hpL, hpR, mul_one, mul_one, map_neg, map_pow]
      _ = algebraMap A _ (pPos * pNeg) := by rw [hpPos_mul_pNeg]
      _ = algebraMap A _ pPos * algebraMap A _ pNeg := map_mul _ _ _
  have hprod1 : locAwayMulL pNeg pPos (P₂.φ (algebraMap P _ Polynomial.X)) *
      locAwayMulR pNeg pPos (P₄.φ (algebraMap P _ Polynomial.X)) = 1 := by
    rw [P₂.hφ_X, P₄.hφ_X]
    simp only [map_mul, hI_inv, map_neg]
    have hvL : locAwayMulL pNeg pPos (algebraMap A _ vL) = algebraMap A _ vL := by
      dsimp only [locAwayMulL]; rw [IsLocalization.Away.lift_eq]
    have hvR : locAwayMulR pNeg pPos (algebraMap A _ vL) = algebraMap A _ vL := by
      dsimp only [locAwayMulR]; rw [IsLocalization.Away.lift_eq]
    have hIL : locAwayMulL pNeg pPos (algebraMap L (Localization.Away pNeg) I) = algebraMap L _ I := by
      dsimp only [locAwayMulL]
      change IsLocalization.Away.lift pNeg _ (algebraMap A _ (algebraMap L A I)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L A _ I).symm
    have hIR : locAwayMulR pNeg pPos (algebraMap L (Localization.Away pPos) I) = algebraMap L _ I := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift pPos _ (algebraMap A _ (algebraMap L A I)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L A _ I).symm
    have hpL : algebraMap A (Localization.Away (pNeg * pPos)) pNeg *
        locAwayMulL pNeg pPos (mkInv A pNeg) = 1 := by
      have : locAwayMulL pNeg pPos (algebraMap A _ pNeg) = algebraMap A _ pNeg := by
        dsimp only [locAwayMulL]; rw [IsLocalization.Away.lift_eq]
      rw [← this, ← map_mul, mul_mkInv, map_one]
    have hpR : algebraMap A (Localization.Away (pNeg * pPos)) pPos *
        locAwayMulR pNeg pPos (mkInv A pPos) = 1 := by
      have : locAwayMulR pNeg pPos (algebraMap A _ pPos) = algebraMap A _ pPos := by
        dsimp only [locAwayMulR]; rw [IsLocalization.Away.lift_eq]
      rw [← this, ← map_mul, mul_mkInv, map_one]
    have hI2a : algebraMap L (Localization.Away (pNeg * pPos)) I ^ 2 = -1 := by
      rw [← map_pow, hI2, map_neg, map_one]
    rw [hvL, hvR, hIL, hIR]
    apply (IsLocalization.map_units (Localization.Away (pNeg * pPos))
      (⟨pNeg * pPos, Submonoid.mem_powers _⟩ : Submonoid.powers (pNeg * pPos))).mul_left_cancel
    rw [mul_one, map_mul]
    calc algebraMap A _ pNeg * algebraMap A _ pPos *
          (-(algebraMap L _ I) * algebraMap A _ vL * locAwayMulL pNeg pPos (mkInv A pNeg) *
            (-(algebraMap L _ I) * algebraMap A _ vL * locAwayMulR pNeg pPos (mkInv A pPos)))
        = (algebraMap L _ I ^ 2) * algebraMap A _ vL ^ 2 *
            (algebraMap A _ pNeg * locAwayMulL pNeg pPos (mkInv A pNeg)) *
            (algebraMap A _ pPos * locAwayMulR pNeg pPos (mkInv A pPos)) := by ring
      _ = algebraMap A _ (-(vL ^ 2)) := by rw [hI2a, hpL, hpR]; simp [map_neg, map_pow]
      _ = algebraMap A _ (pNeg * pPos) := by rw [mul_comm pNeg pPos, hpPos_mul_pNeg]
      _ = algebraMap A _ pNeg * algebraMap A _ pPos := map_mul _ _ _
  let φ₀ := mkConicChartHom pPos pNeg hp_sum qPos rPos P₁.φ P₃.φ hprod0
  let φ₁ := mkConicChartHom pNeg pPos (by rw [add_comm]; exact hp_sum) qNeg rNeg P₂.φ P₄.φ hprod1
  -- Glue φ₀, φ₁ to φ : Conic L ⟶ P1 L
  have hφ_glue : Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ φ₀.1 =
      (conicTransitionMap L).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ φ₁.1 := by
    let pPosL : conicLocRing L := algebraMap A (conicLocRing L) pPos
    let pNegL : conicLocRing L := algebraMap A (conicLocRing L) pNeg
    have hsumL : IsUnit (pPosL + pNegL) := by
      rw [show pPosL + pNegL = algebraMap A (conicLocRing L) (pPos + pNeg) from (map_add _ _ _).symm]
      exact hp_sum.map _
    apply specPair_hom_ext pPosL pNegL hsumL
    · let iL : conicLocRing L →+* Localization.Away pPosL :=
        algebraMap (conicLocRing L) (Localization.Away pPosL)
      let kA : A →+* conicLocRing L := algebraMap A (conicLocRing L)
      let jL : L →+* Localization.Away pPosL := iL.comp (algebraMap L (conicLocRing L))
      let gL : A →+* Localization.Away pPosL := iL.comp kA
      have hgL_unit : IsUnit (gL pPos) := IsLocalization.Away.algebraMap_isUnit pPosL
      let lL : Localization.Away pPos →+* Localization.Away pPosL :=
        IsLocalization.Away.lift (S := Localization.Away pPos) (P := Localization.Away pPosL) pPos
          (g := gL) hgL_unit
      let tMap : conicLocRing L →+* Localization.Away pPosL :=
        iL.comp (conicTransitionHom L).toRingHom
      have ht_pNeg : tMap pNegL =
          iL (algebraMap L (conicLocRing L) (-I) * mkInv A uL) * iL pPosL := by
        simp only [tMap, RingHom.comp_apply, pNegL, pPosL, pNeg, pPos, map_add, map_one, map_mul,
          map_neg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← IsScalarTower.algebraMap_apply L A (conicLocRing L) I,
          (conicTransitionHom L).commutes I, hcT_u]
        have hI2c : jL I ^ 2 = -1 := by
          rw [← map_pow, hI2, map_neg, map_one]
        have hu1 : iL (kA uL) * iL (mkInv A uL) = 1 := by
          rw [← map_mul, mul_mkInv, map_one]
        change 1 + -(jL I) * iL (mkInv A uL) = -(jL I) * iL (mkInv A uL) * (1 + jL I * iL (kA uL))
        calc 1 + -(jL I) * iL (mkInv A uL)
            = iL (kA uL) * iL (mkInv A uL) - jL I * iL (mkInv A uL) := by rw [hu1]; ring
          _ = -(jL I) * iL (mkInv A uL) - jL I ^ 2 * (iL (kA uL) * iL (mkInv A uL)) := by
              rw [hI2c]; ring
          _ = -(jL I) * iL (mkInv A uL) * (1 + jL I * iL (kA uL)) := by ring
      have ht_unit : IsUnit (tMap.comp kA pNeg) := by
        change IsUnit (tMap pNegL); rw [ht_pNeg]
        have hu1 : IsUnit (iL (algebraMap L (conicLocRing L) (-I) * mkInv A uL)) := by
          apply IsUnit.map; exact ((Ne.isUnit (neg_ne_zero.mpr hI_ne)).map _).mul (mkInv_isUnit A uL)
        exact hu1.mul (IsLocalization.Away.algebraMap_isUnit pPosL)
      let lR : Localization.Away pNeg →+* Localization.Away pPosL :=
        IsLocalization.Away.lift (S := Localization.Away pNeg) (P := Localization.Away pPosL) pNeg
          (g := tMap.comp kA) ht_unit
      have hl_fac : Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pPosL))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) =
          Spec.map (CommRingCat.ofHom lL) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away pPos))) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away pPos)
          (P := Localization.Away pPosL) pPos hgL_unit a).symm
      have hr_fac : Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pPosL))) ≫
            (conicTransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) =
          Spec.map (CommRingCat.ofHom lR) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away pNeg))) := by
        change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (conicTransitionHom L).toRingHom) ≫ Spec.map _ = _
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away pNeg)
          (P := Localization.Away pPosL) pNeg ht_unit a).symm
      rw [← Category.assoc _ (Spec.map _), hl_fac, Category.assoc, φ₀.2.1,
        ← Category.assoc _ (conicTransitionMap L).1,
        show (Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pPosL))) ≫
            (conicTransitionMap L).1) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ φ₁.1 =
          (Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pPosL))) ≫
            (conicTransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L)))) ≫ φ₁.1 by
          simp only [Category.assoc],
        hr_fac, Category.assoc, φ₁.2.1]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg (· ≫ ιP₀); apply congrArg Spec.map; apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro r
        change lL (P₁.φ (algebraMap L _ r)) = lR (P₂.φ (algebraMap L _ r))
        rw [P₁.φ.commutes, P₂.φ.commutes]
        change lL (algebraMap A _ (algebraMap L A r)) = lR (algebraMap A _ (algebraMap L A r))
        dsimp only [lL, lR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
        change iL (algebraMap L (conicLocRing L) r) =
          iL ((conicTransitionHom L) (algebraMap L (conicLocRing L) r))
        rw [(conicTransitionHom L).commutes]
      · change lL (P₁.φ (algebraMap P _ Polynomial.X)) = lR (P₂.φ (algebraMap P _ Polynomial.X))
        rw [P₁.hφ_X, P₂.hφ_X]
        simp only [map_mul, inv_one, hI_inv, map_one, one_mul, map_neg]
        have hl_inv : algebraMap (conicLocRing L) (Localization.Away pPosL) pPosL *
            lL (mkInv A pPos) = 1 := by
          have : lL (algebraMap A _ pPos) = algebraMap (conicLocRing L) _ pPosL := by
            dsimp only [lL]; exact IsLocalization.Away.lift_eq pPos _ pPos
          rw [← this, ← map_mul, mul_mkInv, map_one]
        have hr_inv : tMap pNegL * lR (mkInv A pNeg) = 1 := by
          have : lR (algebraMap A _ pNeg) = tMap pNegL := by
            dsimp only [lR]; exact IsLocalization.Away.lift_eq pNeg _ pNeg
          rw [← this, ← map_mul, mul_mkInv, map_one]
        have hlv : lL (algebraMap A _ vL) =
            algebraMap (conicLocRing L) _ (algebraMap A _ vL) := by
          dsimp only [lL]; exact IsLocalization.Away.lift_eq pPos _ vL
        have hrv : lR (algebraMap A _ vL) =
            iL (kA vL) * iL (mkInv A uL) := by
          rw [show lR (algebraMap A _ vL) = tMap (kA vL) from
            IsLocalization.Away.lift_eq (S := Localization.Away pNeg)
              (P := Localization.Away pPosL) pNeg ht_unit vL]
          change iL ((conicTransitionHom L) (algebraMap A (conicLocRing L) vL)) = iL (kA vL) * iL (mkInv A uL)
          rw [hcT_v, map_mul]
        have hrI : lR (algebraMap L (Localization.Away pNeg) I) =
            iL (algebraMap L (conicLocRing L) I) := by
          change lR (algebraMap A _ (algebraMap L A I)) = iL (algebraMap L (conicLocRing L) I)
          rw [show lR (algebraMap A _ (algebraMap L A I)) = tMap (kA (algebraMap L A I)) from
            IsLocalization.Away.lift_eq (S := Localization.Away pNeg)
              (P := Localization.Away pPosL) pNeg ht_unit (algebraMap L A I)]
          change iL ((conicTransitionHom L) (algebraMap L (conicLocRing L) I)) =
            iL (algebraMap L (conicLocRing L) I)
          rw [(conicTransitionHom L).commutes]
        rw [hlv, hrv, hrI]
        apply ht_unit.mul_left_cancel
        change tMap pNegL * _ = tMap pNegL * _
        rw [show tMap pNegL * (-(algebraMap (conicLocRing L) _ (algebraMap L _ I)) *
              (algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
                algebraMap (conicLocRing L) _ (mkInv A uL)) * lR (mkInv A pNeg)) =
            -(algebraMap (conicLocRing L) _ (algebraMap L _ I)) *
              algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
              algebraMap (conicLocRing L) _ (mkInv A uL) * (tMap pNegL * lR (mkInv A pNeg)) by ring,
          hr_inv, mul_one, ht_pNeg, map_mul, map_neg, map_neg]
        calc -(algebraMap (conicLocRing L) _ (algebraMap L _ I)) *
              algebraMap (conicLocRing L) _ (mkInv A uL) *
              algebraMap (conicLocRing L) _ pPosL *
              (algebraMap (conicLocRing L) _ (algebraMap A _ vL) * lL (mkInv A pPos))
            = -(algebraMap (conicLocRing L) _ (algebraMap L _ I)) *
                algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
                algebraMap (conicLocRing L) _ (mkInv A uL) *
                (algebraMap (conicLocRing L) _ pPosL * lL (mkInv A pPos)) := by ring
          _ = -(algebraMap (conicLocRing L) _ (algebraMap L _ I)) *
                algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
                algebraMap (conicLocRing L) _ (mkInv A uL) := by rw [hl_inv, mul_one]
    · let iL : conicLocRing L →+* Localization.Away pNegL :=
        algebraMap (conicLocRing L) (Localization.Away pNegL)
      let kA : A →+* conicLocRing L := algebraMap A (conicLocRing L)
      let jL : L →+* Localization.Away pNegL := iL.comp (algebraMap L (conicLocRing L))
      let gL : A →+* Localization.Away pNegL := iL.comp kA
      have hgL_unit : IsUnit (gL pNeg) := IsLocalization.Away.algebraMap_isUnit pNegL
      let lL : Localization.Away pNeg →+* Localization.Away pNegL :=
        IsLocalization.Away.lift (S := Localization.Away pNeg) (P := Localization.Away pNegL) pNeg
          (g := gL) hgL_unit
      let tMap : conicLocRing L →+* Localization.Away pNegL :=
        iL.comp (conicTransitionHom L).toRingHom
      have ht_pPos : tMap pPosL =
          iL (algebraMap L (conicLocRing L) I * mkInv A uL) * iL pNegL := by
        simp only [tMap, RingHom.comp_apply, pNegL, pPosL, pNeg, pPos, map_add, map_one, map_mul,
          map_neg, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← IsScalarTower.algebraMap_apply L A (conicLocRing L) I,
          (conicTransitionHom L).commutes I, hcT_u]
        have hI2c : jL I ^ 2 = -1 := by
          rw [← map_pow, hI2, map_neg, map_one]
        have hu1 : iL (kA uL) * iL (mkInv A uL) = 1 := by
          rw [← map_mul, mul_mkInv, map_one]
        change 1 + jL I * iL (mkInv A uL) = jL I * iL (mkInv A uL) * (1 + -(jL I) * iL (kA uL))
        calc 1 + jL I * iL (mkInv A uL)
            = iL (kA uL) * iL (mkInv A uL) + jL I * iL (mkInv A uL) := by rw [hu1]
          _ = jL I * iL (mkInv A uL) - jL I ^ 2 * (iL (kA uL) * iL (mkInv A uL)) := by
              rw [hI2c]; ring
          _ = jL I * iL (mkInv A uL) * (1 + -(jL I) * iL (kA uL)) := by ring
      have ht_unit : IsUnit (tMap.comp kA pPos) := by
        change IsUnit (tMap pPosL); rw [ht_pPos]
        have hu1 : IsUnit (iL (algebraMap L (conicLocRing L) I * mkInv A uL)) := by
          apply IsUnit.map; exact ((Ne.isUnit hI_ne).map _).mul (mkInv_isUnit A uL)
        exact hu1.mul (IsLocalization.Away.algebraMap_isUnit pNegL)
      let lR : Localization.Away pPos →+* Localization.Away pNegL :=
        IsLocalization.Away.lift (S := Localization.Away pPos) (P := Localization.Away pNegL) pPos
          (g := tMap.comp kA) ht_unit
      have hl_fac : Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pNegL))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) =
          Spec.map (CommRingCat.ofHom lL) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away pNeg))) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away pNeg)
          (P := Localization.Away pNegL) pNeg hgL_unit a).symm
      have hr_fac : Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pNegL))) ≫
            (conicTransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) =
          Spec.map (CommRingCat.ofHom lR) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away pPos))) := by
        change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (conicTransitionHom L).toRingHom) ≫ Spec.map _ = _
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away pPos)
          (P := Localization.Away pNegL) pPos ht_unit a).symm
      rw [← Category.assoc _ (Spec.map _), hl_fac, Category.assoc, φ₀.2.2,
        ← Category.assoc _ (conicTransitionMap L).1,
        show (Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pNegL))) ≫
            (conicTransitionMap L).1) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ φ₁.1 =
          (Spec.map (CommRingCat.ofHom (algebraMap (conicLocRing L) (Localization.Away pNegL))) ≫
            (conicTransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L)))) ≫ φ₁.1 by
          simp only [Category.assoc],
        hr_fac, Category.assoc, φ₁.2.2]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg (· ≫ ιP₁); apply congrArg Spec.map; apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro r
        change lL (P₃.φ (algebraMap L _ r)) = lR (P₄.φ (algebraMap L _ r))
        rw [P₃.φ.commutes, P₄.φ.commutes]
        change lL (algebraMap A _ (algebraMap L A r)) = lR (algebraMap A _ (algebraMap L A r))
        dsimp only [lL, lR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
        change iL (algebraMap L (conicLocRing L) r) =
          iL ((conicTransitionHom L) (algebraMap L (conicLocRing L) r))
        rw [(conicTransitionHom L).commutes]
      · change lL (P₃.φ (algebraMap P _ Polynomial.X)) = lR (P₄.φ (algebraMap P _ Polynomial.X))
        rw [P₃.hφ_X, P₄.hφ_X]
        simp only [map_mul, inv_neg, inv_one, hI_inv, map_neg, map_one, neg_mul, one_mul]
        have hl_inv : algebraMap (conicLocRing L) (Localization.Away pNegL) pNegL *
            lL (mkInv A pNeg) = 1 := by
          have : lL (algebraMap A _ pNeg) = algebraMap (conicLocRing L) _ pNegL := by
            dsimp only [lL]; exact IsLocalization.Away.lift_eq pNeg _ pNeg
          rw [← this, ← map_mul, mul_mkInv, map_one]
        have hr_inv : tMap pPosL * lR (mkInv A pPos) = 1 := by
          have : lR (algebraMap A _ pPos) = tMap pPosL := by
            dsimp only [lR]; exact IsLocalization.Away.lift_eq pPos _ pPos
          rw [← this, ← map_mul, mul_mkInv, map_one]
        have hlv : lL (algebraMap A _ vL) =
            algebraMap (conicLocRing L) _ (algebraMap A _ vL) := by
          dsimp only [lL]; exact IsLocalization.Away.lift_eq pNeg _ vL
        have hrv : lR (algebraMap A _ vL) =
            iL (kA vL) * iL (mkInv A uL) := by
          rw [show lR (algebraMap A _ vL) = tMap (kA vL) from
            IsLocalization.Away.lift_eq (S := Localization.Away pPos)
              (P := Localization.Away pNegL) pPos ht_unit vL]
          change iL ((conicTransitionHom L) (algebraMap A (conicLocRing L) vL)) = iL (kA vL) * iL (mkInv A uL)
          rw [hcT_v, map_mul]
        have hrI : lR (algebraMap L (Localization.Away pPos) I) =
            iL (algebraMap L (conicLocRing L) I) := by
          change lR (algebraMap A _ (algebraMap L A I)) = iL (algebraMap L (conicLocRing L) I)
          rw [show lR (algebraMap A _ (algebraMap L A I)) = tMap (kA (algebraMap L A I)) from
            IsLocalization.Away.lift_eq (S := Localization.Away pPos)
              (P := Localization.Away pNegL) pPos ht_unit (algebraMap L A I)]
          change iL ((conicTransitionHom L) (algebraMap L (conicLocRing L) I)) =
            iL (algebraMap L (conicLocRing L) I)
          rw [(conicTransitionHom L).commutes]
        rw [hlv, hrv, hrI]
        apply ht_unit.mul_left_cancel
        change tMap pPosL * _ = tMap pPosL * _
        rw [show tMap pPosL * (-(algebraMap (conicLocRing L) _ (algebraMap L _ I) *
              (algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
                algebraMap (conicLocRing L) _ (mkInv A uL)) * lR (mkInv A pPos))) =
            -(algebraMap (conicLocRing L) _ (algebraMap L _ I) *
              algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
              algebraMap (conicLocRing L) _ (mkInv A uL) * (tMap pPosL * lR (mkInv A pPos))) by ring,
          hr_inv, mul_one, ht_pPos, map_mul]
        calc algebraMap (conicLocRing L) _ (algebraMap L _ I) *
              algebraMap (conicLocRing L) _ (mkInv A uL) *
              algebraMap (conicLocRing L) _ pNegL *
              -(algebraMap (conicLocRing L) _ (algebraMap A _ vL) * lL (mkInv A pNeg))
            = -(algebraMap (conicLocRing L) _ (algebraMap L _ I) *
                algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
                algebraMap (conicLocRing L) _ (mkInv A uL) *
                (algebraMap (conicLocRing L) _ pNegL * lL (mkInv A pNeg))) := by ring
          _ = -(algebraMap (conicLocRing L) _ (algebraMap L _ I) *
                algebraMap (conicLocRing L) _ (algebraMap A _ vL) *
                algebraMap (conicLocRing L) _ (mkInv A uL)) := by rw [hl_inv, mul_one]
  let φ : Conic L ⟶ P1 L := twoChartGlueHom _ _ _ _ φ₀.1 φ₁.1 hφ_glue
  have hιC₀φ : ιC₀ ≫ φ = φ₀.1 := twoChartGlue_ι_glueHom _ _ _ _ _ _ _ false
  have hιC₁φ : ιC₁ ≫ φ = φ₁.1 := twoChartGlue_ι_glueHom _ _ _ _ _ _ _ true
  -- Inverse direction: glue ψ₀, ψ₁ to ψ : P1 L ⟶ Conic L
  have mkP1ChartHom : ∀ (a b : P) (hab : IsUnit (a + b)) (α β : A)
      (fL : Localization.Away α →ₐ[L] Localization.Away a)
      (fR : Localization.Away β →ₐ[L] Localization.Away b)
      (hu_prod : locAwayMulL a b (fL (algebraMap A _ uL)) *
        locAwayMulR a b (fR (algebraMap A _ uL)) = 1)
      (hv_eq : locAwayMulL a b (fL (algebraMap A _ vL)) *
        locAwayMulR a b (fR (algebraMap A _ uL)) =
        locAwayMulR a b (fR (algebraMap A _ vL))),
      { g : Spec (CommRingCat.of P) ⟶ Conic L //
        Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away a))) ≫ g =
          Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away α))) ≫ ιC₀ ∧
        Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away b))) ≫ g =
          Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away β))) ≫ ιC₁ } := by
    intro a b hab α β fL fR hu_prod hv_eq
    let hBase : A →+* Localization.Away (a * b) :=
      (locAwayMulL a b).comp (fL.toRingHom.comp (algebraMap A (Localization.Away α)))
    let yU := locAwayMulL a b (fL (algebraMap A _ uL))
    let yV := locAwayMulL a b (fL (algebraMap A _ vL))
    let yU' := locAwayMulR a b (fR (algebraMap A _ uL))
    let yV' := locAwayMulR a b (fR (algebraMap A _ vL))
    have hunit : IsUnit (hBase (conicU L)) := IsUnit.of_mul_eq_one yU' hu_prod
    let hLift : conicLocRing L →+* Localization.Away (a * b) :=
      IsLocalization.Away.lift (S := conicLocRing L) (conicU L) hunit
    have hL_fac : hLift.comp (algebraMap A (conicLocRing L)) = hBase :=
      IsLocalization.Away.lift_comp (conicU L) hunit
    have hR_fac : (hLift.comp (conicTransitionHom L).toRingHom).comp (algebraMap A (conicLocRing L)) =
        (locAwayMulR a b).comp (fR.toRingHom.comp (algebraMap A (Localization.Away β))) := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change hLift ((conicTransitionHom L) (algebraMap L (conicLocRing L) r)) =
          locAwayMulR a b (fR (algebraMap L _ r))
        rw [(conicTransitionHom L).commutes, fR.commutes]
        change hLift (algebraMap A (conicLocRing L) (algebraMap L A r)) = _
        rw [IsLocalization.Away.lift_eq]
        change locAwayMulL a b (fL (algebraMap L _ r)) = _
        rw [fL.commutes]
        change locAwayMulL a b (algebraMap P _ (algebraMap L P r)) =
          locAwayMulR a b (algebraMap P _ (algebraMap L P r))
        dsimp only [locAwayMulL, locAwayMulR]
        rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
      · intro i
        have hu_inv : hLift (mkInv A uL) = yU' := by
          apply hunit.mul_left_cancel
          have hl : hLift (algebraMap A (conicLocRing L) uL) * hLift (mkInv A uL) = 1 := by
            rw [← map_mul, mul_mkInv, map_one]
          have h1 : hLift (algebraMap A (conicLocRing L) uL) = yU :=
            IsLocalization.Away.lift_eq (conicU L) hunit uL
          rw [h1] at hl
          exact hl.trans hu_prod.symm
        fin_cases i
        · change hLift ((conicTransitionHom L) (algebraMap A (conicLocRing L) uL)) = yU'
          rw [hcT_u, hu_inv]
        · change hLift ((conicTransitionHom L) (algebraMap A (conicLocRing L) vL)) = yV'
          rw [hcT_v, map_mul, hu_inv,
            show hLift (algebraMap A (conicLocRing L) vL) = yV from
              IsLocalization.Away.lift_eq (conicU L) hunit vL, hv_eq]
    let hg : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
          (Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away α))) ≫ ιC₀) =
        Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
          (Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away β))) ≫ ιC₁) := by
      have h1 : Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
            Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away α))) =
          Spec.map (CommRingCat.ofHom hLift) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) := by
        rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; exact hL_fac.symm
      have h2 : Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
            Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away β))) =
          Spec.map (CommRingCat.ofHom hLift) ≫
            (conicTransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) := by
        rw [← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
        change Spec.map (CommRingCat.ofHom ((locAwayMulR a b).comp
            (fR.toRingHom.comp (algebraMap A (Localization.Away β))))) =
          Spec.map (CommRingCat.ofHom hLift) ≫
            Spec.map (CommRingCat.ofHom (conicTransitionHom L).toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L)))
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; exact hR_fac.symm
      calc Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
            Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
            Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away α))) ≫ ιC₀
          = (Spec.map (CommRingCat.ofHom (locAwayMulL a b)) ≫
              Spec.map (CommRingCat.ofHom fL.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away α)))) ≫ ιC₀ := by
            simp only [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom hLift) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L)))) ≫ ιC₀ := by rw [h1]
        _ = Spec.map (CommRingCat.ofHom hLift) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ ιC₀ := Category.assoc _ _ _
        _ = Spec.map (CommRingCat.ofHom hLift) ≫
              (conicTransitionMap L).1 ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L))) ≫ ιC₁ := by rw [hglueC]
        _ = (Spec.map (CommRingCat.ofHom hLift) ≫
              (conicTransitionMap L).1 ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (conicLocRing L)))) ≫ ιC₁ := by
            simp only [Category.assoc]
        _ = (Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
              Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away β)))) ≫ ιC₁ := by rw [← h2]
        _ = Spec.map (CommRingCat.ofHom (locAwayMulR a b)) ≫
              Spec.map (CommRingCat.ofHom fR.toRingHom) ≫
              Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away β))) ≫ ιC₁ := by
            simp only [Category.assoc]
    exact ⟨specPairGlue a b hab _ _ hg,
      specPairGlue_fac_left a b hab _ _ hg,
      specPairGlue_fac_right a b hab _ _ hg⟩
  have hq_prod : locAwayMulL qPos qNeg (P₁.ψ (algebraMap A _ uL)) *
      locAwayMulR qPos qNeg (P₂.ψ (algebraMap A _ uL)) = 1 := by
    rw [P₁.hψ_u, P₂.hψ_u, hqPos_bar, hqNeg_bar, neg_neg]
    have hIL : locAwayMulL qPos qNeg (algebraMap L (Localization.Away qPos) (-I)) = algebraMap L _ (-I) := by
      dsimp only [locAwayMulL]
      change IsLocalization.Away.lift qPos _ (algebraMap P _ (algebraMap L P (-I))) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have hIR : locAwayMulR qPos qNeg (algebraMap L (Localization.Away qNeg) I) = algebraMap L _ I := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift qNeg _ (algebraMap P _ (algebraMap L P I)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have hqL : locAwayMulL qPos qNeg (algebraMap P _ qNeg) = algebraMap P _ qNeg := by
      dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq qPos _ qNeg
    have hqR : locAwayMulR qPos qNeg (algebraMap P _ qPos) = algebraMap P _ qPos := by
      dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq qNeg _ qPos
    have hiL : algebraMap P (Localization.Away (qPos * qNeg)) qPos *
        locAwayMulL qPos qNeg (mkInv P qPos) = 1 := by
      have : locAwayMulL qPos qNeg (algebraMap P _ qPos) = algebraMap P _ qPos := by
        dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq qPos _ qPos
      rw [← this, ← map_mul, mul_mkInv, map_one]
    have hiR : algebraMap P (Localization.Away (qPos * qNeg)) qNeg *
        locAwayMulR qPos qNeg (mkInv P qNeg) = 1 := by
      have : locAwayMulR qPos qNeg (algebraMap P _ qNeg) = algebraMap P _ qNeg := by
        dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq qNeg _ qNeg
      rw [← this, ← map_mul, mul_mkInv, map_one]
    simp only [map_mul]
    rw [hIL, hIR, hqL, hqR]
    have hIc : algebraMap L (Localization.Away (qPos * qNeg)) (-I) * algebraMap L _ I = 1 := by
      rw [← map_mul, show (-I) * I = -(I ^ 2) by ring, hI2, neg_neg, map_one]
    calc algebraMap L _ (-I) * algebraMap P _ qNeg * locAwayMulL qPos qNeg (mkInv P qPos) *
          (algebraMap L _ I * algebraMap P _ qPos * locAwayMulR qPos qNeg (mkInv P qNeg))
        = (algebraMap L _ (-I) * algebraMap L _ I) *
            (algebraMap P _ qPos * locAwayMulL qPos qNeg (mkInv P qPos)) *
            (algebraMap P _ qNeg * locAwayMulR qPos qNeg (mkInv P qNeg)) := by ring
      _ = 1 := by rw [hIc, hiL, hiR, mul_one, mul_one]
  have hq_v : locAwayMulL qPos qNeg (P₁.ψ (algebraMap A _ vL)) *
      locAwayMulR qPos qNeg (P₂.ψ (algebraMap A _ uL)) =
      locAwayMulR qPos qNeg (P₂.ψ (algebraMap A _ vL)) := by
    rw [P₁.hψ_v, P₂.hψ_u, P₂.hψ_v, hqNeg_bar, neg_neg]
    have hIR : locAwayMulR qPos qNeg (algebraMap L (Localization.Away qNeg) I) = algebraMap L _ I := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift qNeg _ (algebraMap P _ (algebraMap L P I)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have h2L : locAwayMulL qPos qNeg (algebraMap L (Localization.Away qPos) 2) = algebraMap L _ 2 := by
      dsimp only [locAwayMulL]
      change IsLocalization.Away.lift qPos _ (algebraMap P _ (algebraMap L P 2)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have h1L : locAwayMulL qPos qNeg (algebraMap L (Localization.Away qPos) 1) = 1 := by
      rw [map_one, map_one]
    have h2IR : locAwayMulR qPos qNeg (algebraMap L (Localization.Away qNeg) (2 * I)) =
        algebraMap L _ 2 * algebraMap L _ I := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift qNeg _ (algebraMap P _ (algebraMap L P (2 * I))) = _
      rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply L P _, map_mul]
    have hXL : locAwayMulL qPos qNeg (algebraMap P _ Polynomial.X) = algebraMap P _ Polynomial.X := by
      dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq qPos _ Polynomial.X
    have hXR : locAwayMulR qPos qNeg (algebraMap P _ Polynomial.X) = algebraMap P _ Polynomial.X := by
      dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq qNeg _ Polynomial.X
    have hqR : locAwayMulR qPos qNeg (algebraMap P _ qPos) = algebraMap P _ qPos := by
      dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq qNeg _ qPos
    have hiL : algebraMap P (Localization.Away (qPos * qNeg)) qPos *
        locAwayMulL qPos qNeg (mkInv P qPos) = 1 := by
      have : locAwayMulL qPos qNeg (algebraMap P _ qPos) = algebraMap P _ qPos := by
        dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq qPos _ qPos
      rw [← this, ← map_mul, mul_mkInv, map_one]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      h2L, h1L, mul_one, hXL, hIR, hqR, h2IR, hXR]
    calc algebraMap L _ 2 * algebraMap P _ Polynomial.X * locAwayMulL qPos qNeg (mkInv P qPos) *
          (algebraMap L _ I * algebraMap P _ qPos * locAwayMulR qPos qNeg (mkInv P qNeg))
        = algebraMap L _ 2 * algebraMap L _ I * algebraMap P _ Polynomial.X *
            locAwayMulR qPos qNeg (mkInv P qNeg) *
            (algebraMap P _ qPos * locAwayMulL qPos qNeg (mkInv P qPos)) := by ring
      _ = algebraMap L _ 2 * algebraMap L _ I * algebraMap P _ Polynomial.X *
            locAwayMulR qPos qNeg (mkInv P qNeg) := by rw [hiL, mul_one]
  have hr_prod : locAwayMulL rPos rNeg (P₃.ψ (algebraMap A _ uL)) *
      locAwayMulR rPos rNeg (P₄.ψ (algebraMap A _ uL)) = 1 := by
    rw [P₃.hψ_u, P₄.hψ_u, hrPos_bar, hrNeg_bar, neg_neg]
    have hIL : locAwayMulL rPos rNeg (algebraMap L (Localization.Away rPos) I) = algebraMap L _ I := by
      dsimp only [locAwayMulL]
      change IsLocalization.Away.lift rPos _ (algebraMap P _ (algebraMap L P I)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have hIR : locAwayMulR rPos rNeg (algebraMap L (Localization.Away rNeg) (-I)) = algebraMap L _ (-I) := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift rNeg _ (algebraMap P _ (algebraMap L P (-I))) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have hqL : locAwayMulL rPos rNeg (algebraMap P _ rNeg) = algebraMap P _ rNeg := by
      dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq rPos _ rNeg
    have hqR : locAwayMulR rPos rNeg (algebraMap P _ rPos) = algebraMap P _ rPos := by
      dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq rNeg _ rPos
    have hiL : algebraMap P (Localization.Away (rPos * rNeg)) rPos *
        locAwayMulL rPos rNeg (mkInv P rPos) = 1 := by
      have : locAwayMulL rPos rNeg (algebraMap P _ rPos) = algebraMap P _ rPos := by
        dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq rPos _ rPos
      rw [← this, ← map_mul, mul_mkInv, map_one]
    have hiR : algebraMap P (Localization.Away (rPos * rNeg)) rNeg *
        locAwayMulR rPos rNeg (mkInv P rNeg) = 1 := by
      have : locAwayMulR rPos rNeg (algebraMap P _ rNeg) = algebraMap P _ rNeg := by
        dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq rNeg _ rNeg
      rw [← this, ← map_mul, mul_mkInv, map_one]
    simp only [map_mul]
    rw [hIL, hIR, hqL, hqR]
    have hIc : algebraMap L (Localization.Away (rPos * rNeg)) I * algebraMap L _ (-I) = 1 := by
      rw [← map_mul, show I * (-I) = -(I ^ 2) by ring, hI2, neg_neg, map_one]
    calc algebraMap L _ I * algebraMap P _ rNeg * locAwayMulL rPos rNeg (mkInv P rPos) *
          (algebraMap L _ (-I) * algebraMap P _ rPos * locAwayMulR rPos rNeg (mkInv P rNeg))
        = (algebraMap L _ I * algebraMap L _ (-I)) *
            (algebraMap P _ rPos * locAwayMulL rPos rNeg (mkInv P rPos)) *
            (algebraMap P _ rNeg * locAwayMulR rPos rNeg (mkInv P rNeg)) := by ring
      _ = 1 := by rw [hIc, hiL, hiR, mul_one, mul_one]
  have hr_v : locAwayMulL rPos rNeg (P₃.ψ (algebraMap A _ vL)) *
      locAwayMulR rPos rNeg (P₄.ψ (algebraMap A _ uL)) =
      locAwayMulR rPos rNeg (P₄.ψ (algebraMap A _ vL)) := by
    rw [P₃.hψ_v, P₄.hψ_u, P₄.hψ_v, hrNeg_bar]
    have hIR : locAwayMulR rPos rNeg (algebraMap L (Localization.Away rNeg) (-I)) = -algebraMap L _ I := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift rNeg _ (algebraMap P _ (algebraMap L P (-I))) = _
      rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply L P _, map_neg]
    have h2L : locAwayMulL rPos rNeg (algebraMap L (Localization.Away rPos) 2) =
        algebraMap L _ 2 := by
      dsimp only [locAwayMulL]
      change IsLocalization.Away.lift rPos _ (algebraMap P _ (algebraMap L P 2)) = _
      rw [IsLocalization.Away.lift_eq]; exact (IsScalarTower.algebraMap_apply L P _ _).symm
    have hn1L : locAwayMulL rPos rNeg (algebraMap L (Localization.Away rPos) (-1)) = -1 := by
      rw [map_neg, map_one, map_neg, map_one]
    have h2IR : locAwayMulR rPos rNeg (algebraMap L (Localization.Away rNeg) (2 * I)) =
        algebraMap L _ 2 * algebraMap L _ I := by
      dsimp only [locAwayMulR]
      change IsLocalization.Away.lift rNeg _ (algebraMap P _ (algebraMap L P (2 * I))) = _
      rw [IsLocalization.Away.lift_eq, ← IsScalarTower.algebraMap_apply L P _, map_mul]
    have hXL : locAwayMulL rPos rNeg (algebraMap P _ Polynomial.X) = algebraMap P _ Polynomial.X := by
      dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq rPos _ Polynomial.X
    have hXR : locAwayMulR rPos rNeg (algebraMap P _ Polynomial.X) = algebraMap P _ Polynomial.X := by
      dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq rNeg _ Polynomial.X
    have hqR : locAwayMulR rPos rNeg (algebraMap P _ rPos) = algebraMap P _ rPos := by
      dsimp only [locAwayMulR]; exact IsLocalization.Away.lift_eq rNeg _ rPos
    have hiL : algebraMap P (Localization.Away (rPos * rNeg)) rPos *
        locAwayMulL rPos rNeg (mkInv P rPos) = 1 := by
      have : locAwayMulL rPos rNeg (algebraMap P _ rPos) = algebraMap P _ rPos := by
        dsimp only [locAwayMulL]; exact IsLocalization.Away.lift_eq rPos _ rPos
      rw [← this, ← map_mul, mul_mkInv, map_one]
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      h2L, hn1L, mul_neg_one, hXL, hIR, hqR, h2IR, hXR]
    calc -algebraMap L _ 2 * algebraMap P _ Polynomial.X * locAwayMulL rPos rNeg (mkInv P rPos) *
          (-algebraMap L _ I * algebraMap P _ rPos * locAwayMulR rPos rNeg (mkInv P rNeg))
        = algebraMap L _ 2 * algebraMap L _ I * algebraMap P _ Polynomial.X *
            locAwayMulR rPos rNeg (mkInv P rNeg) *
            (algebraMap P _ rPos * locAwayMulL rPos rNeg (mkInv P rPos)) := by ring
      _ = algebraMap L _ 2 * algebraMap L _ I * algebraMap P _ Polynomial.X *
            locAwayMulR rPos rNeg (mkInv P rNeg) := by rw [hiL, mul_one]
  let ψ₀ := mkP1ChartHom qPos qNeg hq_sum pPos pNeg P₁.ψ P₂.ψ hq_prod hq_v
  let ψ₁ := mkP1ChartHom rPos rNeg hr_sum pNeg pPos P₃.ψ P₄.ψ hr_prod hr_v
  -- Glue ψ₀, ψ₁ to ψ : P1 L ⟶ Conic L
  have hψ_glue : Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ψ₀.1 =
      (p1TransitionMap L).1 ≫
        Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ψ₁.1 := by
    let qPosL : p1LocRing L := algebraMap P (p1LocRing L) qPos
    let qNegL : p1LocRing L := algebraMap P (p1LocRing L) qNeg
    have hsumL : IsUnit (qPosL + qNegL) := by
      rw [show qPosL + qNegL = algebraMap P (p1LocRing L) (qPos + qNeg) from (map_add _ _ _).symm]
      exact hq_sum.map _
    apply specPair_hom_ext qPosL qNegL hsumL
    · let iL : p1LocRing L →+* Localization.Away qPosL :=
        algebraMap (p1LocRing L) (Localization.Away qPosL)
      let kP : P →+* p1LocRing L := algebraMap P (p1LocRing L)
      let jL : L →+* Localization.Away qPosL := iL.comp (algebraMap L (p1LocRing L))
      let gL : P →+* Localization.Away qPosL := iL.comp kP
      have hgL_unit : IsUnit (gL qPos) := IsLocalization.Away.algebraMap_isUnit qPosL
      let lL : Localization.Away qPos →+* Localization.Away qPosL :=
        IsLocalization.Away.lift (S := Localization.Away qPos) (P := Localization.Away qPosL) qPos
          (g := gL) hgL_unit
      let tMap : p1LocRing L →+* Localization.Away qPosL :=
        iL.comp (p1TransitionHom L).toRingHom
      let xi : Localization.Away qPosL := iL (mkInv P Polynomial.X)
      have hXxi : iL (kP Polynomial.X) * xi = 1 := by
        dsimp only [xi]; rw [← map_mul, mul_mkInv, map_one]
      have ht_rPos : tMap (kP rPos) = -(xi ^ 2) * iL qPosL := by
        simp only [tMap, RingHom.comp_apply, rPos, qPosL, qPos, neg_sq, one_pow, map_sub, map_one,
          map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.C_1, one_mul]
        rw [hp1T_X]
        calc 1 - xi ^ 2 = (iL (kP Polynomial.X) * xi) ^ 2 - xi ^ 2 := by rw [hXxi, one_pow]
          _ = -(xi ^ 2) * (1 - iL (kP Polynomial.X) ^ 2) := by ring
      have ht_rNeg : tMap (kP rNeg) = xi ^ 2 * iL qNegL := by
        simp only [tMap, RingHom.comp_apply, rNeg, qNegL, qNeg, hI2, map_neg, map_one, neg_mul,
          one_mul, sub_neg_eq_add, map_add, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hp1T_X]
        calc 1 + xi ^ 2 = (iL (kP Polynomial.X) * xi) ^ 2 + xi ^ 2 := by rw [hXxi, one_pow]
          _ = xi ^ 2 * (1 + iL (kP Polynomial.X) ^ 2) := by ring
      have ht_unit : IsUnit (tMap.comp kP rPos) := by
        change IsUnit (tMap (kP rPos))
        rw [ht_rPos]
        exact (((mkInv_isUnit P Polynomial.X).map iL).pow 2).neg.mul
          (IsLocalization.Away.algebraMap_isUnit qPosL)
      let lR : Localization.Away rPos →+* Localization.Away qPosL :=
        IsLocalization.Away.lift (S := Localization.Away rPos) (P := Localization.Away qPosL) rPos
          (g := tMap.comp kP) ht_unit
      have hl_fac : Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qPosL))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) =
          Spec.map (CommRingCat.ofHom lL) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away qPos))) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away qPos)
          (P := Localization.Away qPosL) qPos hgL_unit a).symm
      have hr_fac : Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qPosL))) ≫
            (p1TransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) =
          Spec.map (CommRingCat.ofHom lR) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away rPos))) := by
        change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (p1TransitionHom L).toRingHom) ≫ Spec.map _ = _
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away rPos)
          (P := Localization.Away qPosL) rPos ht_unit a).symm
      rw [← Category.assoc _ (Spec.map _), hl_fac, Category.assoc, ψ₀.2.1,
        ← Category.assoc _ (p1TransitionMap L).1,
        show (Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qPosL))) ≫
            (p1TransitionMap L).1) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ψ₁.1 =
          (Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qPosL))) ≫
            (p1TransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L)))) ≫ ψ₁.1 by
          simp only [Category.assoc],
        hr_fac, Category.assoc, ψ₁.2.1]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg (· ≫ ιC₀); apply congrArg Spec.map; apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
      · intro r
        change lL (P₁.ψ (algebraMap L _ r)) = lR (P₃.ψ (algebraMap L _ r))
        rw [P₁.ψ.commutes, P₃.ψ.commutes]
        change lL (algebraMap P _ (algebraMap L P r)) = lR (algebraMap P _ (algebraMap L P r))
        dsimp only [lL, lR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
        change iL (algebraMap L (p1LocRing L) r) =
          iL ((p1TransitionHom L) (algebraMap L (p1LocRing L) r))
        rw [(p1TransitionHom L).commutes]
      · intro i
        have hl_inv : algebraMap (p1LocRing L) (Localization.Away qPosL) qPosL *
            lL (mkInv P qPos) = 1 := by
          have : lL (algebraMap P _ qPos) = algebraMap (p1LocRing L) _ qPosL := by
            dsimp only [lL]; exact IsLocalization.Away.lift_eq qPos _ qPos
          rw [← this, ← map_mul, mul_mkInv, map_one]
        have hr_inv : tMap (algebraMap P (p1LocRing L) rPos) * lR (mkInv P rPos) = 1 := by
          have : lR (algebraMap P _ rPos) = tMap (algebraMap P (p1LocRing L) rPos) := by
            dsimp only [lR]; exact IsLocalization.Away.lift_eq rPos _ rPos
          rw [← this, ← map_mul, mul_mkInv, map_one]
        fin_cases i
        · change lL (P₁.ψ (algebraMap A _ uL)) = lR (P₃.ψ (algebraMap A _ uL))
          rw [P₁.hψ_u, P₃.hψ_u, hqPos_bar, hrPos_bar, neg_neg]
          simp only [map_mul]
          have hIL : lL (algebraMap L (Localization.Away qPos) (-I)) = -jL I := by
            change lL (algebraMap P _ (algebraMap L P (-I))) = -jL I
            rw [show lL (algebraMap P _ (algebraMap L P (-I))) = iL (kP (algebraMap L P (-I))) from
              IsLocalization.Away.lift_eq (S := Localization.Away qPos) (P := Localization.Away qPosL) qPos hgL_unit _]
            change jL (-I) = -jL I; exact map_neg jL I
          have hIR : lR (algebraMap L (Localization.Away rPos) I) = jL I := by
            change lR (algebraMap P _ (algebraMap L P I)) = jL I
            rw [show lR (algebraMap P _ (algebraMap L P I)) = tMap (kP (algebraMap L P I)) from
              IsLocalization.Away.lift_eq (S := Localization.Away rPos) (P := Localization.Away qPosL) rPos ht_unit _]
            change iL ((p1TransitionHom L) (algebraMap L (p1LocRing L) I)) = jL I
            rw [(p1TransitionHom L).commutes]; rfl
          have hqL : lL (algebraMap P _ qNeg) = iL qNegL :=
            IsLocalization.Away.lift_eq (S := Localization.Away qPos) (P := Localization.Away qPosL) qPos hgL_unit qNeg
          have hqR : lR (algebraMap P _ rNeg) = tMap (kP rNeg) :=
            IsLocalization.Away.lift_eq (S := Localization.Away rPos) (P := Localization.Away qPosL) rPos ht_unit rNeg
          rw [hIL, hIR, hqL, hqR]
          apply ht_unit.mul_left_cancel
          change tMap (kP rPos) * _ = tMap (kP rPos) * _
          rw [show tMap (kP rPos) * (jL I * tMap (kP rNeg) * lR (mkInv P rPos)) =
              jL I * tMap (kP rNeg) * (tMap (kP rPos) * lR (mkInv P rPos)) by ring,
            hr_inv, mul_one, ht_rPos, ht_rNeg]
          calc -(xi ^ 2) * iL qPosL * (-(jL I) * iL qNegL * lL (mkInv P qPos))
              = jL I * (xi ^ 2 * iL qNegL) * (iL qPosL * lL (mkInv P qPos)) := by ring
            _ = jL I * (xi ^ 2 * iL qNegL) := by rw [hl_inv, mul_one]
        · change lL (P₁.ψ (algebraMap A _ vL)) = lR (P₃.ψ (algebraMap A _ vL))
          rw [P₁.hψ_v, P₃.hψ_v]
          simp only [map_mul, mul_one, mul_neg]
          have h2L : lL (algebraMap L (Localization.Away qPos) 2) = jL 2 := by
            change lL (algebraMap P _ (algebraMap L P 2)) = jL 2
            exact IsLocalization.Away.lift_eq (S := Localization.Away qPos) (P := Localization.Away qPosL) qPos hgL_unit _
          have h2R : lR (algebraMap L (Localization.Away rPos) (-2)) = -jL 2 := by
            change lR (algebraMap P _ (algebraMap L P (-2))) = -jL 2
            rw [show lR (algebraMap P _ (algebraMap L P (-2))) = tMap (kP (algebraMap L P (-2))) from
              IsLocalization.Away.lift_eq (S := Localization.Away rPos) (P := Localization.Away qPosL) rPos ht_unit _]
            change iL ((p1TransitionHom L) (algebraMap L (p1LocRing L) (-2))) = -jL 2
            rw [(p1TransitionHom L).commutes]; exact map_neg jL 2
          have hXL : lL (algebraMap P _ Polynomial.X) = iL (kP Polynomial.X) :=
            IsLocalization.Away.lift_eq (S := Localization.Away qPos) (P := Localization.Away qPosL) qPos hgL_unit Polynomial.X
          have hXR : lR (algebraMap P _ Polynomial.X) = xi := by
            rw [show lR (algebraMap P _ Polynomial.X) = tMap (kP Polynomial.X) from
              IsLocalization.Away.lift_eq (S := Localization.Away rPos) (P := Localization.Away qPosL) rPos ht_unit Polynomial.X]
            change iL ((p1TransitionHom L) (algebraMap P (p1LocRing L) Polynomial.X)) = xi
            rw [hp1T_X]
          rw [h2L, h2R, hXL, hXR]
          apply ht_unit.mul_left_cancel
          change tMap (kP rPos) * _ = tMap (kP rPos) * _
          rw [show tMap (kP rPos) * (-(jL 2) * xi * lR (mkInv P rPos)) =
              -(jL 2) * xi * (tMap (kP rPos) * lR (mkInv P rPos)) by ring,
            hr_inv, mul_one, ht_rPos]
          calc -(xi ^ 2) * iL qPosL * (jL 2 * iL (kP Polynomial.X) * lL (mkInv P qPos))
              = -(jL 2) * xi * (iL (kP Polynomial.X) * xi) * (iL qPosL * lL (mkInv P qPos)) := by ring
            _ = -(jL 2) * xi := by rw [hXxi, hl_inv, mul_one, mul_one]
    · let iL : p1LocRing L →+* Localization.Away qNegL :=
        algebraMap (p1LocRing L) (Localization.Away qNegL)
      let kP : P →+* p1LocRing L := algebraMap P (p1LocRing L)
      let jL : L →+* Localization.Away qNegL := iL.comp (algebraMap L (p1LocRing L))
      let gL : P →+* Localization.Away qNegL := iL.comp kP
      have hgL_unit : IsUnit (gL qNeg) := IsLocalization.Away.algebraMap_isUnit qNegL
      let lL : Localization.Away qNeg →+* Localization.Away qNegL :=
        IsLocalization.Away.lift (S := Localization.Away qNeg) (P := Localization.Away qNegL) qNeg
          (g := gL) hgL_unit
      let tMap : p1LocRing L →+* Localization.Away qNegL :=
        iL.comp (p1TransitionHom L).toRingHom
      let xi : Localization.Away qNegL := iL (mkInv P Polynomial.X)
      have hXxi : iL (kP Polynomial.X) * xi = 1 := by
        dsimp only [xi]; rw [← map_mul, mul_mkInv, map_one]
      have ht_rPos : tMap (kP rPos) = -(xi ^ 2) * iL qPosL := by
        simp only [tMap, RingHom.comp_apply, rPos, qPosL, qPos, neg_sq, one_pow, map_sub, map_one,
          map_mul, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.C_1, one_mul]
        rw [hp1T_X]
        calc 1 - xi ^ 2 = (iL (kP Polynomial.X) * xi) ^ 2 - xi ^ 2 := by rw [hXxi, one_pow]
          _ = -(xi ^ 2) * (1 - iL (kP Polynomial.X) ^ 2) := by ring
      have ht_rNeg : tMap (kP rNeg) = xi ^ 2 * iL qNegL := by
        simp only [tMap, RingHom.comp_apply, rNeg, qNegL, qNeg, hI2, map_neg, map_one, neg_mul,
          one_mul, sub_neg_eq_add, map_add, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [hp1T_X]
        calc 1 + xi ^ 2 = (iL (kP Polynomial.X) * xi) ^ 2 + xi ^ 2 := by rw [hXxi, one_pow]
          _ = xi ^ 2 * (1 + iL (kP Polynomial.X) ^ 2) := by ring
      have ht_unit : IsUnit (tMap.comp kP rNeg) := by
        change IsUnit (tMap (kP rNeg))
        rw [ht_rNeg]
        exact (((mkInv_isUnit P Polynomial.X).map iL).pow 2).mul
          (IsLocalization.Away.algebraMap_isUnit qNegL)
      let lR : Localization.Away rNeg →+* Localization.Away qNegL :=
        IsLocalization.Away.lift (S := Localization.Away rNeg) (P := Localization.Away qNegL) rNeg
          (g := tMap.comp kP) ht_unit
      have hl_fac : Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qNegL))) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) =
          Spec.map (CommRingCat.ofHom lL) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away qNeg))) := by
        rw [← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away qNeg)
          (P := Localization.Away qNegL) qNeg hgL_unit a).symm
      have hr_fac : Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qNegL))) ≫
            (p1TransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) =
          Spec.map (CommRingCat.ofHom lR) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (Localization.Away rNeg))) := by
        change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (p1TransitionHom L).toRingHom) ≫ Spec.map _ = _
        rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext
        apply RingHom.ext; intro a
        exact (IsLocalization.Away.lift_eq (S := Localization.Away rNeg)
          (P := Localization.Away qNegL) rNeg ht_unit a).symm
      rw [← Category.assoc _ (Spec.map _), hl_fac, Category.assoc, ψ₀.2.2,
        ← Category.assoc _ (p1TransitionMap L).1,
        show (Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qNegL))) ≫
            (p1TransitionMap L).1) ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L))) ≫ ψ₁.1 =
          (Spec.map (CommRingCat.ofHom (algebraMap (p1LocRing L) (Localization.Away qNegL))) ≫
            (p1TransitionMap L).1 ≫
            Spec.map (CommRingCat.ofHom (algebraMap P (p1LocRing L)))) ≫ ψ₁.1 by
          simp only [Category.assoc],
        hr_fac, Category.assoc, ψ₁.2.2]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
      apply congrArg (· ≫ ιC₁); apply congrArg Spec.map; apply CommRingCat.hom_ext
      apply Ideal.Quotient.ringHom_ext; apply MvPolynomial.ringHom_ext
      · intro r
        change lL (P₂.ψ (algebraMap L _ r)) = lR (P₄.ψ (algebraMap L _ r))
        rw [P₂.ψ.commutes, P₄.ψ.commutes]
        change lL (algebraMap P _ (algebraMap L P r)) = lR (algebraMap P _ (algebraMap L P r))
        dsimp only [lL, lR]; rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
        change iL (algebraMap L (p1LocRing L) r) =
          iL ((p1TransitionHom L) (algebraMap L (p1LocRing L) r))
        rw [(p1TransitionHom L).commutes]
      · intro i
        have hl_inv : algebraMap (p1LocRing L) (Localization.Away qNegL) qNegL *
            lL (mkInv P qNeg) = 1 := by
          have : lL (algebraMap P _ qNeg) = algebraMap (p1LocRing L) _ qNegL := by
            dsimp only [lL]; exact IsLocalization.Away.lift_eq qNeg _ qNeg
          rw [← this, ← map_mul, mul_mkInv, map_one]
        have hr_inv : tMap (algebraMap P (p1LocRing L) rNeg) * lR (mkInv P rNeg) = 1 := by
          have : lR (algebraMap P _ rNeg) = tMap (algebraMap P (p1LocRing L) rNeg) := by
            dsimp only [lR]; exact IsLocalization.Away.lift_eq rNeg _ rNeg
          rw [← this, ← map_mul, mul_mkInv, map_one]
        fin_cases i
        · change lL (P₂.ψ (algebraMap A _ uL)) = lR (P₄.ψ (algebraMap A _ uL))
          rw [P₂.hψ_u, P₄.hψ_u, hqNeg_bar, neg_neg]
          have hqr : qPos = rPos := by simp only [qPos, rPos, neg_sq]
          rw [show lR (algebraMap L (Localization.Away rNeg) (-I) *
                algebraMap P (Localization.Away rNeg) qPos * mkInv P rNeg) =
              lR (algebraMap L (Localization.Away rNeg) (-I) *
                algebraMap P (Localization.Away rNeg) rPos * mkInv P rNeg) by rw [hqr]]
          simp only [map_mul]
          have hIL : lL (algebraMap L (Localization.Away qNeg) I) = jL I := by
            change lL (algebraMap P _ (algebraMap L P I)) = jL I
            exact IsLocalization.Away.lift_eq (S := Localization.Away qNeg) (P := Localization.Away qNegL) qNeg hgL_unit _
          have hIR : lR (algebraMap L (Localization.Away rNeg) (-I)) = -jL I := by
            change lR (algebraMap P _ (algebraMap L P (-I))) = -jL I
            rw [show lR (algebraMap P _ (algebraMap L P (-I))) = tMap (kP (algebraMap L P (-I))) from
              IsLocalization.Away.lift_eq (S := Localization.Away rNeg) (P := Localization.Away qNegL) rNeg ht_unit _]
            change iL ((p1TransitionHom L) (algebraMap L (p1LocRing L) (-I))) = -jL I
            rw [(p1TransitionHom L).commutes]; exact map_neg jL I
          have hqL : lL (algebraMap P _ qPos) = iL qPosL :=
            IsLocalization.Away.lift_eq (S := Localization.Away qNeg) (P := Localization.Away qNegL) qNeg hgL_unit qPos
          have hqR : lR (algebraMap P _ rPos) = tMap (kP rPos) :=
            IsLocalization.Away.lift_eq (S := Localization.Away rNeg) (P := Localization.Away qNegL) rNeg ht_unit rPos
          rw [hIL, hIR, hqL, hqR]
          apply ht_unit.mul_left_cancel
          change tMap (kP rNeg) * _ = tMap (kP rNeg) * _
          rw [show tMap (kP rNeg) * (-(jL I) * tMap (kP rPos) * lR (mkInv P rNeg)) =
              -(jL I) * tMap (kP rPos) * (tMap (kP rNeg) * lR (mkInv P rNeg)) by ring,
            hr_inv, mul_one, ht_rPos, ht_rNeg]
          calc xi ^ 2 * iL qNegL * (jL I * iL qPosL * lL (mkInv P qNeg))
              = -(jL I) * (-(xi ^ 2) * iL qPosL) * (iL qNegL * lL (mkInv P qNeg)) := by ring
            _ = -(jL I) * (-(xi ^ 2) * iL qPosL) := by rw [hl_inv, mul_one]
        · change lL (P₂.ψ (algebraMap A _ vL)) = lR (P₄.ψ (algebraMap A _ vL))
          rw [P₂.hψ_v, P₄.hψ_v]
          have h2L : lL (algebraMap L (Localization.Away qNeg) (2 * I)) = jL (2 * I) := by
            change lL (algebraMap P _ (algebraMap L P (2 * I))) = jL (2 * I)
            exact IsLocalization.Away.lift_eq (S := Localization.Away qNeg) (P := Localization.Away qNegL) qNeg hgL_unit _
          have h2R : lR (algebraMap L (Localization.Away rNeg) (2 * I)) = jL (2 * I) := by
            change lR (algebraMap P _ (algebraMap L P (2 * I))) = jL (2 * I)
            rw [show lR (algebraMap P _ (algebraMap L P (2 * I))) = tMap (kP (algebraMap L P (2 * I))) from
              IsLocalization.Away.lift_eq (S := Localization.Away rNeg) (P := Localization.Away qNegL) rNeg ht_unit _]
            change iL ((p1TransitionHom L) (algebraMap L (p1LocRing L) (2 * I))) = jL (2 * I)
            rw [(p1TransitionHom L).commutes]; rfl
          have hXL : lL (algebraMap P _ Polynomial.X) = iL (kP Polynomial.X) :=
            IsLocalization.Away.lift_eq (S := Localization.Away qNeg) (P := Localization.Away qNegL) qNeg hgL_unit Polynomial.X
          have hXR : lR (algebraMap P _ Polynomial.X) = xi := by
            rw [show lR (algebraMap P _ Polynomial.X) = tMap (kP Polynomial.X) from
              IsLocalization.Away.lift_eq (S := Localization.Away rNeg) (P := Localization.Away qNegL) rNeg ht_unit Polynomial.X]
            change iL ((p1TransitionHom L) (algebraMap P (p1LocRing L) Polynomial.X)) = xi
            rw [hp1T_X]
          simp only [map_mul]
          have h2L' : lL (algebraMap L (Localization.Away qNeg) 2) * lL (algebraMap L (Localization.Away qNeg) I) = jL (2 * I) := by
            rw [← map_mul, ← map_mul, h2L]
          have h2R' : lR (algebraMap L (Localization.Away rNeg) 2) * lR (algebraMap L (Localization.Away rNeg) I) = jL (2 * I) := by
            rw [← map_mul, ← map_mul, h2R]
          rw [h2L', h2R', hXL, hXR]
          apply ht_unit.mul_left_cancel
          change tMap (kP rNeg) * _ = tMap (kP rNeg) * _
          rw [show tMap (kP rNeg) * (jL (2 * I) * xi * lR (mkInv P rNeg)) =
              jL (2 * I) * xi * (tMap (kP rNeg) * lR (mkInv P rNeg)) by ring,
            hr_inv, mul_one, ht_rNeg]
          calc xi ^ 2 * iL qNegL * (jL (2 * I) * iL (kP Polynomial.X) * lL (mkInv P qNeg))
              = jL (2 * I) * xi * (iL (kP Polynomial.X) * xi) * (iL qNegL * lL (mkInv P qNeg)) := by ring
            _ = jL (2 * I) * xi := by rw [hXxi, hl_inv, mul_one, mul_one]
  let ψ : P1 L ⟶ Conic L := twoChartGlueHom _ _ _ _ ψ₀.1 ψ₁.1 hψ_glue
  have hιP₀ψ : ιP₀ ≫ ψ = ψ₀.1 := twoChartGlue_ι_glueHom _ _ _ _ _ _ _ false
  have hιP₁ψ : ιP₁ ≫ ψ = ψ₁.1 := twoChartGlue_ι_glueHom _ _ _ _ _ _ _ true
  have hφψ_id : φ ≫ ψ = 𝟙 (Conic L) := by
    apply twoChartGlue_hom_ext
    · refine (show ιC₀ ≫ φ ≫ ψ = ιC₀ from ?_).trans (Category.comp_id ιC₀).symm
      rw [← Category.assoc, hιC₀φ]
      apply specPair_hom_ext pPos pNeg hp_sum
      · rw [← Category.assoc, φ₀.2.1, Category.assoc, Category.assoc, hιP₀ψ, ψ₀.2.1,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₁.φ.comp P₁.ψ).toRingHom) = 𝟙 _ := by
          rw [P₁.hφψ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₁.φ.comp P₁.ψ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
      · rw [← Category.assoc, φ₀.2.2, Category.assoc, Category.assoc, hιP₁ψ, ψ₁.2.1,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₃.φ.comp P₃.ψ).toRingHom) = 𝟙 _ := by
          rw [P₃.hφψ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₃.φ.comp P₃.ψ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
    · refine (show ιC₁ ≫ φ ≫ ψ = ιC₁ from ?_).trans (Category.comp_id ιC₁).symm
      rw [← Category.assoc, hιC₁φ]
      apply specPair_hom_ext pNeg pPos (by rw [add_comm]; exact hp_sum)
      · rw [← Category.assoc, φ₁.2.1, Category.assoc, Category.assoc, hιP₀ψ, ψ₀.2.2,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₂.φ.comp P₂.ψ).toRingHom) = 𝟙 _ := by
          rw [P₂.hφψ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₂.φ.comp P₂.ψ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
      · rw [← Category.assoc, φ₁.2.2, Category.assoc, Category.assoc, hιP₁ψ, ψ₁.2.2,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₄.φ.comp P₄.ψ).toRingHom) = 𝟙 _ := by
          rw [P₄.hφψ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₄.φ.comp P₄.ψ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
  have hψφ_id : ψ ≫ φ = 𝟙 (P1 L) := by
    apply twoChartGlue_hom_ext
    · refine (show ιP₀ ≫ ψ ≫ φ = ιP₀ from ?_).trans (Category.comp_id ιP₀).symm
      rw [← Category.assoc, hιP₀ψ]
      apply specPair_hom_ext qPos qNeg hq_sum
      · rw [← Category.assoc, ψ₀.2.1, Category.assoc, Category.assoc, hιC₀φ, φ₀.2.1,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₁.ψ.comp P₁.φ).toRingHom) = 𝟙 _ := by
          rw [P₁.hψφ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₁.ψ.comp P₁.φ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
      · rw [← Category.assoc, ψ₀.2.2, Category.assoc, Category.assoc, hιC₁φ, φ₁.2.1,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₂.ψ.comp P₂.φ).toRingHom) = 𝟙 _ := by
          rw [P₂.hψφ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₂.ψ.comp P₂.φ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
    · refine (show ιP₁ ≫ ψ ≫ φ = ιP₁ from ?_).trans (Category.comp_id ιP₁).symm
      rw [← Category.assoc, hιP₁ψ]
      apply specPair_hom_ext rPos rNeg hr_sum
      · rw [← Category.assoc, ψ₁.2.1, Category.assoc, Category.assoc, hιC₀φ, φ₀.2.2,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₃.ψ.comp P₃.φ).toRingHom) = 𝟙 _ := by
          rw [P₃.hψφ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₃.ψ.comp P₃.φ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
      · rw [← Category.assoc, ψ₁.2.2, Category.assoc, Category.assoc, hιC₁φ, φ₁.2.2,
          ← Category.assoc, ← Spec.map_comp]
        have : Spec.map (CommRingCat.ofHom (P₄.ψ.comp P₄.φ).toRingHom) = 𝟙 _ := by
          rw [P₄.hψφ]; exact Spec.map_id _
        change Spec.map (CommRingCat.ofHom (P₄.ψ.comp P₄.φ).toRingHom) ≫ _ = _
        rw [this, Category.id_comp]
  have hφ_str : φ ≫ p1Str L = conicStr L := by
    apply twoChartGlue_hom_ext
    · change ιC₀ ≫ φ ≫ p1Str L = ιC₀ ≫ conicStr L
      rw [← Category.assoc, hιC₀φ, hιC₀_str]
      apply specPair_hom_ext pPos pNeg hp_sum
      · rw [← Category.assoc, φ₀.2.1, Category.assoc, Category.assoc, hιP₀_str,
          ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; ext r
        change P₁.φ (algebraMap L _ r) = algebraMap L _ r; exact P₁.φ.commutes r
      · rw [← Category.assoc, φ₀.2.2, Category.assoc, Category.assoc, hιP₁_str,
          ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; ext r
        change P₃.φ (algebraMap L _ r) = algebraMap L _ r; exact P₃.φ.commutes r
    · change ιC₁ ≫ φ ≫ p1Str L = ιC₁ ≫ conicStr L
      rw [← Category.assoc, hιC₁φ, hιC₁_str]
      apply specPair_hom_ext pNeg pPos (by rw [add_comm]; exact hp_sum)
      · rw [← Category.assoc, φ₁.2.1, Category.assoc, Category.assoc, hιP₀_str,
          ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; ext r
        change P₂.φ (algebraMap L _ r) = algebraMap L _ r; exact P₂.φ.commutes r
      · rw [← Category.assoc, φ₁.2.2, Category.assoc, Category.assoc, hιP₁_str,
          ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
        apply congrArg Spec.map; apply CommRingCat.hom_ext; ext r
        change P₄.φ (algebraMap L _ r) = algebraMap L _ r; exact P₄.φ.commutes r
  exact ⟨⟨φ, ψ, hφψ_id, hψφ_id⟩, hφ_str⟩

/-! ### Section 4: No `ℚ`-point, no closed immersion `Conic ℚ ⟶ P1 ℚ`, no isomorphism -/

private lemma no_conic_rat_algHom (g : conicRing ℚ →+* ℚ)
    (hg : g.comp (algebraMap ℚ (conicRing ℚ)) = RingHom.id ℚ) : False := by
  let u : conicRing ℚ := conicU ℚ
  let v : conicRing ℚ := Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.X 1)
  have hrel : 1 + u ^ 2 + v ^ 2 = 0 := by
    have h0 : Ideal.Quotient.mk (conicIdeal ℚ)
        (1 + MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    simpa only [map_add, map_one, map_pow, u, v] using h0
  have h0 : 1 + g u ^ 2 + g v ^ 2 = 0 := by
    have := congrArg g hrel
    simpa only [map_add, map_one, map_pow, map_zero] using this
  have _ := hg
  nlinarith [sq_nonneg (g u), sq_nonneg (g v)]

private lemma no_rat_point :
    ¬ ∃ s : Spec (CommRingCat.of ℚ) ⟶ Conic ℚ, s ≫ conicStr ℚ = 𝟙 _ := by
  rintro ⟨s, hs⟩
  let x₀ : Spec (CommRingCat.of ℚ) := ⟨⊥, Ideal.isPrime_bot⟩
  have hcov : ∃ b : Bool, s x₀ ∈ Set.range ((conicGlue ℚ).ι b) := by
    have := (conicGlue ℚ).openCover.exists_eq (s x₀)
    obtain ⟨b, y, hy⟩ := this
    exact ⟨b, y, hy⟩
  obtain ⟨b, hb⟩ := hcov
  haveI : IsOpenImmersion ((conicGlue ℚ).ι b) := (conicGlue ℚ).ι_isOpenImmersion b
  have hsub : Set.range s ⊆ Set.range ((conicGlue ℚ).ι b) := by
    rintro _ ⟨x, rfl⟩
    have hx : x = x₀ := PrimeSpectrum.ext (by
      rcases Ideal.eq_bot_or_top x.asIdeal with h | h
      · exact h
      · exact (x.isPrime.ne_top h).elim)
    rw [hx]; exact hb
  let s0 : Spec (CommRingCat.of ℚ) ⟶ (conicGlue ℚ).U b :=
    IsOpenImmersion.lift ((conicGlue ℚ).ι b) s hsub
  have hs0 : s0 ≫ (conicGlue ℚ).ι b = s := IsOpenImmersion.lift_fac _ _ _
  let s' : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (conicRing ℚ)) :=
    match b, s0 with | false, f => f | true, f => f
  have hs'_str : s' ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))) = 𝟙 _ := by
    have hstr : (conicGlue ℚ).ι b ≫ conicStr ℚ =
        match b with
        | false => Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ)))
        | true => Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))) := by
      cases b
      · exact twoChartGlue_ι_glueHom _ _ _ _ _ _ _ false
      · exact twoChartGlue_ι_glueHom _ _ _ _ _ _ _ true
    cases b
    · dsimp only at hstr
      change s0 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))) = 𝟙 _
      rw [← hstr]
      exact (Category.assoc s0 _ _).symm.trans ((congrArg (· ≫ conicStr ℚ) hs0).trans hs)
    · dsimp only at hstr
      change s0 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ))) = 𝟙 _
      rw [← hstr]
      exact (Category.assoc s0 _ _).symm.trans ((congrArg (· ≫ conicStr ℚ) hs0).trans hs)
  let g : conicRing ℚ →+* ℚ := (Spec.preimage s').hom
  have hg_spec : Spec.map (CommRingCat.ofHom g) = s' := Spec.map_preimage s'
  have hg_comp : g.comp (algebraMap ℚ (conicRing ℚ)) = RingHom.id ℚ := by
    have h1 : Spec.map (CommRingCat.ofHom (g.comp (algebraMap ℚ (conicRing ℚ)))) =
        Spec.map (CommRingCat.ofHom (RingHom.id ℚ)) := by
      rw [show CommRingCat.ofHom (g.comp (algebraMap ℚ (conicRing ℚ))) =
        CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ)) ≫ CommRingCat.ofHom g from rfl,
        Spec.map_comp, hg_spec, hs'_str, CommRingCat.ofHom_id, Spec.map_id]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  exact no_conic_rat_algHom g hg_comp

private lemma conic_infinite : Infinite (Conic ℚ) := by
  let p (n : ℕ) : Polynomial ℚ := Polynomial.X ^ 2 + Polynomial.C ((n : ℚ) ^ 2 + 1)
  have hp_deg (n : ℕ) : (p n).natDegree = 2 := by
    dsimp only [p]; compute_degree!
  have hp_irr (n : ℕ) : Irreducible (p n) := by
    have hno_root : ∀ r : ℚ, ¬ (p n).IsRoot r := by
      intro r hr
      simp only [Polynomial.IsRoot, p, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C] at hr
      nlinarith [sq_nonneg r, sq_nonneg (n : ℚ)]
    constructor
    · intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      rw [hp_deg n] at this; omega
    · intro a b hab
      by_contra hnot
      push_neg at hnot
      have ha0 : a ≠ 0 := fun h => by
        rw [h, zero_mul] at hab
        have := hp_deg n; rw [hab, Polynomial.natDegree_zero] at this; omega
      have hb0 : b ≠ 0 := fun h => by
        rw [h, mul_zero] at hab
        have := hp_deg n; rw [hab, Polynomial.natDegree_zero] at this; omega
      have hdeg_sum : a.natDegree + b.natDegree = 2 := by
        rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg n]
      have ha_pos : 0 < a.natDegree := by
        by_contra h; push_neg at h
        have ha_eq : a.natDegree = 0 := Nat.eq_zero_of_le_zero h
        have hc := Polynomial.eq_C_of_natDegree_eq_zero ha_eq
        have hc0 : a.coeff 0 ≠ 0 := fun h0 => ha0 (by rw [hc, h0, map_zero])
        exact hnot.1 (by rw [hc]; exact Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
      have hb_pos : 0 < b.natDegree := by
        by_contra h; push_neg at h
        have hb_eq : b.natDegree = 0 := Nat.eq_zero_of_le_zero h
        have hc := Polynomial.eq_C_of_natDegree_eq_zero hb_eq
        have hc0 : b.coeff 0 ≠ 0 := fun h0 => hb0 (by rw [hc, h0, map_zero])
        exact hnot.2 (by rw [hc]; exact Polynomial.isUnit_C.mpr (Ne.isUnit hc0))
      have ha1 : a.natDegree = 1 := by omega
      let r : ℚ := -(a.coeff 0) / a.coeff 1
      have hroot_a : a.IsRoot r := by
        have hdeg1 : a.degree ≤ 1 := by rw [Polynomial.degree_eq_natDegree ha0, ha1]; norm_num
        rw [Polynomial.IsRoot, Polynomial.eq_X_add_C_of_degree_le_one hdeg1]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, r]
        have hc1 : a.coeff 1 ≠ 0 := by
          rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
        field_simp [hc1]; ring
      exact hno_root r (by rw [Polynomial.IsRoot, hab, Polynomial.eval_mul, hroot_a, zero_mul])
  let ev (n : ℕ) : conicRing ℚ →+* Polynomial ℚ ⧸ Ideal.span {p n} :=
    Ideal.Quotient.lift (conicIdeal ℚ)
      ((Ideal.Quotient.mk (Ideal.span {p n})).comp
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun i : Fin 2 => if i = 0 then Polynomial.C (n : ℚ) else Polynomial.X)))
      (by
        intro f hf
        refine Submodule.span_induction ?_ (map_zero _)
          (fun x y _ _ ha hb => by rw [map_add, ha, hb, add_zero])
          (fun a x _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
        intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
        simp only [RingHom.comp_apply, map_add, map_one, map_pow, MvPolynomial.eval₂Hom_X',
          ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0)]
        have : (1 : Polynomial ℚ) + Polynomial.C (n : ℚ) ^ 2 + Polynomial.X ^ 2 = p n := by
          simp only [p, map_add, map_one, map_pow]; ring
        rw [show (1 : Polynomial ℚ ⧸ Ideal.span {p n}) +
            Ideal.Quotient.mk _ (Polynomial.C (n : ℚ)) ^ 2 +
            Ideal.Quotient.mk _ Polynomial.X ^ 2 =
            Ideal.Quotient.mk (Ideal.span {p n})
              (1 + Polynomial.C (n : ℚ) ^ 2 + Polynomial.X ^ 2) by simp only [map_add, map_one, map_pow]]
        rw [this]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
  have hmax (n : ℕ) : (Ideal.span {p n}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (hp_irr n)
  let _ (n : ℕ) : Field (Polynomial ℚ ⧸ Ideal.span {p n}) :=
    Ideal.Quotient.field (Ideal.span {p n})
  let pt (n : ℕ) : Spec (CommRingCat.of (conicRing ℚ)) :=
    ⟨RingHom.ker (ev n), RingHom.ker_isPrime (ev n)⟩
  have hpt_inj : Function.Injective pt := by
    intro m n hmn
    have hker : RingHom.ker (ev m) = RingHom.ker (ev n) := congrArg PrimeSpectrum.asIdeal hmn
    have hmem : conicU ℚ - algebraMap ℚ (conicRing ℚ) m ∈ RingHom.ker (ev m) := by
      change ev m (conicU ℚ - algebraMap ℚ (conicRing ℚ) m) = 0
      simp only [ev, conicU, map_sub, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', ↓reduceIte,
        Ideal.Quotient.lift_mk, AlgHom.commutes]
      have h1 : (Ideal.Quotient.lift (conicIdeal ℚ)
          ((Ideal.Quotient.mk (Ideal.span {p m})).comp
            (MvPolynomial.eval₂Hom Polynomial.C fun i => if i = 0 then Polynomial.C (m : ℚ) else Polynomial.X))
          (by
            intro f hf
            refine Submodule.span_induction ?_ (map_zero _)
              (fun x y _ _ ha hb => by rw [map_add, ha, hb, add_zero])
              (fun a x _ hb => by rw [smul_eq_mul, map_mul, hb, mul_zero]) hf
            intro g hg; rw [Set.mem_singleton_iff] at hg; subst hg
            simp only [RingHom.comp_apply, map_add, map_one, map_pow, MvPolynomial.eval₂Hom_X',
              ↓reduceIte, if_neg (by decide : (1 : Fin 2) ≠ 0)]
            have : (1 : Polynomial ℚ) + Polynomial.C (m : ℚ) ^ 2 + Polynomial.X ^ 2 = p m := by
              simp only [p, map_add, map_one, map_pow]; ring
            rw [show (1 : Polynomial ℚ ⧸ Ideal.span {p m}) +
                Ideal.Quotient.mk _ (Polynomial.C (m : ℚ)) ^ 2 +
                Ideal.Quotient.mk _ Polynomial.X ^ 2 =
                Ideal.Quotient.mk (Ideal.span {p m})
                  (1 + Polynomial.C (m : ℚ) ^ 2 + Polynomial.X ^ 2) by
              simp only [map_add, map_one, map_pow], this]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))))
          (algebraMap ℚ (conicRing ℚ) m) =
          Ideal.Quotient.mk (Ideal.span {p m}) (Polynomial.C (m : ℚ)) := by
        rw [show algebraMap ℚ (conicRing ℚ) m =
          Ideal.Quotient.mk (conicIdeal ℚ) (MvPolynomial.C (m : ℚ)) from rfl,
          Ideal.Quotient.lift_mk, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      rw [h1, sub_self]
    rw [hker] at hmem
    have hzero : ev n (conicU ℚ - algebraMap ℚ (conicRing ℚ) m) = 0 := hmem
    have hC : Ideal.Quotient.mk (Ideal.span {p n}) (Polynomial.C ((n : ℚ) - (m : ℚ))) = 0 := by
      rw [map_sub] at hzero
      have h1 : ev n (conicU ℚ) = Ideal.Quotient.mk (Ideal.span {p n}) (Polynomial.C (n : ℚ)) := by
        simp [ev, conicU]
      have h2 : ev n (algebraMap ℚ (conicRing ℚ) m) =
          Ideal.Quotient.mk (Ideal.span {p n}) (Polynomial.C (m : ℚ)) := by
        simp [ev]
      rw [h1, h2, ← map_sub, ← map_sub] at hzero
      exact hzero
    have hdvd : p n ∣ Polynomial.C ((n : ℚ) - (m : ℚ)) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hC)
    by_contra hne
    have hsub : (n : ℚ) - (m : ℚ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm hne)
    have hdeg := Polynomial.natDegree_le_of_dvd hdvd (Polynomial.C_ne_zero.mpr hsub)
    rw [hp_deg n, Polynomial.natDegree_C] at hdeg
    omega
  haveI : IsOpenImmersion ((conicGlue ℚ).ι false) := (conicGlue ℚ).ι_isOpenImmersion false
  exact Infinite.of_injective (fun n => (conicGlue ℚ).ι false (pt n))
    (((conicGlue ℚ).ι false).isOpenEmbedding.injective.comp hpt_inj)

private lemma poly_rat_zeroLocus_finite {p : Polynomial ℚ} (hp : p ≠ 0) :
    (PrimeSpectrum.zeroLocus ({p} : Set (Polynomial ℚ))).Finite := by
  let S : Finset (Polynomial ℚ) := (UniqueFactorizationMonoid.normalizedFactors p).toFinset
  have hsub : PrimeSpectrum.zeroLocus ({p} : Set (Polynomial ℚ)) ⊆
      ⋃ q ∈ S, {x : PrimeSpectrum (Polynomial ℚ) | x.asIdeal = Ideal.span {q}} := by
    intro x hx
    have hpx : p ∈ x.asIdeal := hx (Set.mem_singleton p)
    have hbot : x.asIdeal ≠ ⊥ := fun h => by rw [h, Ideal.mem_bot] at hpx; exact hp hpx
    have hprod_mem : (UniqueFactorizationMonoid.normalizedFactors p).prod ∈ x.asIdeal := by
      have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors p).prod p :=
        UniqueFactorizationMonoid.prod_normalizedFactors hp
      obtain ⟨u, hu⟩ := hassoc
      have hprod_eq : (UniqueFactorizationMonoid.normalizedFactors p).prod = p * ↑u⁻¹ := by
        calc (UniqueFactorizationMonoid.normalizedFactors p).prod
            = ((UniqueFactorizationMonoid.normalizedFactors p).prod * ↑u) * ↑u⁻¹ := by
                rw [mul_assoc, u.mul_inv, mul_one]
          _ = p * ↑u⁻¹ := by rw [hu]
      exact hprod_eq ▸ x.asIdeal.mul_mem_right _ hpx
    obtain ⟨q, hq_mem, hq_x⟩ := (x.isPrime.multiset_prod_mem_iff_exists_mem _).mp hprod_mem
    have hq_irr : Irreducible q :=
      UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq_mem
    have hq_max : (Ideal.span {q}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hq_irr
    have hle : Ideal.span {q} ≤ x.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hq_x)
    have heq : x.asIdeal = Ideal.span {q} := (hq_max.eq_of_le x.isPrime.ne_top hle).symm
    refine Set.mem_iUnion₂.mpr ⟨q, Multiset.mem_toFinset.mpr hq_mem, ?_⟩
    exact heq
  exact (S.finite_toSet.biUnion fun q _ =>
    Set.Subsingleton.finite (fun a ha b hb => PrimeSpectrum.ext (ha.trans hb.symm))).subset hsub

private lemma no_closed_immersion :
    ¬ ∃ f : Conic ℚ ⟶ P1 ℚ, IsClosedImmersion f ∧ f ≫ p1Str ℚ = conicStr ℚ := by
  rintro ⟨f, hf_ci, hf_str⟩
  haveI : IsClosedImmersion f := hf_ci
  have hinf_range : (Set.range f).Infinite := by
    haveI := conic_infinite
    exact Set.infinite_range_of_injective f.isClosedEmbedding.injective
  let ιP : Bool → (Spec (CommRingCat.of (Polynomial ℚ)) ⟶ P1 ℚ)
    | false => (p1Glue ℚ).ι false
    | true => (p1Glue ℚ).ι true
  have hcover : Set.range f ⊆
      (ιP false '' (ιP false ⁻¹' Set.range f)) ∪ (ιP true '' (ιP true ⁻¹' Set.range f)) := by
    intro y hy
    obtain ⟨b, x, hx⟩ := (p1Glue ℚ).openCover.exists_eq y
    cases b
    · left
      refine ⟨(x : Spec (CommRingCat.of (Polynomial ℚ))), ?_, hx⟩
      change (p1Glue ℚ).openCover.f false x ∈ Set.range f; rwa [hx]
    · right
      refine ⟨(x : Spec (CommRingCat.of (Polynomial ℚ))), ?_, hx⟩
      change (p1Glue ℚ).openCover.f true x ∈ Set.range f; rwa [hx]
  have hsome_inf : ∃ j : Bool, (ιP j ⁻¹' Set.range f).Infinite := by
    by_contra h
    push_neg at h
    have hfin := ((h false).image (ιP false)).union ((h true).image (ιP true))
    exact hinf_range (hfin.subset hcover)
  obtain ⟨j, hS_inf⟩ := hsome_inf
  have hS_closed : IsClosed (ιP j ⁻¹' Set.range f) :=
    f.isClosedEmbedding.isClosed_range.preimage (ιP j).continuous
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hS_closed
  have hI_bot : I = ⊥ := by
    by_contra hne
    obtain ⟨p, hpI, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hsub : ιP j ⁻¹' Set.range f ⊆ PrimeSpectrum.zeroLocus {p} := by
      rw [hI]; exact PrimeSpectrum.zeroLocus_anti_mono (Set.singleton_subset_iff.mpr hpI)
    exact hS_inf ((poly_rat_zeroLocus_finite hp0).subset hsub)
  let p₀ : Spec (CommRingCat.of (Polynomial ℚ)) :=
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.irreducible_X.prime⟩
  have hp₀_mem : p₀ ∈ ιP j ⁻¹' Set.range f := by
    rw [hI, hI_bot, PrimeSpectrum.zeroLocus_bot]; trivial
  obtain ⟨y, hy⟩ := hp₀_mem
  obtain ⟨i, z, hz⟩ := (conicGlue ℚ).openCover.exists_eq y
  let zC : Spec (CommRingCat.of (conicRing ℚ)) := match i, z with | false, z => z | true, z => z
  let ιC_i : Spec (CommRingCat.of (conicRing ℚ)) ⟶ Conic ℚ :=
    match i with | false => (conicGlue ℚ).ι false | true => (conicGlue ℚ).ι true
  let g_P : Spec (CommRingCat.of (Polynomial ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
  let g_C : Spec (CommRingCat.of (conicRing ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (conicRing ℚ)))
  have hιP_str : ιP j ≫ p1Str ℚ = g_P := by
    cases j <;> exact twoChartGlue_ι_glueHom _ _ _ _ _ _ _ _
  have hιC_str : ιC_i ≫ conicStr ℚ = g_C := by
    cases i <;> exact twoChartGlue_ι_glueHom _ _ _ _ _ _ _ _
  -- Helper: for any `ℚ`-algebra `R` and `x : Spec R`, the map `ℚ → κ(x)` factors via `residueFieldMap`.
  have spec_res_eq : ∀ {R : Type 0} [CommRing R] [Algebra ℚ R] (x : Spec (CommRingCat.of R)),
      let gR := Spec.map (CommRingCat.ofHom (algebraMap ℚ R))
      haveI := (gR x).isPrime
      haveI := x.isPrime
      CommRingCat.ofHom (algebraMap ℚ (gR x).asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of ℚ) (gR x)).inv ≫
        gR.residueFieldMap x ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of R) x).hom =
      CommRingCat.ofHom (algebraMap ℚ x.asIdeal.ResidueField) := by
    intro R _ _ x gR
    haveI : (gR x).asIdeal.IsPrime := (gR x).isPrime
    haveI : x.asIdeal.IsPrime := x.isPrime
    have h_inv : CommRingCat.ofHom (algebraMap ℚ (gR x).asIdeal.ResidueField) ≫
        (Scheme.Spec.residueFieldIso (CommRingCat.of ℚ) (gR x)).inv =
      (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
        (Spec (CommRingCat.of ℚ)).presheaf.germ ⊤ (gR x) trivial ≫
        (Spec (CommRingCat.of ℚ)).residue (gR x) :=
      Scheme.Spec.algebraMap_residueFieldIso_inv (R := CommRingCat.of ℚ) (x := gR x)
    rw [← Category.assoc, h_inv, Category.assoc, Category.assoc]
    rw [show (Spec (CommRingCat.of ℚ)).presheaf.germ ⊤ (gR x) trivial ≫
          (Spec (CommRingCat.of ℚ)).residue (gR x) ≫ gR.residueFieldMap x ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of R) x).hom =
        (Spec (CommRingCat.of ℚ)).presheaf.germ ⊤ (gR x) trivial ≫
          gR.stalkMap x ≫ (Spec (CommRingCat.of R)).residue x ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of R) x).hom by
        rw [← Category.assoc ((Spec _).residue _), Scheme.residue_residueFieldMap,
          Category.assoc]]
    have hgs : (Spec (CommRingCat.of ℚ)).presheaf.germ ⊤ (gR x) trivial ≫ gR.stalkMap x =
        gR.appTop ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial :=
      gR.germ_stalkMap ⊤ x trivial
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
        gR.appTop ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial ≫
        (Spec.stalkIso (CommRingCat.of R) x).hom =
      CommRingCat.ofHom (algebraMap ℚ R) ≫
        CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)) := by
      have hn : (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ gR.appTop =
          CommRingCat.ofHom (algebraMap ℚ R) ≫ (Scheme.ΓSpecIso (CommRingCat.of R)).inv :=
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap ℚ R))).symm
      have hs : (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
          (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial ≫
          (Spec.stalkIso (CommRingCat.of R) x).hom =
        CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)) := by
        have h := Spec.algebraMap_stalkIso_inv (R := CommRingCat.of R) (x := x)
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (Spec.stalkIso (CommRingCat.of R) x).hom) h.symm).trans
            ((Category.assoc _ _ _).trans
              ((congrArg (CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal)) ≫ ·)
                (Spec.stalkIso (CommRingCat.of R) x).inv_hom_id).trans (Category.comp_id _))))
      rw [← Category.assoc, hn, Category.assoc, hs]
    rw [Scheme.Spec.residue_residueFieldIso_hom,
      ← Category.assoc ((Spec (CommRingCat.of ℚ)).presheaf.germ ⊤ (gR x) trivial), hgs]
    calc (Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
          (gR.appTop ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial) ≫
          (Spec.stalkIso (CommRingCat.of R) x).hom ≫
          CommRingCat.ofHom (algebraMap (Localization.AtPrime x.asIdeal) x.asIdeal.ResidueField)
        = ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫
            gR.appTop ≫ (Spec (CommRingCat.of R)).presheaf.germ ⊤ x trivial ≫
            (Spec.stalkIso (CommRingCat.of R) x).hom) ≫
          CommRingCat.ofHom (algebraMap (Localization.AtPrime x.asIdeal) x.asIdeal.ResidueField) := by
            simp only [Category.assoc]
      _ = (CommRingCat.ofHom (algebraMap ℚ R) ≫
            CommRingCat.ofHom (algebraMap R (Localization.AtPrime x.asIdeal))) ≫
          CommRingCat.ofHom (algebraMap (Localization.AtPrime x.asIdeal) x.asIdeal.ResidueField) := by
            rw [h1]
      _ = CommRingCat.ofHom (algebraMap ℚ x.asIdeal.ResidueField) := by
            apply CommRingCat.hom_ext; apply RingHom.ext; intro q
            change (algebraMap (Localization.AtPrime x.asIdeal) x.asIdeal.ResidueField)
              ((algebraMap R (Localization.AtPrime x.asIdeal)) ((algebraMap ℚ R) q)) =
              algebraMap ℚ x.asIdeal.ResidueField q
            rw [← IsScalarTower.algebraMap_apply R (Localization.AtPrime x.asIdeal) x.asIdeal.ResidueField,
              ← IsScalarTower.algebraMap_apply ℚ R x.asIdeal.ResidueField]
  -- 1. `g_P.residueFieldMap p₀` is surjective because `ℚ → p₀.asIdeal.ResidueField` is surjective.
  haveI : p₀.asIdeal.IsPrime := p₀.isPrime
  haveI : zC.asIdeal.IsPrime := zC.isPrime
  haveI : (g_P p₀).asIdeal.IsPrime := (g_P p₀).isPrime
  have hres_P_surj : Function.Surjective (g_P.residueFieldMap p₀) := by
    have hQ_surj : Function.Surjective (algebraMap ℚ p₀.asIdeal.ResidueField) := by
      intro u
      obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime p₀.asIdeal) u
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj p₀.asIdeal.primeCompl s
      have hb_not : b.1 ∉ p₀.asIdeal := b.2
      have hb0 : Polynomial.eval 0 b.1 ≠ 0 := by
        intro h0
        apply hb_not
        change b.1 ∈ Ideal.span {Polynomial.X}
        rw [Ideal.mem_span_singleton]
        have hd : Polynomial.X ∣ b.1 - Polynomial.C (Polynomial.coeff b.1 0) :=
          Polynomial.X_dvd_sub_C
        rw [Polynomial.coeff_zero_eq_eval_zero, h0, map_zero, sub_zero] at hd
        exact hd
      let r : ℚ := Polynomial.eval 0 a / Polynomial.eval 0 b.1
      refine ⟨r, ?_⟩
      have hmul : IsLocalRing.residue _ (algebraMap (Polynomial ℚ) _ b.1) *
          IsLocalRing.residue _ s =
          IsLocalRing.residue _ (algebraMap (Polynomial ℚ) _ a) := by
        rw [← map_mul, mul_comm, hab]
      have hmod : ∀ q : Polynomial ℚ,
          IsLocalRing.residue _ (algebraMap (Polynomial ℚ) (Localization.AtPrime p₀.asIdeal) q) =
          algebraMap ℚ p₀.asIdeal.ResidueField (Polynomial.eval 0 q) := by
        intro q
        have hmem : q - Polynomial.C (Polynomial.eval 0 q) ∈ p₀.asIdeal := by
          change q - Polynomial.C (Polynomial.eval 0 q) ∈ Ideal.span {Polynomial.X}
          rw [Ideal.mem_span_singleton, ← Polynomial.coeff_zero_eq_eval_zero]
          exact Polynomial.X_dvd_sub_C
        have hmem_loc : algebraMap (Polynomial ℚ) (Localization.AtPrime p₀.asIdeal)
            (q - Polynomial.C (Polynomial.eval 0 q)) ∈
            IsLocalRing.maximalIdeal (Localization.AtPrime p₀.asIdeal) :=
          (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p₀.asIdeal _).mpr hmem
        have h0 : IsLocalRing.residue (Localization.AtPrime p₀.asIdeal)
            (algebraMap (Polynomial ℚ) (Localization.AtPrime p₀.asIdeal)
              (q - Polynomial.C (Polynomial.eval 0 q))) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr hmem_loc
        rw [map_sub, map_sub] at h0
        have := sub_eq_zero.mp h0
        exact this.trans (by
          change IsLocalRing.residue _ (algebraMap (Polynomial ℚ) _
            (algebraMap ℚ (Polynomial ℚ) (Polynomial.eval 0 q))) = _
          rw [← IsScalarTower.algebraMap_apply ℚ (Polynomial ℚ) (Localization.AtPrime p₀.asIdeal)]
          rfl)
      have hb_ne : algebraMap ℚ p₀.asIdeal.ResidueField (Polynomial.eval 0 b.1) ≠ 0 := by
        intro h0; exact hb0 ((algebraMap ℚ p₀.asIdeal.ResidueField).injective (h0.trans (map_zero _).symm))
      rw [hmod a, hmod b.1] at hmul
      apply mul_left_cancel₀ hb_ne
      rw [← map_mul, show Polynomial.eval 0 b.1 * r = Polynomial.eval 0 a by
        dsimp only [r]; field_simp [hb0], hmul]
    have hfac := spec_res_eq p₀
    have hcomp_surj : Function.Surjective
        (CommRingCat.ofHom (algebraMap ℚ (g_P p₀).asIdeal.ResidueField) ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of ℚ) (g_P p₀)).inv ≫
          g_P.residueFieldMap p₀ ≫
          (Scheme.Spec.residueFieldIso (CommRingCat.of (Polynomial ℚ)) p₀).hom) := by
      rw [hfac]; exact hQ_surj
    intro w
    obtain ⟨u, hu⟩ := hcomp_surj ((Scheme.Spec.residueFieldIso (CommRingCat.of (Polynomial ℚ)) p₀).hom w)
    refine ⟨(Scheme.Spec.residueFieldIso (CommRingCat.of ℚ) (g_P p₀)).inv
      (algebraMap ℚ (g_P p₀).asIdeal.ResidueField u), ?_⟩
    exact (Scheme.Spec.residueFieldIso (CommRingCat.of (Polynomial ℚ)) p₀).commRingCatIsoToRingEquiv.injective hu
  -- 2. `f.residueFieldMap y` is surjective because `f` is `SurjectiveOnStalks`.
  have hres_f_surj : Function.Surjective (f.residueFieldMap y) := by
    intro w
    obtain ⟨s, hs⟩ := (Conic ℚ).residue_surjective y w
    obtain ⟨t, ht⟩ := f.stalkMap_surjective y s
    refine ⟨(P1 ℚ).residue (f y) t, ?_⟩
    have := congrArg (fun m => m t) (Scheme.residue_residueFieldMap f y)
    change f.residueFieldMap y ((P1 ℚ).residue (f y) t) = (Conic ℚ).residue y (f.stalkMap y t) at this
    rw [this, ht, hs]
  -- 3. Combine along `ιC_i ≫ f ≫ p1Str ℚ = g_C` and `ιP j ≫ p1Str ℚ = g_P`.
  have hzC : ιC_i zC = y := by cases i <;> exact hz
  have hcomp_C_surj : Function.Surjective (g_C.residueFieldMap zC) := by
    haveI : IsOpenImmersion ιC_i := by
      cases i <;> exact (conicGlue ℚ).ι_isOpenImmersion _
    haveI : IsOpenImmersion (ιP j) := by
      cases j <;> exact (p1Glue ℚ).ι_isOpenImmersion _
    have heq1 : g_C = ιC_i ≫ f ≫ p1Str ℚ := by rw [hf_str, hιC_str]
    have hsurj_of_eq : ∀ {X Y : Scheme.{0}} {a b : X ⟶ Y} (hab : a = b) (x : X),
        Function.Surjective (a.residueFieldMap x) → Function.Surjective (b.residueFieldMap x) := by
      intro _ _ _ _ hab _ h; subst hab; exact h
    have hp1_surj : Function.Surjective ((p1Str ℚ).residueFieldMap (f (ιC_i zC))) := by
      have hfy : f (ιC_i zC) = ιP j p₀ := by rw [hzC, hy]
      have hp1_at : Function.Surjective ((p1Str ℚ).residueFieldMap (ιP j p₀)) := by
        have hcomp_s : Function.Surjective
            ((p1Str ℚ).residueFieldMap (ιP j p₀) ≫ (ιP j).residueFieldMap p₀) := by
          rw [← Scheme.residueFieldMap_comp (ιP j) (p1Str ℚ) p₀]
          exact hsurj_of_eq hιP_str.symm p₀ hres_P_surj
        have hιP_bij := (asIso ((ιP j).residueFieldMap p₀)).commRingCatIsoToRingEquiv.bijective
        intro u
        obtain ⟨v, hv⟩ := hcomp_s ((ιP j).residueFieldMap p₀ u)
        exact ⟨v, hιP_bij.1 hv⟩
      have hpt : ∀ (x : P1 ℚ), x = ιP j p₀ → Function.Surjective ((p1Str ℚ).residueFieldMap x) := by
        intro x hx; subst hx; exact hp1_at
      exact hpt _ hfy
    have h1 : Function.Surjective
        ((p1Str ℚ).residueFieldMap (f (ιC_i zC)) ≫ f.residueFieldMap (ιC_i zC) ≫
          ιC_i.residueFieldMap zC) := by
      have hιC_surj : Function.Surjective (ιC_i.residueFieldMap zC) :=
        (asIso (ιC_i.residueFieldMap zC)).commRingCatIsoToRingEquiv.surjective
      have hf_at : Function.Surjective (f.residueFieldMap (ιC_i zC)) := by
        rw [hzC]; exact hres_f_surj
      exact hιC_surj.comp (hf_at.comp hp1_surj)
    rw [heq1, Scheme.residueFieldMap_comp, Scheme.residueFieldMap_comp]
    exact h1
  -- 4. Extract a `ℚ`-algebra hom `conicRing ℚ →+* ℚ`.
  let K := zC.asIdeal.ResidueField
  let halg : ℚ →+* K := algebraMap ℚ K
  have halg_surj : Function.Surjective halg := by
    haveI : (g_C zC).asIdeal.IsPrime := (g_C zC).isPrime
    have hQ_surj : Function.Surjective (algebraMap ℚ (g_C zC).asIdeal.ResidueField) := by
      intro x
      obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime (g_C zC).asIdeal) x
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (g_C zC).asIdeal.primeCompl s
      have hb0 : b.1 ≠ 0 := by
        intro h0; exact b.2 (by rw [h0]; exact (g_C zC).asIdeal.zero_mem)
      refine ⟨a / b.1, ?_⟩
      have hmul : IsLocalRing.residue _ (algebraMap ℚ _ b.1) * IsLocalRing.residue _ s =
          IsLocalRing.residue _ (algebraMap ℚ _ a) := by
        rw [← map_mul, mul_comm, hab]
      have hb_ne : algebraMap ℚ (g_C zC).asIdeal.ResidueField b.1 ≠ 0 := fun h0 =>
        hb0 ((algebraMap ℚ (g_C zC).asIdeal.ResidueField).injective (h0.trans (map_zero _).symm))
      apply mul_left_cancel₀ hb_ne
      rw [← map_mul, mul_div_cancel₀ _ hb0]
      exact hmul.symm
    rw [show halg = (CommRingCat.ofHom (algebraMap ℚ zC.asIdeal.ResidueField)).hom from rfl,
      ← spec_res_eq zC]
    exact (Scheme.Spec.residueFieldIso (CommRingCat.of (conicRing ℚ)) zC).commRingCatIsoToRingEquiv.surjective.comp
      (hcomp_C_surj.comp
        ((Scheme.Spec.residueFieldIso (CommRingCat.of ℚ) (g_C zC)).symm.commRingCatIsoToRingEquiv.surjective.comp
          hQ_surj))
  let e : ℚ ≃+* K := RingEquiv.ofBijective halg ⟨halg.injective, halg_surj⟩
  let g : conicRing ℚ →+* ℚ := e.symm.toRingHom.comp (algebraMap (conicRing ℚ) K)
  have hg : g.comp (algebraMap ℚ (conicRing ℚ)) = RingHom.id ℚ := by
    ext r
    change e.symm (algebraMap (conicRing ℚ) K (algebraMap ℚ (conicRing ℚ) r)) = r
    rw [← IsScalarTower.algebraMap_apply ℚ (conicRing ℚ) K r]
    exact e.symm_apply_apply r
  exact no_conic_rat_algHom g hg

private lemma no_iso :
    ¬ ∃ e : Conic ℚ ≅ P1 ℚ, e.hom ≫ p1Str ℚ = conicStr ℚ :=
  fun ⟨e, he⟩ => no_closed_immersion ⟨e.hom, inferInstance, he⟩

end MO275294

theorem OMA.solution : type_of% @OMA.S_mo_275294.main := by
  refine ⟨?_, MO275294.no_rat_point, MO275294.no_iso, MO275294.no_closed_immersion⟩
  obtain ⟨eC, heC⟩ := MO275294.conicBaseChangeExists (AlgebraicClosure ℚ)
  obtain ⟨eP, heP⟩ := MO275294.p1BaseChangeExists (AlgebraicClosure ℚ)
  obtain ⟨eIso, heIso⟩ := MO275294.conicIsoP1OverL (AlgebraicClosure ℚ)
  refine ⟨eC.symm ≪≫ eIso ≪≫ eP, ?_⟩
  simp only [CategoryTheory.Iso.trans_hom, CategoryTheory.Iso.symm_hom, CategoryTheory.Category.assoc]
  rw [heP, heIso, ← heC, CategoryTheory.Iso.inv_hom_id_assoc]
