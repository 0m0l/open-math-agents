import OMAStatements.S_mo_298299

/-!
# Proof of MathOverflow 298299: Gurski's Definition of a Strict Functor of Tricategories

Proves all four parts of `OMA.S_mo_298299.main`:
1. Every strict pseudofunctor of bicategories automatically preserves `a, l, r`.
2. Every Gurski strict trihomomorphism automatically preserves all four
   modifications `π, μ, λ, ρ`:
   - `π` follows from `pi_coh`,
   - `μ` follows from `mu_coh`,
   - `λ` follows from `ta2` together with `π`/`μ` preservation, `Cell3Iso`
     cancellation, `a_inv` cancellation, and injectivity of `whiskerL3 (id1 z)`,
   - `ρ` follows from `ta3` together with `π`/`μ` preservation, `Cell3Iso`
     cancellation, `a_inv` cancellation, and injectivity of `whiskerR3 _ (id1 x)`.
3. Skeletal one-object `Z/2Z`-tricategory counterexample (`π = k ∧ h ∧ g ∧ f` vs `0`)
   showing a strict underlying map preserving `a, l, r, λ, μ, ρ` can fail on `π`.
4. Skeletal one-object `Z/2Z`-tricategory counterexample (`μ = true` vs `false`)
   showing a strict underlying map preserving `a, l, r, π, λ, ρ` can fail on `μ`.
-/

namespace OMA.S_mo_298299

/-! ## Part 1: Bicategory Parallel -/

private theorem bicat_id2_heq {C : Bicategory} {x y : C.Obj} {f g : C.Hom x y}
    (h : f = g) : HEq (C.id2 f) (C.id2 g) := by
  subst h; rfl

private theorem bicat_vcomp_heq {C : Bicategory} {x y : C.Obj}
    {f₁ g₁ h₁ f₂ g₂ h₂ : C.Hom x y}
    {β₁ : C.Cell g₁ h₁} {β₂ : C.Cell g₂ h₂}
    {α₁ : C.Cell f₁ g₁} {α₂ : C.Cell f₂ g₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hβ : HEq β₁ β₂) (hα : HEq α₁ α₂) :
    HEq (C.vcomp β₁ α₁) (C.vcomp β₂ α₂) := by
  subst hf; subst hg; subst hh; cases hβ; cases hα; rfl

private theorem bicat_hcomp_heq {C : Bicategory} {x y z : C.Obj}
    {f₁ f₂ f₁' f₂' : C.Hom x y} {g₁ g₂ g₁' g₂' : C.Hom y z}
    {β₁ : C.Cell g₁ g₂} {β₂ : C.Cell g₁' g₂'}
    {α₁ : C.Cell f₁ f₂} {α₂ : C.Cell f₁' f₂'}
    (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂')
    (hβ : HEq β₁ β₂) (hα : HEq α₁ α₂) :
    HEq (C.hcomp β₁ α₁) (C.hcomp β₂ α₂) := by
  subst hf₁; subst hf₂; subst hg₁; subst hg₂; cases hβ; cases hα; rfl

private theorem strict_pseudofunctor_preserves_a {B C : Bicategory} (F : Pseudofunctor B C)
    (hF : IsStrictPseudofunctor F) {w x y z : B.Obj}
    (h : B.Hom y z) (g : B.Hom x y) (f : B.Hom w x) :
    HEq (F.map2 (B.a h g f)) (C.a (F.map1 h) (F.map1 g) (F.map1 f)) := by
  have h1 : HEq (C.hcomp (F.χ h g) (C.id2 (F.map1 f)))
      (C.id2 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
    HEq.trans
      (bicat_hcomp_heq rfl rfl rfl (hF.map1_comp h g) (hF.χ_id h g) HEq.rfl)
      (heq_of_eq (C.hcomp_id (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f)))
  have hχ1 : HEq (F.χ (B.comp1 h g) f)
      (C.id2 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
    HEq.trans (hF.χ_id (B.comp1 h g) f)
      (bicat_id2_heq (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_comp h g)))
  have h2 : HEq (C.vcomp (F.χ (B.comp1 h g) f) (C.hcomp (F.χ h g) (C.id2 (F.map1 f))))
      (C.id2 (C.comp1 (C.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
    HEq.trans
      (bicat_vcomp_heq rfl
        (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_comp h g))
        ((hF.map1_comp (B.comp1 h g) f).trans
          (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_comp h g)))
        hχ1 h1)
      (heq_of_eq (C.vcomp_id_left _))
  have hLHS : HEq
      (C.vcomp (F.map2 (B.a h g f))
        (C.vcomp (F.χ (B.comp1 h g) f) (C.hcomp (F.χ h g) (C.id2 (F.map1 f)))))
      (F.map2 (B.a h g f)) := by
    have h2' : HEq (C.vcomp (F.χ (B.comp1 h g) f) (C.hcomp (F.χ h g) (C.id2 (F.map1 f))))
        (C.id2 (F.map1 (B.comp1 (B.comp1 h g) f))) :=
      HEq.trans h2
        (bicat_id2_heq ((hF.map1_comp (B.comp1 h g) f).trans
          (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_comp h g))).symm)
    exact HEq.trans
      (bicat_vcomp_heq
        ((hF.map1_comp (B.comp1 h g) f).trans
          (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_comp h g))).symm
        rfl rfl HEq.rfl h2')
      (heq_of_eq (C.vcomp_id_right _))
  have h3 : HEq (C.hcomp (C.id2 (F.map1 h)) (F.χ g f))
      (C.id2 (C.comp1 (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))) :=
    HEq.trans
      (bicat_hcomp_heq rfl (hF.map1_comp g f) rfl rfl HEq.rfl (hF.χ_id g f))
      (heq_of_eq (C.hcomp_id (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f))))
  have hχ2 : HEq (F.χ h (B.comp1 g f))
      (C.id2 (C.comp1 (F.map1 h) (C.comp1 (F.map1 g) (F.map1 f)))) :=
    HEq.trans (hF.χ_id h (B.comp1 g f))
      (bicat_id2_heq (congrArg (C.comp1 (F.map1 h)) (hF.map1_comp g f)))
  have h4 : HEq (C.vcomp (C.hcomp (C.id2 (F.map1 h)) (F.χ g f))
        (C.a (F.map1 h) (F.map1 g) (F.map1 f)))
      (C.a (F.map1 h) (F.map1 g) (F.map1 f)) :=
    HEq.trans
      (bicat_vcomp_heq rfl rfl (congrArg (C.comp1 (F.map1 h)) (hF.map1_comp g f)) h3 HEq.rfl)
      (heq_of_eq (C.vcomp_id_left _))
  have hRHS : HEq
      (C.vcomp (F.χ h (B.comp1 g f))
        (C.vcomp (C.hcomp (C.id2 (F.map1 h)) (F.χ g f))
          (C.a (F.map1 h) (F.map1 g) (F.map1 f))))
      (C.a (F.map1 h) (F.map1 g) (F.map1 f)) :=
    HEq.trans
      (bicat_vcomp_heq rfl
        (congrArg (C.comp1 (F.map1 h)) (hF.map1_comp g f))
        ((hF.map1_comp h (B.comp1 g f)).trans
          (congrArg (C.comp1 (F.map1 h)) (hF.map1_comp g f)))
        hχ2 h4)
      (heq_of_eq (C.vcomp_id_left _))
  exact HEq.trans (HEq.symm hLHS) (HEq.trans (heq_of_eq (F.assoc_coh h g f)) hRHS)

private theorem strict_pseudofunctor_preserves_l {B C : Bicategory} (F : Pseudofunctor B C)
    (hF : IsStrictPseudofunctor F) {x y : B.Obj} (f : B.Hom x y) :
    HEq (F.map2 (B.l f)) (C.l (F.map1 f)) := by
  have h1 : HEq (C.hcomp (F.ι y) (C.id2 (F.map1 f)))
      (C.id2 (C.comp1 (C.id1 (F.obj y)) (F.map1 f))) :=
    HEq.trans
      (bicat_hcomp_heq rfl rfl rfl (hF.map1_id y) (hF.ι_id y) HEq.rfl)
      (heq_of_eq (C.hcomp_id (C.id1 (F.obj y)) (F.map1 f)))
  have hχ : HEq (F.χ (B.id1 y) f) (C.id2 (C.comp1 (C.id1 (F.obj y)) (F.map1 f))) :=
    HEq.trans (hF.χ_id (B.id1 y) f)
      (bicat_id2_heq (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_id y)))
  have h2 : HEq (C.vcomp (F.χ (B.id1 y) f) (C.hcomp (F.ι y) (C.id2 (F.map1 f))))
      (C.id2 (F.map1 (B.comp1 (B.id1 y) f))) :=
    HEq.trans
      (HEq.trans
        (bicat_vcomp_heq rfl
          (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_id y))
          ((hF.map1_comp (B.id1 y) f).trans
            (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_id y)))
          hχ h1)
        (heq_of_eq (C.vcomp_id_left _)))
      (bicat_id2_heq ((hF.map1_comp (B.id1 y) f).trans
        (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_id y))).symm)
  have hLHS : HEq
      (C.vcomp (F.map2 (B.l f))
        (C.vcomp (F.χ (B.id1 y) f) (C.hcomp (F.ι y) (C.id2 (F.map1 f)))))
      (F.map2 (B.l f)) :=
    HEq.trans
      (bicat_vcomp_heq
        ((hF.map1_comp (B.id1 y) f).trans
          (congrArg (fun u => C.comp1 u (F.map1 f)) (hF.map1_id y))).symm
        rfl rfl HEq.rfl h2)
      (heq_of_eq (C.vcomp_id_right _))
  exact HEq.trans (HEq.symm hLHS) (heq_of_eq (F.left_unit_coh f))

private theorem strict_pseudofunctor_preserves_r {B C : Bicategory} (F : Pseudofunctor B C)
    (hF : IsStrictPseudofunctor F) {x y : B.Obj} (f : B.Hom x y) :
    HEq (F.map2 (B.r f)) (C.r (F.map1 f)) := by
  have h1 : HEq (C.hcomp (C.id2 (F.map1 f)) (F.ι x))
      (C.id2 (C.comp1 (F.map1 f) (C.id1 (F.obj x)))) :=
    HEq.trans
      (bicat_hcomp_heq rfl (hF.map1_id x) rfl rfl HEq.rfl (hF.ι_id x))
      (heq_of_eq (C.hcomp_id (F.map1 f) (C.id1 (F.obj x))))
  have hχ : HEq (F.χ f (B.id1 x)) (C.id2 (C.comp1 (F.map1 f) (C.id1 (F.obj x)))) :=
    HEq.trans (hF.χ_id f (B.id1 x))
      (bicat_id2_heq (congrArg (C.comp1 (F.map1 f)) (hF.map1_id x)))
  have h2 : HEq (C.vcomp (F.χ f (B.id1 x)) (C.hcomp (C.id2 (F.map1 f)) (F.ι x)))
      (C.id2 (F.map1 (B.comp1 f (B.id1 x)))) :=
    HEq.trans
      (HEq.trans
        (bicat_vcomp_heq rfl
          (congrArg (C.comp1 (F.map1 f)) (hF.map1_id x))
          ((hF.map1_comp f (B.id1 x)).trans
            (congrArg (C.comp1 (F.map1 f)) (hF.map1_id x)))
          hχ h1)
        (heq_of_eq (C.vcomp_id_left _)))
      (bicat_id2_heq ((hF.map1_comp f (B.id1 x)).trans
        (congrArg (C.comp1 (F.map1 f)) (hF.map1_id x))).symm)
  have hLHS : HEq
      (C.vcomp (F.map2 (B.r f))
        (C.vcomp (F.χ f (B.id1 x)) (C.hcomp (C.id2 (F.map1 f)) (F.ι x))))
      (F.map2 (B.r f)) :=
    HEq.trans
      (bicat_vcomp_heq
        ((hF.map1_comp f (B.id1 x)).trans
          (congrArg (C.comp1 (F.map1 f)) (hF.map1_id x))).symm
        rfl rfl HEq.rfl h2)
      (heq_of_eq (C.vcomp_id_right _))
  exact HEq.trans (HEq.symm hLHS) (heq_of_eq (F.right_unit_coh f))

/-! ## Part 2: Tricategory Core HEq Congruence, `IsId3`, and Cancellation Toolkit -/

private theorem reidx3_heq {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    {α α' β β' : T.Cell2 f g} (hα : α = α') (hβ : β = β') (θ : T.Cell3 α β) :
    HEq (T.reidx3 hα hβ θ) θ := by
  cases hα; cases hβ; rfl

private theorem id2_heq {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    (h : f = g) : HEq (T.id2 f) (T.id2 g) := by
  subst h; rfl

private theorem comp2_heq {T : TricategoryCore} {x y : T.Obj}
    {f₁ g₁ h₁ f₂ g₂ h₂ : T.Cell1 x y}
    {β₁ : T.Cell2 g₁ h₁} {β₂ : T.Cell2 g₂ h₂}
    {α₁ : T.Cell2 f₁ g₁} {α₂ : T.Cell2 f₂ g₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hβ : HEq β₁ β₂) (hα : HEq α₁ α₂) :
    HEq (T.comp2 β₁ α₁) (T.comp2 β₂ α₂) := by
  subst hf; subst hg; subst hh; cases hβ; cases hα; rfl

private theorem whiskerL2_heq {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} {f₁ f₂ f₁' f₂' : T.Cell1 x y}
    {α₁ : T.Cell2 f₁ f₂} {α₂ : T.Cell2 f₁' f₂'}
    (hg : g₁ = g₂) (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂') (hα : HEq α₁ α₂) :
    HEq (T.whiskerL2 g₁ α₁) (T.whiskerL2 g₂ α₂) := by
  subst hg; subst hf₁; subst hf₂; cases hα; rfl

private theorem whiskerR2_heq {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ g₁' g₂' : T.Cell1 y z} {f₁ f₂ : T.Cell1 x y}
    {α₁ : T.Cell2 g₁ g₂} {α₂ : T.Cell2 g₁' g₂'}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (hf : f₁ = f₂) (hα : HEq α₁ α₂) :
    HEq (T.whiskerR2 α₁ f₁) (T.whiskerR2 α₂ f₂) := by
  subst hg₁; subst hg₂; subst hf; cases hα; rfl

private theorem id3_heq {T : TricategoryCore} {x y : T.Obj}
    {f₁ g₁ f₂ g₂ : T.Cell1 x y} {α₁ : T.Cell2 f₁ g₁} {α₂ : T.Cell2 f₂ g₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hα : HEq α₁ α₂) :
    HEq (T.id3 α₁) (T.id3 α₂) := by
  subst hf; subst hg; cases hα; rfl

private theorem vcomp3_heq {T : TricategoryCore} {x y : T.Obj}
    {f₁ g₁ f₂ g₂ : T.Cell1 x y}
    {α₁ β₁ γ₁ : T.Cell2 f₁ g₁} {α₂ β₂ γ₂ : T.Cell2 f₂ g₂}
    {θ₂ : T.Cell3 β₁ γ₁} {θ₂' : T.Cell3 β₂ γ₂}
    {θ₁ : T.Cell3 α₁ β₁} {θ₁' : T.Cell3 α₂ β₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂) (hγ : HEq γ₁ γ₂)
    (h2 : HEq θ₂ θ₂') (h1 : HEq θ₁ θ₁') :
    HEq (T.vcomp3 θ₂ θ₁) (T.vcomp3 θ₂' θ₁') := by
  subst hf; subst hg; cases hα; cases hβ; cases hγ; cases h2; cases h1; rfl

private theorem hcomp3_heq {T : TricategoryCore} {x y : T.Obj}
    {f₁ g₁ h₁ f₂ g₂ h₂ : T.Cell1 x y}
    {α₁ α₂ : T.Cell2 f₁ g₁} {β₁ β₂ : T.Cell2 g₁ h₁}
    {α₁' α₂' : T.Cell2 f₂ g₂} {β₁' β₂' : T.Cell2 g₂ h₂}
    {η : T.Cell3 β₁ β₂} {η' : T.Cell3 β₁' β₂'}
    {θ : T.Cell3 α₁ α₂} {θ' : T.Cell3 α₁' α₂'}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hh : h₁ = h₂)
    (hα₁ : HEq α₁ α₁') (hα₂ : HEq α₂ α₂')
    (hβ₁ : HEq β₁ β₁') (hβ₂ : HEq β₂ β₂')
    (hη : HEq η η') (hθ : HEq θ θ') :
    HEq (T.hcomp3 η θ) (T.hcomp3 η' θ') := by
  subst hf; subst hg; subst hh
  cases hα₁; cases hα₂; cases hβ₁; cases hβ₂; cases hη; cases hθ; rfl

private theorem whiskerL3_heq {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} {f₁ f₂ f₁' f₂' : T.Cell1 x y}
    {α β : T.Cell2 f₁ f₂} {α' β' : T.Cell2 f₁' f₂'}
    {θ : T.Cell3 α β} {θ' : T.Cell3 α' β'}
    (hg : g₁ = g₂) (hf₁ : f₁ = f₁') (hf₂ : f₂ = f₂')
    (hα : HEq α α') (hβ : HEq β β') (hθ : HEq θ θ') :
    HEq (T.whiskerL3 g₁ θ) (T.whiskerL3 g₂ θ') := by
  subst hg; subst hf₁; subst hf₂; cases hα; cases hβ; cases hθ; rfl

private theorem whiskerR3_heq {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ g₁' g₂' : T.Cell1 y z} {f₁ f₂ : T.Cell1 x y}
    {α β : T.Cell2 g₁ g₂} {α' β' : T.Cell2 g₁' g₂'}
    {θ : T.Cell3 α β} {θ' : T.Cell3 α' β'}
    (hg₁ : g₁ = g₁') (hg₂ : g₂ = g₂') (hf : f₁ = f₂)
    (hα : HEq α α') (hβ : HEq β β') (hθ : HEq θ θ') :
    HEq (T.whiskerR3 θ f₁) (T.whiskerR3 θ' f₂) := by
  subst hg₁; subst hg₂; subst hf; cases hα; cases hβ; cases hθ; rfl

private theorem comp2_id_left_heq {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {β : T.Cell2 g h} {α : T.Cell2 f g}
    (hgh : g = h) (hβ : HEq β (T.id2 g)) :
    HEq (T.comp2 β α) α := by
  subst hgh; cases hβ; exact heq_of_eq (T.comp2_id_left α)

private theorem comp2_id_right_heq {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {β : T.Cell2 g h} {α : T.Cell2 f g}
    (hfg : f = g) (hα : HEq α (T.id2 g)) :
    HEq (T.comp2 β α) β := by
  subst hfg; cases hα; exact heq_of_eq (T.comp2_id_right β)

private theorem hcomp3_id2_left_heq {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {β : T.Cell2 g h} {α₁ α₂ : T.Cell2 f g}
    (θ : T.Cell3 α₁ α₂) (hgh : g = h) (hβ : HEq β (T.id2 g)) :
    HEq (T.hcomp3 (T.id3 β) θ) θ := by
  subst hgh; cases hβ; exact T.hcomp3_id2_left θ

private theorem hcomp3_id2_right_heq {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {β₁ β₂ : T.Cell2 g h} {α : T.Cell2 f g}
    (η : T.Cell3 β₁ β₂) (hfg : f = g) (hα : HEq α (T.id2 g)) :
    HEq (T.hcomp3 η (T.id3 α)) η := by
  subst hfg; cases hα; exact T.hcomp3_id2_right η

/-- Predicate stating that a 3-cell is an identity 3-cell (up to boundary equality). -/
private def IsId3 {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    {α β : T.Cell2 f g} (θ : T.Cell3 α β) : Prop :=
  ∃ (_ : α = β), HEq θ (T.id3 α)

private theorem isId3_id3 {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    (α : T.Cell2 f g) : IsId3 (T.id3 α) :=
  ⟨rfl, HEq.rfl⟩

private theorem isId3_of_heq {T : TricategoryCore} {x y : T.Obj}
    {f₁ g₁ f₂ g₂ : T.Cell1 x y} {α₁ β₁ : T.Cell2 f₁ g₁} {γ₂ : T.Cell2 f₂ g₂}
    {θ : T.Cell3 α₁ β₁} (hf : f₁ = f₂) (hg : g₁ = g₂)
    (hα : HEq α₁ γ₂) (hβ : HEq β₁ γ₂) (hθ : HEq θ (T.id3 γ₂)) :
    IsId3 θ := by
  subst hf; subst hg; cases hα; cases hβ; cases hθ; exact ⟨rfl, HEq.rfl⟩

private theorem isId3_hcomp3 {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {α₁ α₂ : T.Cell2 f g} {β₁ β₂ : T.Cell2 g h}
    {η : T.Cell3 β₁ β₂} {θ : T.Cell3 α₁ α₂}
    (hη : IsId3 η) (hθ : IsId3 θ) : IsId3 (T.hcomp3 η θ) := by
  rcases hη with ⟨rfl, hη⟩
  rcases hθ with ⟨rfl, hθ⟩
  cases hη; cases hθ
  exact ⟨rfl, heq_of_eq (T.hcomp3_id _ _)⟩

private theorem isId3_whiskerL3 {T : TricategoryCore} {x y z : T.Obj}
    (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂}
    {θ : T.Cell3 α β} (hθ : IsId3 θ) : IsId3 (T.whiskerL3 g θ) := by
  rcases hθ with ⟨rfl, hθ⟩
  cases hθ
  exact ⟨rfl, heq_of_eq (T.whiskerL3_id _ _)⟩

private theorem isId3_whiskerR3 {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} {α β : T.Cell2 g₁ g₂}
    {θ : T.Cell3 α β} (hθ : IsId3 θ) (f : T.Cell1 x y) : IsId3 (T.whiskerR3 θ f) := by
  rcases hθ with ⟨rfl, hθ⟩
  cases hθ
  exact ⟨rfl, heq_of_eq (T.whiskerR3_id _ _)⟩

private theorem isId3_reidx3 {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    {α α' β β' : T.Cell2 f g} (hα : α = α') (hβ : β = β')
    {θ : T.Cell3 α β} (hθ : IsId3 θ) : IsId3 (T.reidx3 hα hβ θ) := by
  subst hα; subst hβ; exact hθ

private theorem congr_comp1 {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} {f₁ f₂ : T.Cell1 x y}
    (hg : g₁ = g₂) (hf : f₁ = f₂) : T.comp1 g₁ f₁ = T.comp1 g₂ f₂ := by
  subst hg; subst hf; rfl

private theorem isId3_vcomp3 {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    {α β γ : T.Cell2 f g} {η : T.Cell3 β γ} {θ : T.Cell3 α β}
    (hη : IsId3 η) (hθ : IsId3 θ) : IsId3 (T.vcomp3 η θ) := by
  rcases hη with ⟨rfl, hη⟩
  rcases hθ with ⟨rfl, hθ⟩
  cases hη; cases hθ
  exact ⟨rfl, heq_of_eq (T.vcomp3_id_left _)⟩

private theorem vcomp3_isId3_left {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    {α β γ : T.Cell2 f g} {η : T.Cell3 β γ} (hη : IsId3 η) (θ : T.Cell3 α β) :
    HEq (T.vcomp3 η θ) θ := by
  rcases hη with ⟨rfl, hη⟩; cases hη; exact heq_of_eq (T.vcomp3_id_left θ)

private theorem vcomp3_isId3_right {T : TricategoryCore} {x y : T.Obj} {f g : T.Cell1 x y}
    {α β γ : T.Cell2 f g} (η : T.Cell3 β γ) {θ : T.Cell3 α β} (hθ : IsId3 θ) :
    HEq (T.vcomp3 η θ) η := by
  rcases hθ with ⟨rfl, hθ⟩; cases hθ; exact heq_of_eq (T.vcomp3_id_right η)

private theorem transport_cell3 {T : TricategoryCore} {x y : T.Obj}
    {f₁ g₁ f₂ g₂ : T.Cell1 x y}
    {α₁ β₁ : T.Cell2 f₁ g₁} {α₂ β₂ : T.Cell2 f₂ g₂}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (hα : HEq α₁ α₂) (hβ : HEq β₁ β₂)
    (θ : T.Cell3 α₁ β₁) :
    ∃ θ' : T.Cell3 α₂ β₂, HEq θ' θ := by
  subst hf; subst hg; cases hα; cases hβ; exact ⟨θ, HEq.rfl⟩

/-! ### Cancellation and Whiskering Injectivity Lemmas -/

private theorem cell3Iso_cancel_left {T : TricategoryCore} {x y : T.Obj}
    {f g : T.Cell1 x y} {α β γ : T.Cell2 f g}
    (e : Cell3Iso T β γ) {θ₁ θ₂ : T.Cell3 α β}
    (h : T.vcomp3 e.hom θ₁ = T.vcomp3 e.hom θ₂) : θ₁ = θ₂ := by
  have h1 := congrArg (T.vcomp3 e.inv) h
  rw [← T.vcomp3_assoc, ← T.vcomp3_assoc, e.inv_left, T.vcomp3_id_left, T.vcomp3_id_left] at h1
  exact h1

private theorem cell3Iso_cancel_right {T : TricategoryCore} {x y : T.Obj}
    {f g : T.Cell1 x y} {α β γ : T.Cell2 f g}
    (e : Cell3Iso T α β) {θ₁ θ₂ : T.Cell3 β γ}
    (h : T.vcomp3 θ₁ e.hom = T.vcomp3 θ₂ e.hom) : θ₁ = θ₂ := by
  have h1 := congrArg (fun u => T.vcomp3 u e.inv) h
  rw [T.vcomp3_assoc, T.vcomp3_assoc, e.inv_right, T.vcomp3_id_right, T.vcomp3_id_right] at h1
  exact h1

private def cell3Iso_reidx {T : TricategoryCore} {x y : T.Obj}
    {f g : T.Cell1 x y} {α α' β β' : T.Cell2 f g}
    (hα : α = α') (hβ : β = β') (e : Cell3Iso T α β) :
    Cell3Iso T α' β' := by
  subst hα; subst hβ; exact e

private theorem cell3Iso_reidx_hom {T : TricategoryCore} {x y : T.Obj}
    {f g : T.Cell1 x y} {α α' β β' : T.Cell2 f g}
    (hα : α = α') (hβ : β = β') (e : Cell3Iso T α β) :
    (cell3Iso_reidx hα hβ e).hom = T.reidx3 hα hβ e.hom := by
  subst hα; subst hβ; rfl

private def cell3Iso_hcomp_left_id {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} (γ : T.Cell2 g h) {α β : T.Cell2 f g}
    (e : Cell3Iso T α β) :
    Cell3Iso T (T.comp2 γ α) (T.comp2 γ β) where
  hom := T.hcomp3 (T.id3 γ) e.hom
  inv := T.hcomp3 (T.id3 γ) e.inv
  inv_left := by rw [T.interchange3, T.vcomp3_id_left, e.inv_left, T.hcomp3_id]
  inv_right := by rw [T.interchange3, T.vcomp3_id_left, e.inv_right, T.hcomp3_id]

private def cell3Iso_hcomp_right_id {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {α β : T.Cell2 g h}
    (e : Cell3Iso T α β) (γ : T.Cell2 f g) :
    Cell3Iso T (T.comp2 α γ) (T.comp2 β γ) where
  hom := T.hcomp3 e.hom (T.id3 γ)
  inv := T.hcomp3 e.inv (T.id3 γ)
  inv_left := by rw [T.interchange3, T.vcomp3_id_left, e.inv_left, T.hcomp3_id]
  inv_right := by rw [T.interchange3, T.vcomp3_id_left, e.inv_right, T.hcomp3_id]

private def cell3Iso_whiskerL {T : TricategoryCore} {x y z : T.Obj}
    (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂}
    (e : Cell3Iso T α β) :
    Cell3Iso T (T.whiskerL2 g α) (T.whiskerL2 g β) where
  hom := T.whiskerL3 g e.hom
  inv := T.whiskerL3 g e.inv
  inv_left := by rw [← T.whiskerL3_vcomp, e.inv_left, T.whiskerL3_id]
  inv_right := by rw [← T.whiskerL3_vcomp, e.inv_right, T.whiskerL3_id]

private def cell3Iso_whiskerR {T : TricategoryCore} {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} {α β : T.Cell2 g₁ g₂}
    (e : Cell3Iso T α β) (f : T.Cell1 x y) :
    Cell3Iso T (T.whiskerR2 α f) (T.whiskerR2 β f) where
  hom := T.whiskerR3 e.hom f
  inv := T.whiskerR3 e.inv f
  inv_left := by rw [← T.whiskerR3_vcomp, e.inv_left, T.whiskerR3_id]
  inv_right := by rw [← T.whiskerR3_vcomp, e.inv_right, T.whiskerR3_id]

private theorem hcomp3_cancel_right_id3 {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {α β : T.Cell2 g h} {u : T.Cell2 f g}
    (u_inv : T.Cell2 g f) (hu : T.comp2 u u_inv = T.id2 g)
    {θ₁ θ₂ : T.Cell3 α β}
    (heq : T.hcomp3 θ₁ (T.id3 u) = T.hcomp3 θ₂ (T.id3 u)) : θ₁ = θ₂ := by
  have hL : HEq (T.hcomp3 (T.hcomp3 θ₁ (T.id3 u)) (T.id3 u_inv)) θ₁ := by
    have h1 := T.hcomp3_assoc θ₁ (T.id3 u) (T.id3 u_inv)
    have h2 : HEq (T.hcomp3 (T.id3 u) (T.id3 u_inv)) (T.id3 (T.id2 g)) :=
      HEq.trans (heq_of_eq (T.hcomp3_id u u_inv)) (id3_heq rfl rfl (heq_of_eq hu))
    have h3 : HEq (T.hcomp3 θ₁ (T.hcomp3 (T.id3 u) (T.id3 u_inv)))
        (T.hcomp3 θ₁ (T.id3 (T.id2 g))) :=
      hcomp3_heq rfl rfl rfl (heq_of_eq hu) (heq_of_eq hu) HEq.rfl HEq.rfl HEq.rfl h2
    exact HEq.trans h1 (HEq.trans h3 (T.hcomp3_id2_right θ₁))
  have hR : HEq (T.hcomp3 (T.hcomp3 θ₂ (T.id3 u)) (T.id3 u_inv)) θ₂ := by
    have h1 := T.hcomp3_assoc θ₂ (T.id3 u) (T.id3 u_inv)
    have h2 : HEq (T.hcomp3 (T.id3 u) (T.id3 u_inv)) (T.id3 (T.id2 g)) :=
      HEq.trans (heq_of_eq (T.hcomp3_id u u_inv)) (id3_heq rfl rfl (heq_of_eq hu))
    have h3 : HEq (T.hcomp3 θ₂ (T.hcomp3 (T.id3 u) (T.id3 u_inv)))
        (T.hcomp3 θ₂ (T.id3 (T.id2 g))) :=
      hcomp3_heq rfl rfl rfl (heq_of_eq hu) (heq_of_eq hu) HEq.rfl HEq.rfl HEq.rfl h2
    exact HEq.trans h1 (HEq.trans h3 (T.hcomp3_id2_right θ₂))
  have hmid : T.hcomp3 (T.hcomp3 θ₁ (T.id3 u)) (T.id3 u_inv) =
      T.hcomp3 (T.hcomp3 θ₂ (T.id3 u)) (T.id3 u_inv) := by rw [heq]
  exact eq_of_heq (HEq.trans (HEq.symm hL) (HEq.trans (heq_of_eq hmid) hR))

private theorem hcomp3_cancel_left_id3 {T : TricategoryCore} {x y : T.Obj}
    {f g h : T.Cell1 x y} {u : T.Cell2 g h} {α β : T.Cell2 f g}
    (u_inv : T.Cell2 h g) (hu : T.comp2 u_inv u = T.id2 g)
    {θ₁ θ₂ : T.Cell3 α β}
    (heq : T.hcomp3 (T.id3 u) θ₁ = T.hcomp3 (T.id3 u) θ₂) : θ₁ = θ₂ := by
  have hL : HEq (T.hcomp3 (T.id3 u_inv) (T.hcomp3 (T.id3 u) θ₁)) θ₁ := by
    have h1 := HEq.symm (T.hcomp3_assoc (T.id3 u_inv) (T.id3 u) θ₁)
    have h2 : HEq (T.hcomp3 (T.id3 u_inv) (T.id3 u)) (T.id3 (T.id2 g)) :=
      HEq.trans (heq_of_eq (T.hcomp3_id u_inv u)) (id3_heq rfl rfl (heq_of_eq hu))
    have h3 : HEq (T.hcomp3 (T.hcomp3 (T.id3 u_inv) (T.id3 u)) θ₁)
        (T.hcomp3 (T.id3 (T.id2 g)) θ₁) :=
      hcomp3_heq rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq hu) (heq_of_eq hu) h2 HEq.rfl
    exact HEq.trans h1 (HEq.trans h3 (T.hcomp3_id2_left θ₁))
  have hR : HEq (T.hcomp3 (T.id3 u_inv) (T.hcomp3 (T.id3 u) θ₂)) θ₂ := by
    have h1 := HEq.symm (T.hcomp3_assoc (T.id3 u_inv) (T.id3 u) θ₂)
    have h2 : HEq (T.hcomp3 (T.id3 u_inv) (T.id3 u)) (T.id3 (T.id2 g)) :=
      HEq.trans (heq_of_eq (T.hcomp3_id u_inv u)) (id3_heq rfl rfl (heq_of_eq hu))
    have h3 : HEq (T.hcomp3 (T.hcomp3 (T.id3 u_inv) (T.id3 u)) θ₂)
        (T.hcomp3 (T.id3 (T.id2 g)) θ₂) :=
      hcomp3_heq rfl rfl rfl HEq.rfl HEq.rfl (heq_of_eq hu) (heq_of_eq hu) h2 HEq.rfl
    exact HEq.trans h1 (HEq.trans h3 (T.hcomp3_id2_left θ₂))
  have hmid : T.hcomp3 (T.id3 u_inv) (T.hcomp3 (T.id3 u) θ₁) =
      T.hcomp3 (T.id3 u_inv) (T.hcomp3 (T.id3 u) θ₂) := by rw [heq]
  exact eq_of_heq (HEq.trans (HEq.symm hL) (HEq.trans (heq_of_eq hmid) hR))

private theorem whiskerL3_id1_inj {T : TricategoryCore} {x y : T.Obj}
    {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂} {θ₁ θ₂ : T.Cell3 α β}
    (h : T.whiskerL3 (T.id1 y) θ₁ = T.whiskerL3 (T.id1 y) θ₂) : θ₁ = θ₂ := by
  have h1 : T.hcomp3 (T.id3 (T.l f₂)) (T.whiskerL3 (T.id1 y) θ₁) =
      T.hcomp3 (T.id3 (T.l f₂)) (T.whiskerL3 (T.id1 y) θ₂) := by rw [h]
  have h2 : HEq (T.hcomp3 θ₁ (T.id3 (T.l f₁))) (T.hcomp3 θ₂ (T.id3 (T.l f₁))) :=
    HEq.trans (HEq.symm (T.l_nat3 θ₁)) (HEq.trans (heq_of_eq h1) (T.l_nat3 θ₂))
  exact hcomp3_cancel_right_id3 (T.l_inv f₁) (T.l_inv_right f₁) (eq_of_heq h2)

private theorem whiskerR3_id1_inj {T : TricategoryCore} {x y : T.Obj}
    {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂} {θ₁ θ₂ : T.Cell3 α β}
    (h : T.whiskerR3 θ₁ (T.id1 x) = T.whiskerR3 θ₂ (T.id1 x)) : θ₁ = θ₂ := by
  have h1 : T.hcomp3 (T.id3 (T.r f₂)) (T.whiskerR3 θ₁ (T.id1 x)) =
      T.hcomp3 (T.id3 (T.r f₂)) (T.whiskerR3 θ₂ (T.id1 x)) := by rw [h]
  have h2 : HEq (T.hcomp3 θ₁ (T.id3 (T.r f₁))) (T.hcomp3 θ₂ (T.id3 (T.r f₁))) :=
    HEq.trans (HEq.symm (T.r_nat3 θ₁)) (HEq.trans (heq_of_eq h1) (T.r_nat3 θ₂))
  exact hcomp3_cancel_right_id3 (T.r_inv f₁) (T.r_inv_right f₁) (eq_of_heq h2)

/-! ## Part 3: Strict Trihomomorphism Automatic Preservation of `π, μ, λ, ρ` -/

private theorem strict_tri_map2_whiskerL {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} (α : T.Cell2 f₁ f₂) :
    HEq (F.map2 (T.whiskerL2 g α)) (T'.whiskerL2 (F.map1 g) (F.map2 α)) := by
  have hL : HEq (T'.comp2 (F.map2 (T.whiskerL2 g α)) (F.χ g f₁))
      (F.map2 (T.whiskerL2 g α)) :=
    comp2_id_right_heq (hF.map1_comp g f₁).symm
      (HEq.trans (hF.χ_id g f₁) (id2_heq (hF.map1_comp g f₁).symm))
  have hR : HEq (T'.comp2 (F.χ g f₂) (T'.whiskerL2 (F.map1 g) (F.map2 α)))
      (T'.whiskerL2 (F.map1 g) (F.map2 α)) :=
    comp2_id_left_heq (hF.map1_comp g f₂).symm (hF.χ_id g f₂)
  exact HEq.trans (HEq.symm hL) (HEq.trans (heq_of_eq (F.χ_natL g α)) hR)

private theorem strict_tri_map2_whiskerR {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} (β : T.Cell2 g₁ g₂) (f : T.Cell1 x y) :
    HEq (F.map2 (T.whiskerR2 β f)) (T'.whiskerR2 (F.map2 β) (F.map1 f)) := by
  have hL : HEq (T'.comp2 (F.map2 (T.whiskerR2 β f)) (F.χ g₁ f))
      (F.map2 (T.whiskerR2 β f)) :=
    comp2_id_right_heq (hF.map1_comp g₁ f).symm
      (HEq.trans (hF.χ_id g₁ f) (id2_heq (hF.map1_comp g₁ f).symm))
  have hR : HEq (T'.comp2 (F.χ g₂ f) (T'.whiskerR2 (F.map2 β) (F.map1 f)))
      (T'.whiskerR2 (F.map2 β) (F.map1 f)) :=
    comp2_id_left_heq (hF.map1_comp g₂ f).symm (hF.χ_id g₂ f)
  exact HEq.trans (HEq.symm hL) (HEq.trans (heq_of_eq (F.χ_natR β f)) hR)

private theorem strict_tri_map3_whiskerL {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    (g : T.Cell1 y z) {f₁ f₂ : T.Cell1 x y} {α β : T.Cell2 f₁ f₂} (θ : T.Cell3 α β) :
    HEq (F.map3 (T.whiskerL3 g θ)) (T'.whiskerL3 (F.map1 g) (F.map3 θ)) := by
  have hL : HEq (T'.hcomp3 (F.map3 (T.whiskerL3 g θ)) (T'.id3 (F.χ g f₁)))
      (F.map3 (T.whiskerL3 g θ)) :=
    hcomp3_id2_right_heq (F.map3 (T.whiskerL3 g θ)) (hF.map1_comp g f₁).symm
      (HEq.trans (hF.χ_id g f₁) (id2_heq (hF.map1_comp g f₁).symm))
  have hR : HEq (T'.hcomp3 (T'.id3 (F.χ g f₂)) (T'.whiskerL3 (F.map1 g) (F.map3 θ)))
      (T'.whiskerL3 (F.map1 g) (F.map3 θ)) :=
    hcomp3_id2_left_heq (T'.whiskerL3 (F.map1 g) (F.map3 θ))
      (hF.map1_comp g f₂).symm (hF.χ_id g f₂)
  exact HEq.trans (HEq.symm hL) (HEq.trans (F.χ_natL3 g θ) hR)

private theorem strict_tri_map3_whiskerR {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    {g₁ g₂ : T.Cell1 y z} {α β : T.Cell2 g₁ g₂} (θ : T.Cell3 α β) (f : T.Cell1 x y) :
    HEq (F.map3 (T.whiskerR3 θ f)) (T'.whiskerR3 (F.map3 θ) (F.map1 f)) := by
  have hL : HEq (T'.hcomp3 (F.map3 (T.whiskerR3 θ f)) (T'.id3 (F.χ g₁ f)))
      (F.map3 (T.whiskerR3 θ f)) :=
    hcomp3_id2_right_heq (F.map3 (T.whiskerR3 θ f)) (hF.map1_comp g₁ f).symm
      (HEq.trans (hF.χ_id g₁ f) (id2_heq (hF.map1_comp g₁ f).symm))
  have hR : HEq (T'.hcomp3 (T'.id3 (F.χ g₂ f)) (T'.whiskerR3 (F.map3 θ) (F.map1 f)))
      (T'.whiskerR3 (F.map3 θ) (F.map1 f)) :=
    hcomp3_id2_left_heq (T'.whiskerR3 (F.map3 θ) (F.map1 f))
      (hF.map1_comp g₂ f).symm (hF.χ_id g₂ f)
  exact HEq.trans (HEq.symm hL) (HEq.trans (F.χ_natR3 θ f) hR)

private theorem isId3_ω {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {w x y z : T.Obj}
    (h : T.Cell1 y z) (g : T.Cell1 x y) (f : T.Cell1 w x) :
    IsId3 (F.ω h g f) := by
  have hhg : F.map1 (T.comp1 h g) = T'.comp1 (F.map1 h) (F.map1 g) := hF.map1_comp h g
  have hgf : F.map1 (T.comp1 g f) = T'.comp1 (F.map1 g) (F.map1 f) := hF.map1_comp g f
  have hhgf : F.map1 (T.comp1 (T.comp1 h g) f) =
      T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f) :=
    (hF.map1_comp (T.comp1 h g) f).trans (congrArg (fun u => T'.comp1 u (F.map1 f)) hhg)
  have hh_gf : F.map1 (T.comp1 h (T.comp1 g f)) =
      T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f)) :=
    (hF.map1_comp h (T.comp1 g f)).trans (congrArg (T'.comp1 (F.map1 h)) hgf)
  have hsrc : HEq
      (T'.comp2 (F.map2 (T.a h g f))
        (T'.comp2 (F.χ (T.comp1 h g) f) (T'.whiskerR2 (F.χ h g) (F.map1 f))))
      (T'.a (F.map1 h) (F.map1 g) (F.map1 f)) := by
    have h1 : HEq (T'.whiskerR2 (F.χ h g) (F.map1 f))
        (T'.id2 (T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
      HEq.trans (whiskerR2_heq rfl hhg rfl (hF.χ_id h g)) (heq_of_eq (T'.whiskerR2_id _ _))
    have h2 : HEq (F.χ (T.comp1 h g) f)
        (T'.id2 (T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
      HEq.trans (hF.χ_id (T.comp1 h g) f)
        (id2_heq (congrArg (fun u => T'.comp1 u (F.map1 f)) hhg))
    have h3 : HEq (T'.comp2 (F.χ (T.comp1 h g) f) (T'.whiskerR2 (F.χ h g) (F.map1 f)))
        (T'.id2 (T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))) :=
      HEq.trans
        (comp2_heq rfl (congrArg (fun u => T'.comp1 u (F.map1 f)) hhg) hhgf h2 h1)
        (heq_of_eq (T'.comp2_id_left _))
    exact HEq.trans
      (comp2_heq rfl hhgf hh_gf (hF.map2_a h g f) h3)
      (heq_of_eq (T'.comp2_id_right _))
  have htgt : HEq
      (T'.comp2 (F.χ h (T.comp1 g f))
        (T'.comp2 (T'.whiskerL2 (F.map1 h) (F.χ g f)) (T'.a (F.map1 h) (F.map1 g) (F.map1 f))))
      (T'.a (F.map1 h) (F.map1 g) (F.map1 f)) := by
    have h1 : HEq (T'.whiskerL2 (F.map1 h) (F.χ g f))
        (T'.id2 (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f)))) :=
      HEq.trans (whiskerL2_heq rfl rfl hgf (hF.χ_id g f)) (heq_of_eq (T'.whiskerL2_id _ _))
    have h2 : HEq (F.χ h (T.comp1 g f))
        (T'.id2 (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f)))) :=
      HEq.trans (hF.χ_id h (T.comp1 g f)) (id2_heq (congrArg (T'.comp1 (F.map1 h)) hgf))
    have h3 : HEq
        (T'.comp2 (T'.whiskerL2 (F.map1 h) (F.χ g f)) (T'.a (F.map1 h) (F.map1 g) (F.map1 f)))
        (T'.a (F.map1 h) (F.map1 g) (F.map1 f)) :=
      HEq.trans (comp2_heq rfl rfl (congrArg (T'.comp1 (F.map1 h)) hgf) h1 HEq.rfl)
        (heq_of_eq (T'.comp2_id_left _))
    exact HEq.trans
      (comp2_heq rfl (congrArg (T'.comp1 (F.map1 h)) hgf) hh_gf h2 h3)
      (heq_of_eq (T'.comp2_id_left _))
  exact isId3_of_heq rfl hh_gf hsrc htgt (hF.ω_id h g f)

private theorem isId3_γ {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y : T.Obj} (f : T.Cell1 x y) :
    IsId3 (F.γ f) := by
  have hid : F.map1 (T.id1 y) = T'.id1 (F.obj y) := hF.map1_id y
  have h1f : F.map1 (T.comp1 (T.id1 y) f) = T'.comp1 (T'.id1 (F.obj y)) (F.map1 f) :=
    (hF.map1_comp (T.id1 y) f).trans (congrArg (fun u => T'.comp1 u (F.map1 f)) hid)
  have hsrc : HEq
      (T'.comp2 (F.map2 (T.l f))
        (T'.comp2 (F.χ (T.id1 y) f) (T'.whiskerR2 (F.ι y) (F.map1 f))))
      (T'.l (F.map1 f)) := by
    have h1 : HEq (T'.whiskerR2 (F.ι y) (F.map1 f))
        (T'.id2 (T'.comp1 (T'.id1 (F.obj y)) (F.map1 f))) :=
      HEq.trans (whiskerR2_heq rfl hid rfl (hF.ι_id y)) (heq_of_eq (T'.whiskerR2_id _ _))
    have h2 : HEq (F.χ (T.id1 y) f)
        (T'.id2 (T'.comp1 (T'.id1 (F.obj y)) (F.map1 f))) :=
      HEq.trans (hF.χ_id (T.id1 y) f)
        (id2_heq (congrArg (fun u => T'.comp1 u (F.map1 f)) hid))
    have h3 : HEq (T'.comp2 (F.χ (T.id1 y) f) (T'.whiskerR2 (F.ι y) (F.map1 f)))
        (T'.id2 (T'.comp1 (T'.id1 (F.obj y)) (F.map1 f))) :=
      HEq.trans (comp2_heq rfl (congrArg (fun u => T'.comp1 u (F.map1 f)) hid) h1f h2 h1)
        (heq_of_eq (T'.comp2_id_left _))
    exact HEq.trans (comp2_heq rfl h1f rfl (hF.map2_l f) h3) (heq_of_eq (T'.comp2_id_right _))
  exact isId3_of_heq rfl rfl hsrc HEq.rfl (hF.γ_id f)

private theorem isId3_δ {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y : T.Obj} (f : T.Cell1 x y) :
    IsId3 (F.δ f) := by
  have hid : F.map1 (T.id1 x) = T'.id1 (F.obj x) := hF.map1_id x
  have hf1 : F.map1 (T.comp1 f (T.id1 x)) = T'.comp1 (F.map1 f) (T'.id1 (F.obj x)) :=
    (hF.map1_comp f (T.id1 x)).trans (congrArg (T'.comp1 (F.map1 f)) hid)
  have hsrc : HEq
      (T'.comp2 (F.map2 (T.r f))
        (T'.comp2 (F.χ f (T.id1 x)) (T'.whiskerL2 (F.map1 f) (F.ι x))))
      (T'.r (F.map1 f)) := by
    have h1 : HEq (T'.whiskerL2 (F.map1 f) (F.ι x))
        (T'.id2 (T'.comp1 (F.map1 f) (T'.id1 (F.obj x)))) :=
      HEq.trans (whiskerL2_heq rfl rfl hid (hF.ι_id x)) (heq_of_eq (T'.whiskerL2_id _ _))
    have h2 : HEq (F.χ f (T.id1 x))
        (T'.id2 (T'.comp1 (F.map1 f) (T'.id1 (F.obj x)))) :=
      HEq.trans (hF.χ_id f (T.id1 x)) (id2_heq (congrArg (T'.comp1 (F.map1 f)) hid))
    have h3 : HEq (T'.comp2 (F.χ f (T.id1 x)) (T'.whiskerL2 (F.map1 f) (F.ι x)))
        (T'.id2 (T'.comp1 (F.map1 f) (T'.id1 (F.obj x)))) :=
      HEq.trans (comp2_heq rfl (congrArg (T'.comp1 (F.map1 f)) hid) hf1 h2 h1)
        (heq_of_eq (T'.comp2_id_left _))
    exact HEq.trans (comp2_heq rfl hf1 rfl (hF.map2_r f) h3) (heq_of_eq (T'.comp2_id_right _))
  exact isId3_of_heq rfl rfl hsrc HEq.rfl (hF.δ_id f)

private theorem strict_tri_preserves_pi {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {v w x y z : T.Obj}
    (k : T.Cell1 y z) (h : T.Cell1 x y) (g : T.Cell1 w x) (f : T.Cell1 v w) :
    HEq (F.map3 (T.π k h g f).hom)
      (T'.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom := by
  rcases F.pi_coh k h g f with ⟨hL12, hL23, hL3e, hR1s, hR12, hR23, hR34, hEq⟩
  have hkh : F.map1 (T.comp1 k h) = T'.comp1 (F.map1 k) (F.map1 h) := hF.map1_comp k h
  have hgf : F.map1 (T.comp1 g f) = T'.comp1 (F.map1 g) (F.map1 f) := hF.map1_comp g f
  have hkh_g : F.map1 (T.comp1 (T.comp1 k h) g) =
      T'.comp1 (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g) :=
    (hF.map1_comp (T.comp1 k h) g).trans (congrArg (fun u => T'.comp1 u (F.map1 g)) hkh)
  have hkh_g_f : F.map1 (T.comp1 (T.comp1 (T.comp1 k h) g) f) =
      T'.comp1 (T'.comp1 (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g)) (F.map1 f) :=
    (hF.map1_comp (T.comp1 (T.comp1 k h) g) f).trans
      (congrArg (fun u => T'.comp1 u (F.map1 f)) hkh_g)
  have hh_gf : F.map1 (T.comp1 h (T.comp1 g f)) =
      T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f)) :=
    (hF.map1_comp h (T.comp1 g f)).trans (congrArg (T'.comp1 (F.map1 h)) hgf)
  have hk_h_gf : F.map1 (T.comp1 k (T.comp1 h (T.comp1 g f))) =
      T'.comp1 (F.map1 k) (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f))) :=
    (hF.map1_comp k (T.comp1 h (T.comp1 g f))).trans (congrArg (T'.comp1 (F.map1 k)) hh_gf)
  -- pχ and qχ are HEq to id2
  have hpχ : HEq
      (T'.comp2 (F.χ (T.comp1 (T.comp1 k h) g) f)
        (T'.comp2 (T'.whiskerR2 (F.χ (T.comp1 k h) g) (F.map1 f))
          (T'.whiskerR2 (T'.whiskerR2 (F.χ k h) (F.map1 g)) (F.map1 f))))
      (T'.id2 (F.map1 (T.comp1 (T.comp1 (T.comp1 k h) g) f))) := by
    have w1 : HEq (T'.whiskerR2 (T'.whiskerR2 (F.χ k h) (F.map1 g)) (F.map1 f))
        (T'.id2 (T'.comp1 (T'.comp1 (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g)) (F.map1 f))) :=
      HEq.trans
        (whiskerR2_heq rfl (congrArg (fun u => T'.comp1 u (F.map1 g)) hkh) rfl
          (HEq.trans (whiskerR2_heq rfl hkh rfl (hF.χ_id k h)) (heq_of_eq (T'.whiskerR2_id _ _))))
        (heq_of_eq (T'.whiskerR2_id _ _))
    have w2 : HEq (T'.whiskerR2 (F.χ (T.comp1 k h) g) (F.map1 f))
        (T'.id2 (T'.comp1 (T'.comp1 (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g)) (F.map1 f))) :=
      HEq.trans
        (whiskerR2_heq (congrArg (fun u => T'.comp1 u (F.map1 g)) hkh) hkh_g rfl
          (HEq.trans (hF.χ_id (T.comp1 k h) g)
            (id2_heq (congrArg (fun u => T'.comp1 u (F.map1 g)) hkh))))
        (heq_of_eq (T'.whiskerR2_id _ _))
    have w3 : HEq (F.χ (T.comp1 (T.comp1 k h) g) f)
        (T'.id2 (T'.comp1 (T'.comp1 (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g)) (F.map1 f))) :=
      HEq.trans (hF.χ_id (T.comp1 (T.comp1 k h) g) f)
        (id2_heq (congrArg (fun u => T'.comp1 u (F.map1 f)) hkh_g))
    have w12 : HEq
        (T'.comp2 (T'.whiskerR2 (F.χ (T.comp1 k h) g) (F.map1 f))
          (T'.whiskerR2 (T'.whiskerR2 (F.χ k h) (F.map1 g)) (F.map1 f)))
        (T'.id2 (T'.comp1 (T'.comp1 (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g)) (F.map1 f))) :=
      HEq.trans
        (comp2_heq rfl
          (congrArg (fun u => T'.comp1 (T'.comp1 u (F.map1 g)) (F.map1 f)) hkh)
          (congrArg (fun u => T'.comp1 u (F.map1 f)) hkh_g) w2 w1)
        (heq_of_eq (T'.comp2_id_left _))
    exact HEq.trans
      (HEq.trans
        (comp2_heq rfl (congrArg (fun u => T'.comp1 u (F.map1 f)) hkh_g) hkh_g_f w3 w12)
        (heq_of_eq (T'.comp2_id_left _)))
      (id2_heq hkh_g_f.symm)
  have hqχ : HEq
      (T'.comp2 (F.χ k (T.comp1 h (T.comp1 g f)))
        (T'.comp2 (T'.whiskerL2 (F.map1 k) (F.χ h (T.comp1 g f)))
          (T'.whiskerL2 (F.map1 k) (T'.whiskerL2 (F.map1 h) (F.χ g f)))))
      (T'.id2 (T'.comp1 (F.map1 k) (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f))))) := by
    have w1 : HEq (T'.whiskerL2 (F.map1 k) (T'.whiskerL2 (F.map1 h) (F.χ g f)))
        (T'.id2 (T'.comp1 (F.map1 k) (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f))))) :=
      HEq.trans
        (whiskerL2_heq rfl rfl (congrArg (T'.comp1 (F.map1 h)) hgf)
          (HEq.trans (whiskerL2_heq rfl rfl hgf (hF.χ_id g f)) (heq_of_eq (T'.whiskerL2_id _ _))))
        (heq_of_eq (T'.whiskerL2_id _ _))
    have w2 : HEq (T'.whiskerL2 (F.map1 k) (F.χ h (T.comp1 g f)))
        (T'.id2 (T'.comp1 (F.map1 k) (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f))))) :=
      HEq.trans
        (whiskerL2_heq rfl (congrArg (T'.comp1 (F.map1 h)) hgf) hh_gf
          (HEq.trans (hF.χ_id h (T.comp1 g f))
            (id2_heq (congrArg (T'.comp1 (F.map1 h)) hgf))))
        (heq_of_eq (T'.whiskerL2_id _ _))
    have w3 : HEq (F.χ k (T.comp1 h (T.comp1 g f)))
        (T'.id2 (T'.comp1 (F.map1 k) (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f))))) :=
      HEq.trans (hF.χ_id k (T.comp1 h (T.comp1 g f)))
        (id2_heq (congrArg (T'.comp1 (F.map1 k)) hh_gf))
    have w12 : HEq
        (T'.comp2 (T'.whiskerL2 (F.map1 k) (F.χ h (T.comp1 g f)))
          (T'.whiskerL2 (F.map1 k) (T'.whiskerL2 (F.map1 h) (F.χ g f))))
        (T'.id2 (T'.comp1 (F.map1 k) (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (F.map1 f))))) :=
      HEq.trans
        (comp2_heq rfl
          (congrArg (T'.comp1 (F.map1 k)) (congrArg (T'.comp1 (F.map1 h)) hgf))
          (congrArg (T'.comp1 (F.map1 k)) hh_gf) w2 w1)
        (heq_of_eq (T'.comp2_id_left _))
    exact HEq.trans
      (comp2_heq rfl (congrArg (T'.comp1 (F.map1 k)) hh_gf) hk_h_gf w3 w12)
      (heq_of_eq (T'.comp2_id_left _))
  -- Reduce LHS to F.map3 (T.π k h g f).hom
  have hlhs1 := hcomp3_id2_right_heq (F.map3 (T.π k h g f).hom) hkh_g_f.symm hpχ
  have hlhs2 : IsId3 (T'.reidx3 hL12 rfl
      (T'.hcomp3 (T'.id3 (F.map2 (T.a k h (T.comp1 g f))))
        (T'.hcomp3 (F.ω (T.comp1 k h) g f)
          (T'.id3 (T'.whiskerR2 (T'.whiskerR2 (F.χ k h) (F.map1 g)) (F.map1 f)))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _) (isId3_hcomp3 (isId3_ω F hF _ _ _) (isId3_id3 _)))
  have hlhs3 : IsId3 (T'.reidx3 hL23 hL3e
      (T'.hcomp3 (F.ω k h (T.comp1 g f))
        (T'.id3 (T'.comp2 (T'.whiskerL2 (T'.comp1 (F.map1 k) (F.map1 h)) (F.χ g f))
          (T'.a (T'.comp1 (F.map1 k) (F.map1 h)) (F.map1 g) (F.map1 f)))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_ω F hF _ _ _) (isId3_id3 _))
  have hLHS : HEq _ (F.map3 (T.π k h g f).hom) :=
    HEq.trans (vcomp3_isId3_left hlhs3 _) (HEq.trans (vcomp3_isId3_left hlhs2 _) hlhs1)
  -- Reduce RHS to (T'.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom
  have hrhs1 : IsId3 (T'.reidx3 hR1s rfl
      (T'.hcomp3 (T'.id3 (T'.comp2 (F.map2 (T.whiskerL2 k (T.a h g f)))
          (F.map2 (T.a k (T.comp1 h g) f))))
        (T'.hcomp3 (T'.id3 (F.χ (T.comp1 k (T.comp1 h g)) f))
          (T'.whiskerR3 (F.ω k h g) (F.map1 f))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _)
      (isId3_hcomp3 (isId3_id3 _) (isId3_whiskerR3 (isId3_ω F hF _ _ _) _)))
  have hrhs2 : IsId3 (T'.reidx3 hR12 rfl
      (T'.hcomp3 (T'.id3 (F.map2 (T.whiskerL2 k (T.a h g f))))
        (T'.hcomp3 (F.ω k (T.comp1 h g) f)
          (T'.id3 (T'.comp2 (T'.whiskerR2 (T'.whiskerL2 (F.map1 k) (F.χ h g)) (F.map1 f))
            (T'.whiskerR2 (T'.a (F.map1 k) (F.map1 h) (F.map1 g)) (F.map1 f))))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _) (isId3_hcomp3 (isId3_ω F hF _ _ _) (isId3_id3 _)))
  have hrhs3 : IsId3 (T'.reidx3 hR23 rfl
      (T'.hcomp3 (T'.id3 (F.χ k (T.comp1 h (T.comp1 g f))))
        (T'.hcomp3 (T'.whiskerL3 (F.map1 k) (F.ω h g f))
          (T'.id3 (T'.comp2 (T'.a (F.map1 k) (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
            (T'.whiskerR2 (T'.a (F.map1 k) (F.map1 h) (F.map1 g)) (F.map1 f))))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _)
      (isId3_hcomp3 (isId3_whiskerL3 _ (isId3_ω F hF _ _ _)) (isId3_id3 _)))
  have hrhs123 : IsId3
      (T'.vcomp3 (T'.reidx3 hR23 rfl
        (T'.hcomp3 (T'.id3 (F.χ k (T.comp1 h (T.comp1 g f))))
          (T'.hcomp3 (T'.whiskerL3 (F.map1 k) (F.ω h g f))
            (T'.id3 (T'.comp2 (T'.a (F.map1 k) (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
              (T'.whiskerR2 (T'.a (F.map1 k) (F.map1 h) (F.map1 g)) (F.map1 f)))))))
        (T'.vcomp3 (T'.reidx3 hR12 rfl
          (T'.hcomp3 (T'.id3 (F.map2 (T.whiskerL2 k (T.a h g f))))
            (T'.hcomp3 (F.ω k (T.comp1 h g) f)
              (T'.id3 (T'.comp2 (T'.whiskerR2 (T'.whiskerL2 (F.map1 k) (F.χ h g)) (F.map1 f))
                (T'.whiskerR2 (T'.a (F.map1 k) (F.map1 h) (F.map1 g)) (F.map1 f)))))))
          (T'.reidx3 hR1s rfl
            (T'.hcomp3 (T'.id3 (T'.comp2 (F.map2 (T.whiskerL2 k (T.a h g f)))
                (F.map2 (T.a k (T.comp1 h g) f))))
              (T'.hcomp3 (T'.id3 (F.χ (T.comp1 k (T.comp1 h g)) f))
                (T'.whiskerR3 (F.ω k h g) (F.map1 f))))))) := by
    exact isId3_vcomp3 hrhs3 (isId3_vcomp3 hrhs2 hrhs1)
  have hrhs4 := hcomp3_id2_left_heq (T'.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom
    hk_h_gf.symm hqχ
  have hRHS : HEq
      (T'.vcomp3
        (T'.reidx3 hR34 rfl
          (T'.hcomp3 (T'.id3 (T'.comp2 (F.χ k (T.comp1 h (T.comp1 g f)))
              (T'.comp2 (T'.whiskerL2 (F.map1 k) (F.χ h (T.comp1 g f)))
                (T'.whiskerL2 (F.map1 k) (T'.whiskerL2 (F.map1 h) (F.χ g f))))))
            (T'.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom))
        (T'.vcomp3 (T'.reidx3 hR23 rfl
          (T'.hcomp3 (T'.id3 (F.χ k (T.comp1 h (T.comp1 g f))))
            (T'.hcomp3 (T'.whiskerL3 (F.map1 k) (F.ω h g f))
              (T'.id3 (T'.comp2 (T'.a (F.map1 k) (T'.comp1 (F.map1 h) (F.map1 g)) (F.map1 f))
                (T'.whiskerR2 (T'.a (F.map1 k) (F.map1 h) (F.map1 g)) (F.map1 f)))))))
          (T'.vcomp3 (T'.reidx3 hR12 rfl
            (T'.hcomp3 (T'.id3 (F.map2 (T.whiskerL2 k (T.a h g f))))
              (T'.hcomp3 (F.ω k (T.comp1 h g) f)
                (T'.id3 (T'.comp2 (T'.whiskerR2 (T'.whiskerL2 (F.map1 k) (F.χ h g)) (F.map1 f))
                  (T'.whiskerR2 (T'.a (F.map1 k) (F.map1 h) (F.map1 g)) (F.map1 f)))))))
            (T'.reidx3 hR1s rfl
              (T'.hcomp3 (T'.id3 (T'.comp2 (F.map2 (T.whiskerL2 k (T.a h g f)))
                  (F.map2 (T.a k (T.comp1 h g) f))))
                (T'.hcomp3 (T'.id3 (F.χ (T.comp1 k (T.comp1 h g)) f))
                  (T'.whiskerR3 (F.ω k h g) (F.map1 f))))))))
      (T'.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom :=
    HEq.trans (vcomp3_isId3_right _ hrhs123) (HEq.trans (reidx3_heq hR34 rfl _) hrhs4)
  exact HEq.trans (HEq.symm hLHS) (HEq.trans (heq_of_eq hEq) hRHS)

private theorem strict_tri_preserves_mu {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    HEq (F.map3 (T.mu g f).hom) (T'.mu (F.map1 g) (F.map1 f)).hom := by
  rcases F.mu_coh g f with ⟨hL12, hL23, hR1s, hEq⟩
  have hid : F.map1 (T.id1 y) = T'.id1 (F.obj y) := hF.map1_id y
  have hg1 : F.map1 (T.comp1 g (T.id1 y)) = T'.comp1 (F.map1 g) (T'.id1 (F.obj y)) :=
    (hF.map1_comp g (T.id1 y)).trans (congrArg (T'.comp1 (F.map1 g)) hid)
  have hg1_f : F.map1 (T.comp1 (T.comp1 g (T.id1 y)) f) =
      T'.comp1 (T'.comp1 (F.map1 g) (T'.id1 (F.obj y))) (F.map1 f) :=
    (hF.map1_comp (T.comp1 g (T.id1 y)) f).trans (congrArg (fun u => T'.comp1 u (F.map1 f)) hg1)
  have hpμ : HEq
      (T'.comp2 (F.χ (T.comp1 g (T.id1 y)) f)
        (T'.whiskerR2 (T'.comp2 (F.χ g (T.id1 y)) (T'.whiskerL2 (F.map1 g) (F.ι y))) (F.map1 f)))
      (T'.id2 (F.map1 (T.comp1 (T.comp1 g (T.id1 y)) f))) := by
    have w1 : HEq (T'.whiskerL2 (F.map1 g) (F.ι y))
        (T'.id2 (T'.comp1 (F.map1 g) (T'.id1 (F.obj y)))) :=
      HEq.trans (whiskerL2_heq rfl rfl hid (hF.ι_id y)) (heq_of_eq (T'.whiskerL2_id _ _))
    have w2 : HEq (F.χ g (T.id1 y))
        (T'.id2 (T'.comp1 (F.map1 g) (T'.id1 (F.obj y)))) :=
      HEq.trans (hF.χ_id g (T.id1 y)) (id2_heq (congrArg (T'.comp1 (F.map1 g)) hid))
    have w12 : HEq (T'.comp2 (F.χ g (T.id1 y)) (T'.whiskerL2 (F.map1 g) (F.ι y)))
        (T'.id2 (T'.comp1 (F.map1 g) (T'.id1 (F.obj y)))) :=
      HEq.trans (comp2_heq rfl (congrArg (T'.comp1 (F.map1 g)) hid) hg1 w2 w1)
        (heq_of_eq (T'.comp2_id_left _))
    have w3 : HEq
        (T'.whiskerR2 (T'.comp2 (F.χ g (T.id1 y)) (T'.whiskerL2 (F.map1 g) (F.ι y))) (F.map1 f))
        (T'.id2 (T'.comp1 (T'.comp1 (F.map1 g) (T'.id1 (F.obj y))) (F.map1 f))) :=
      HEq.trans (whiskerR2_heq rfl hg1 rfl w12) (heq_of_eq (T'.whiskerR2_id _ _))
    have w4 : HEq (F.χ (T.comp1 g (T.id1 y)) f)
        (T'.id2 (T'.comp1 (T'.comp1 (F.map1 g) (T'.id1 (F.obj y))) (F.map1 f))) :=
      HEq.trans (hF.χ_id (T.comp1 g (T.id1 y)) f)
        (id2_heq (congrArg (fun u => T'.comp1 u (F.map1 f)) hg1))
    exact HEq.trans
      (HEq.trans
        (comp2_heq rfl (congrArg (fun u => T'.comp1 u (F.map1 f)) hg1) hg1_f w4 w3)
        (heq_of_eq (T'.comp2_id_left _)))
      (id2_heq hg1_f.symm)
  have hlhs1 := hcomp3_id2_right_heq (F.map3 (T.mu g f).hom) hg1_f.symm hpμ
  have hlhs2 : IsId3 (T'.reidx3 hL12 rfl
      (T'.hcomp3 (T'.id3 (F.map2 (T.whiskerL2 g (T.l f))))
        (T'.hcomp3 (F.ω g (T.id1 y) f)
          (T'.id3 (T'.whiskerR2 (T'.whiskerL2 (F.map1 g) (F.ι y)) (F.map1 f)))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _) (isId3_hcomp3 (isId3_ω F hF _ _ _) (isId3_id3 _)))
  have hlhs3 : IsId3 (T'.reidx3 hL23 rfl
      (T'.hcomp3 (T'.id3 (F.χ g f))
        (T'.hcomp3 (T'.whiskerL3 (F.map1 g) (F.γ f))
          (T'.id3 (T'.a (F.map1 g) (T'.id1 (F.obj y)) (F.map1 f)))))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _)
      (isId3_hcomp3 (isId3_whiskerL3 _ (isId3_γ F hF _)) (isId3_id3 _)))
  have hLHS : HEq _ (F.map3 (T.mu g f).hom) :=
    HEq.trans (vcomp3_isId3_left hlhs3 _) (HEq.trans (vcomp3_isId3_left hlhs2 _) hlhs1)
  have hrhs1 : IsId3 (T'.reidx3 hR1s rfl
      (T'.hcomp3 (T'.id3 (F.χ g f)) (T'.whiskerR3 (F.δ g) (F.map1 f)))) :=
    isId3_reidx3 _ _ (isId3_hcomp3 (isId3_id3 _) (isId3_whiskerR3 (isId3_δ F hF _) _))
  have hrhs2 := hcomp3_id2_left_heq (T'.mu (F.map1 g) (F.map1 f)).hom
    (hF.map1_comp g f).symm (hF.χ_id g f)
  have hRHS : HEq _ (T'.mu (F.map1 g) (F.map1 f)).hom :=
    HEq.trans (vcomp3_isId3_right _ hrhs1) hrhs2
  exact HEq.trans (HEq.symm hLHS) (HEq.trans (heq_of_eq hEq) hRHS)

private theorem map3_reidx3_heq {T T' : Tricategory} (F : Trihomomorphism T T')
    {x y : T.Obj} {f g : T.Cell1 x y} {α₁ α₂ β₁ β₂ : T.Cell2 f g}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (θ : T.Cell3 α₁ β₁) :
    HEq (F.map3 (T.reidx3 hα hβ θ)) (F.map3 θ) := by
  cases hα; cases hβ; rfl

private theorem strict_tri_preserves_lam {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    (g : T.Cell1 y z) (f : T.Cell1 x y) :
    HEq (F.map3 (T.lam g f).hom) (T'.lam (F.map1 g) (F.map1 f)).hom := by
  -- Transport F.map3 (T.lam g f).hom to T'.Cell3 (T'.lamLHS (F.map1 g) (F.map1 f)) (T'.lamRHS ...)
  have hidz : F.map1 (T.id1 z) = T'.id1 (F.obj z) := hF.map1_id z
  have hgf : F.map1 (T.comp1 g f) = T'.comp1 (F.map1 g) (F.map1 f) := hF.map1_comp g f
  have h1g : F.map1 (T.comp1 (T.id1 z) g) = T'.comp1 (T'.id1 (F.obj z)) (F.map1 g) :=
    (hF.map1_comp (T.id1 z) g).trans (congrArg (fun u => T'.comp1 u (F.map1 g)) hidz)
  have h1g_f : F.map1 (T.comp1 (T.comp1 (T.id1 z) g) f) =
      T'.comp1 (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f) :=
    (hF.map1_comp (T.comp1 (T.id1 z) g) f).trans (congrArg (fun u => T'.comp1 u (F.map1 f)) h1g)
  have hlamLHS : HEq (F.map2 (T.lamLHS g f)) (T'.lamLHS (F.map1 g) (F.map1 f)) :=
    HEq.trans (strict_tri_map2_whiskerR F hF (T.l g) f)
      (whiskerR2_heq h1g rfl rfl (hF.map2_l g))
  have hlamRHS : HEq (F.map2 (T.lamRHS g f)) (T'.lamRHS (F.map1 g) (F.map1 f)) := by
    change HEq (F.map2 (T.comp2 (T.l (T.comp1 g f)) (T.a (T.id1 z) g f)))
      (T'.comp2 (T'.l (T'.comp1 (F.map1 g) (F.map1 f))) (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)))
    rw [F.map2_comp]
    have hl : HEq (F.map2 (T.l (T.comp1 g f))) (T'.l (T'.comp1 (F.map1 g) (F.map1 f))) :=
      HEq.trans (hF.map2_l (T.comp1 g f)) (by rw [hgf])
    have ha : HEq (F.map2 (T.a (T.id1 z) g f)) (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)) :=
      HEq.trans (hF.map2_a (T.id1 z) g f) (by rw [hidz])
    exact comp2_heq h1g_f
      ((hF.map1_comp (T.id1 z) (T.comp1 g f)).trans (congr_comp1 hidz hgf))
      hgf hl ha
  rcases transport_cell3 h1g_f hgf hlamLHS hlamRHS (F.map3 (T.lam g f).hom) with ⟨θ_F, hθ_F⟩
  -- Compare T.ta2 (T.id1 z) g f mapped by F with T'.ta2 (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)
  rcases T.ta2 (T.id1 z) g f with ⟨h1, h2, h3, hta2⟩
  rcases T'.ta2 (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f) with ⟨h1', h2', h3', hta2'⟩
  -- Abbreviations for 1-cell equalities in ta2 (id1 z) g f
  have h1_1 : F.map1 (T.comp1 (T.id1 z) (T.id1 z)) =
      T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) :=
    (hF.map1_comp (T.id1 z) (T.id1 z)).trans (congr_comp1 hidz hidz)
  have h11_g : F.map1 (T.comp1 (T.comp1 (T.id1 z) (T.id1 z)) g) =
      T'.comp1 (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (F.map1 g) :=
    (hF.map1_comp (T.comp1 (T.id1 z) (T.id1 z)) g).trans
      (congrArg (fun u => T'.comp1 u (F.map1 g)) h1_1)
  have h11g_f : F.map1 (T.comp1 (T.comp1 (T.comp1 (T.id1 z) (T.id1 z)) g) f) =
      T'.comp1 (T'.comp1 (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (F.map1 g)) (F.map1 f) :=
    (hF.map1_comp (T.comp1 (T.comp1 (T.id1 z) (T.id1 z)) g) f).trans
      (congrArg (fun u => T'.comp1 u (F.map1 f)) h11_g)
  have h1_1g : F.map1 (T.comp1 (T.id1 z) (T.comp1 (T.id1 z) g)) =
      T'.comp1 (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) :=
    (hF.map1_comp (T.id1 z) (T.comp1 (T.id1 z) g)).trans (congr_comp1 hidz h1g)
  have h1_1g_f : F.map1 (T.comp1 (T.comp1 (T.id1 z) (T.comp1 (T.id1 z) g)) f) =
      T'.comp1 (T'.comp1 (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g))) (F.map1 f) :=
    (hF.map1_comp (T.comp1 (T.id1 z) (T.comp1 (T.id1 z) g)) f).trans
      (congrArg (fun u => T'.comp1 u (F.map1 f)) h1_1g)
  have h1_1gf : F.map1 (T.comp1 (T.id1 z) (T.comp1 (T.comp1 (T.id1 z) g) f)) =
      T'.comp1 (T'.id1 (F.obj z)) (T'.comp1 (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)) :=
    (hF.map1_comp (T.id1 z) (T.comp1 (T.comp1 (T.id1 z) g) f)).trans
      (congr_comp1 hidz h1g_f)
  have h1_gf : F.map1 (T.comp1 (T.id1 z) (T.comp1 g f)) =
      T'.comp1 (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f)) :=
    (hF.map1_comp (T.id1 z) (T.comp1 g f)).trans (congr_comp1 hidz hgf)
  have h1_1_gf : F.map1 (T.comp1 (T.id1 z) (T.comp1 (T.id1 z) (T.comp1 g f))) =
      T'.comp1 (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))) :=
    (hF.map1_comp (T.id1 z) (T.comp1 (T.id1 z) (T.comp1 g f))).trans
      (congr_comp1 hidz h1_gf)
  have h11_gf : F.map1 (T.comp1 (T.comp1 (T.id1 z) (T.id1 z)) (T.comp1 g f)) =
      T'.comp1 (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (T'.comp1 (F.map1 g) (F.map1 f)) :=
    (hF.map1_comp (T.comp1 (T.id1 z) (T.id1 z)) (T.comp1 g f)).trans
      (congr_comp1 h1_1 hgf)
  -- Show F.map3 of each piece of T.ta2 is HEq to the corresponding piece in T'.ta2 (with θ_F in pA2)
  have hmu1g : HEq (F.map3 (T.mu (T.id1 z) g).hom) (T'.mu (T'.id1 (F.obj z)) (F.map1 g)).hom :=
    HEq.trans (strict_tri_preserves_mu F hF (T.id1 z) g) (by rw [hidz])
  have hmu1g_src : HEq (F.map2 (T.muLHS (T.id1 z) g)) (T'.muLHS (T'.id1 (F.obj z)) (F.map1 g)) :=
    HEq.trans (strict_tri_map2_whiskerR F hF (T.r (T.id1 z)) g)
      (whiskerR2_heq h1_1 hidz rfl (HEq.trans (hF.map2_r (T.id1 z)) (by rw [hidz])))
  have hmu1g_tgt : HEq (F.map2 (T.muRHS (T.id1 z) g)) (T'.muRHS (T'.id1 (F.obj z)) (F.map1 g)) := by
    change HEq (F.map2 (T.comp2 (T.whiskerL2 (T.id1 z) (T.l g)) (T.a (T.id1 z) (T.id1 z) g)))
      (T'.comp2 (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (F.map1 g))) (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)))
    rw [F.map2_comp]
    exact comp2_heq h11_g h1_1g h1g
      (HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.l g))
        (whiskerL2_heq hidz h1g rfl (hF.map2_l g)))
      (HEq.trans (hF.map2_a (T.id1 z) (T.id1 z) g) (by rw [hidz]))
  have hpA1 : HEq (F.map3 (T.hcomp3 (T.id3 (T.a (T.id1 z) g f)) (T.whiskerR3 (T.mu (T.id1 z) g).hom f)))
      (T'.hcomp3 (T'.id3 (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)))
        (T'.whiskerR3 (T'.mu (T'.id1 (F.obj z)) (F.map1 g)).hom (F.map1 f))) := by
    have ha : HEq (F.map2 (T.a (T.id1 z) g f)) (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)) :=
      HEq.trans (hF.map2_a (T.id1 z) g f) (by rw [hidz])
    have hw : HEq (F.map3 (T.whiskerR3 (T.mu (T.id1 z) g).hom f))
        (T'.whiskerR3 (T'.mu (T'.id1 (F.obj z)) (F.map1 g)).hom (F.map1 f)) :=
      HEq.trans (strict_tri_map3_whiskerR F hF (T.mu (T.id1 z) g).hom f)
        (whiskerR3_heq h11_g h1g rfl hmu1g_src hmu1g_tgt hmu1g)
    have hws : HEq (F.map2 (T.whiskerR2 (T.muLHS (T.id1 z) g) f))
        (T'.whiskerR2 (T'.muLHS (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)) :=
      HEq.trans (strict_tri_map2_whiskerR F hF (T.muLHS (T.id1 z) g) f)
        (whiskerR2_heq h11_g h1g rfl hmu1g_src)
    have hwt : HEq (F.map2 (T.whiskerR2 (T.muRHS (T.id1 z) g) f))
        (T'.whiskerR2 (T'.muRHS (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)) :=
      HEq.trans (strict_tri_map2_whiskerR F hF (T.muRHS (T.id1 z) g) f)
        (whiskerR2_heq h11_g h1g rfl hmu1g_tgt)
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq h11g_f h1g_f h1_gf hws hwt ha ha
        (by rw [F.map3_id]; exact id3_heq h1g_f h1_gf ha) hw)
  have hu : HEq
      (F.map2 (T.comp2 (T.a (T.id1 z) (T.comp1 (T.id1 z) g) f)
        (T.whiskerR2 (T.a (T.id1 z) (T.id1 z) g) f)))
      (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
        (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))) := by
    rw [F.map2_comp]
    exact comp2_heq h11g_f h1_1g_f h1_1gf
      (HEq.trans (hF.map2_a (T.id1 z) (T.comp1 (T.id1 z) g) f) (by rw [hidz, h1g]))
      (HEq.trans (strict_tri_map2_whiskerR F hF (T.a (T.id1 z) (T.id1 z) g) f)
        (whiskerR2_heq h11_g h1_1g rfl (HEq.trans (hF.map2_a (T.id1 z) (T.id1 z) g) (by rw [hidz]))))
  have hpA2 : HEq
      (F.map3 (T.hcomp3 (T.whiskerL3 (T.id1 z) (T.lam g f).hom)
        (T.id3 (T.comp2 (T.a (T.id1 z) (T.comp1 (T.id1 z) g) f)
          (T.whiskerR2 (T.a (T.id1 z) (T.id1 z) g) f)))))
      (T'.hcomp3 (T'.whiskerL3 (T'.id1 (F.obj z)) θ_F)
        (T'.id3 (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
          (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))))) := by
    have hwl : HEq (F.map3 (T.whiskerL3 (T.id1 z) (T.lam g f).hom))
        (T'.whiskerL3 (T'.id1 (F.obj z)) θ_F) :=
      HEq.trans (strict_tri_map3_whiskerL F hF (T.id1 z) (T.lam g f).hom)
        (whiskerL3_heq hidz h1g_f hgf hlamLHS hlamRHS (HEq.symm hθ_F))
    have hwls : HEq (F.map2 (T.whiskerL2 (T.id1 z) (T.lamLHS g f)))
        (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.lamLHS (F.map1 g) (F.map1 f))) :=
      HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.lamLHS g f))
        (whiskerL2_heq hidz h1g_f hgf hlamLHS)
    have hwlt : HEq (F.map2 (T.whiskerL2 (T.id1 z) (T.lamRHS g f)))
        (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.lamRHS (F.map1 g) (F.map1 f))) :=
      HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.lamRHS g f))
        (whiskerL2_heq hidz h1g_f hgf hlamRHS)
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq h11g_f h1_1gf h1_gf hu hu hwls hwlt hwl
        (by rw [F.map3_id]; exact id3_heq h11g_f h1_1gf hu))
  have hpA3 : HEq
      (F.map3 (T.hcomp3 (T.id3 (T.whiskerL2 (T.id1 z) (T.l (T.comp1 g f))))
        (T.π (T.id1 z) (T.id1 z) g f).hom))
      (T'.hcomp3 (T'.id3 (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (T'.comp1 (F.map1 g) (F.map1 f)))))
        (T'.π (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)).hom) := by
    have hπ : HEq (F.map3 (T.π (T.id1 z) (T.id1 z) g f).hom)
        (T'.π (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)).hom :=
      HEq.trans (strict_tri_preserves_pi F hF (T.id1 z) (T.id1 z) g f) (by rw [hidz])
    have hπs : HEq (F.map2 (T.pentLHS (T.id1 z) (T.id1 z) g f))
        (T'.pentLHS (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)) := by
      change HEq
        (F.map2 (T.comp2 (T.whiskerL2 (T.id1 z) (T.a (T.id1 z) g f))
          (T.comp2 (T.a (T.id1 z) (T.comp1 (T.id1 z) g) f)
            (T.whiskerR2 (T.a (T.id1 z) (T.id1 z) g) f)))) _
      rw [F.map2_comp]
      exact comp2_heq h11g_f h1_1gf h1_1_gf
        (HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.a (T.id1 z) g f))
          (whiskerL2_heq hidz h1g_f h1_gf (HEq.trans (hF.map2_a (T.id1 z) g f) (by rw [hidz]))))
        hu
    have hπt : HEq (F.map2 (T.pentRHS (T.id1 z) (T.id1 z) g f))
        (T'.pentRHS (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)) := by
      change HEq
        (F.map2 (T.comp2 (T.a (T.id1 z) (T.id1 z) (T.comp1 g f))
          (T.a (T.comp1 (T.id1 z) (T.id1 z)) g f))) _
      rw [F.map2_comp]
      exact comp2_heq h11g_f h11_gf h1_1_gf
        (HEq.trans (hF.map2_a (T.id1 z) (T.id1 z) (T.comp1 g f)) (by rw [hidz, hgf]))
        (HEq.trans (hF.map2_a (T.comp1 (T.id1 z) (T.id1 z)) g f) (by rw [h1_1]))
    have hwl : HEq (F.map2 (T.whiskerL2 (T.id1 z) (T.l (T.comp1 g f))))
        (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (T'.comp1 (F.map1 g) (F.map1 f)))) :=
      HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.l (T.comp1 g f)))
        (whiskerL2_heq hidz h1_gf hgf (HEq.trans (hF.map2_l (T.comp1 g f)) (by rw [hgf])))
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq h11g_f h1_1_gf h1_gf hπs hπt hwl hwl
        (by rw [F.map3_id]; exact id3_heq h1_1_gf h1_gf hwl) hπ)
  have hpB : HEq
      (F.map3 (T.hcomp3 (T.mu (T.id1 z) (T.comp1 g f)).hom
        (T.id3 (T.a (T.comp1 (T.id1 z) (T.id1 z)) g f))))
      (T'.hcomp3 (T'.mu (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))).hom
        (T'.id3 (T'.a (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (F.map1 g) (F.map1 f)))) := by
    have hmu : HEq (F.map3 (T.mu (T.id1 z) (T.comp1 g f)).hom)
        (T'.mu (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))).hom :=
      HEq.trans (strict_tri_preserves_mu F hF (T.id1 z) (T.comp1 g f)) (by rw [hidz, hgf])
    have hmus : HEq (F.map2 (T.muLHS (T.id1 z) (T.comp1 g f)))
        (T'.muLHS (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))) :=
      HEq.trans (strict_tri_map2_whiskerR F hF (T.r (T.id1 z)) (T.comp1 g f))
        (whiskerR2_heq h1_1 hidz hgf (HEq.trans (hF.map2_r (T.id1 z)) (by rw [hidz])))
    have hmut : HEq (F.map2 (T.muRHS (T.id1 z) (T.comp1 g f)))
        (T'.muRHS (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))) := by
      change HEq
        (F.map2 (T.comp2 (T.whiskerL2 (T.id1 z) (T.l (T.comp1 g f)))
          (T.a (T.id1 z) (T.id1 z) (T.comp1 g f)))) _
      rw [F.map2_comp]
      exact comp2_heq h11_gf h1_1_gf h1_gf
        (HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.l (T.comp1 g f)))
          (whiskerL2_heq hidz h1_gf hgf (HEq.trans (hF.map2_l (T.comp1 g f)) (by rw [hgf]))))
        (HEq.trans (hF.map2_a (T.id1 z) (T.id1 z) (T.comp1 g f)) (by rw [hidz, hgf]))
    have ha : HEq (F.map2 (T.a (T.comp1 (T.id1 z) (T.id1 z)) g f))
        (T'.a (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (F.map1 g) (F.map1 f)) :=
      HEq.trans (hF.map2_a (T.comp1 (T.id1 z) (T.id1 z)) g f) (by rw [h1_1])
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq h11g_f h11_gf h1_gf ha ha hmus hmut hmu
        (by rw [F.map3_id]; exact id3_heq h11g_f h11_gf ha))
  -- Combine F.map3 hta2 with hta2' to get an ordinary Eq in T'
  have hmap_hta2 := congrArg F.map3 hta2
  rw [F.map3_vcomp, F.map3_vcomp] at hmap_hta2
  have hboundary_s : HEq
      (F.map2 (T.comp2 (T.a (T.id1 z) g f) (T.whiskerR2 (T.muLHS (T.id1 z) g) f)))
      (T'.comp2 (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f))
        (T'.whiskerR2 (T'.muLHS (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))) := by
    rw [F.map2_comp]
    exact comp2_heq h11g_f h1g_f h1_gf
      (HEq.trans (hF.map2_a (T.id1 z) g f) (by rw [hidz]))
      (HEq.trans (strict_tri_map2_whiskerR F hF (T.muLHS (T.id1 z) g) f)
        (whiskerR2_heq h11_g h1g rfl hmu1g_src))
  have hboundary_m1 : HEq
      (F.map2 (T.comp2 (T.a (T.id1 z) g f) (T.whiskerR2 (T.muRHS (T.id1 z) g) f)))
      (T'.comp2 (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f))
        (T'.whiskerR2 (T'.muRHS (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))) := by
    rw [F.map2_comp]
    exact comp2_heq h11g_f h1g_f h1_gf
      (HEq.trans (hF.map2_a (T.id1 z) g f) (by rw [hidz]))
      (HEq.trans (strict_tri_map2_whiskerR F hF (T.muRHS (T.id1 z) g) f)
        (whiskerR2_heq h11_g h1g rfl hmu1g_tgt))
  have hboundary_m2 : HEq
      (F.map2 (T.comp2 (T.whiskerL2 (T.id1 z) (T.lamRHS g f))
        (T.comp2 (T.a (T.id1 z) (T.comp1 (T.id1 z) g) f)
          (T.whiskerR2 (T.a (T.id1 z) (T.id1 z) g) f))))
      (T'.comp2 (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.lamRHS (F.map1 g) (F.map1 f)))
        (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
          (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)))) := by
    rw [F.map2_comp]
    exact comp2_heq h11g_f h1_1gf h1_gf
      (HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.lamRHS g f))
        (whiskerL2_heq hidz h1g_f hgf hlamRHS)) hu
  have hboundary_e : HEq
      (F.map2 (T.comp2 (T.muRHS (T.id1 z) (T.comp1 g f))
        (T.a (T.comp1 (T.id1 z) (T.id1 z)) g f)))
      (T'.comp2 (T'.muRHS (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f)))
        (T'.a (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (F.map1 g) (F.map1 f))) := by
    rw [F.map2_comp]
    have hmut : HEq (F.map2 (T.muRHS (T.id1 z) (T.comp1 g f)))
        (T'.muRHS (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))) := by
      change HEq
        (F.map2 (T.comp2 (T.whiskerL2 (T.id1 z) (T.l (T.comp1 g f)))
          (T.a (T.id1 z) (T.id1 z) (T.comp1 g f)))) _
      rw [F.map2_comp]
      exact comp2_heq h11_gf h1_1_gf h1_gf
        (HEq.trans (strict_tri_map2_whiskerL F hF (T.id1 z) (T.l (T.comp1 g f)))
          (whiskerL2_heq hidz h1_gf hgf (HEq.trans (hF.map2_l (T.comp1 g f)) (by rw [hgf]))))
        (HEq.trans (hF.map2_a (T.id1 z) (T.id1 z) (T.comp1 g f)) (by rw [hidz, hgf]))
    exact comp2_heq h11g_f h11_gf h1_gf hmut
      (HEq.trans (hF.map2_a (T.comp1 (T.id1 z) (T.id1 z)) g f) (by rw [h1_1]))
  have hmap_reidx_pA2 : HEq
      (F.map3 (T.reidx3 h1 rfl
        (T.hcomp3 (T.whiskerL3 (T.id1 z) (T.lam g f).hom)
          (T.id3 (T.comp2 (T.a (T.id1 z) (T.comp1 (T.id1 z) g) f)
            (T.whiskerR2 (T.a (T.id1 z) (T.id1 z) g) f))))))
      (T'.reidx3 h1' rfl
        (T'.hcomp3 (T'.whiskerL3 (T'.id1 (F.obj z)) θ_F)
          (T'.id3 (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
            (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)))))) := by
    have hA := map3_reidx3_heq F h1 rfl
        (T.hcomp3 (T.whiskerL3 (T.id1 z) (T.lam g f).hom)
          (T.id3 (T.comp2 (T.a (T.id1 z) (T.comp1 (T.id1 z) g) f)
            (T.whiskerR2 (T.a (T.id1 z) (T.id1 z) g) f))))
    exact HEq.trans hA (HEq.trans hpA2 (HEq.symm (reidx3_heq h1' rfl _)))
  have hmap_reidx_pA3 : HEq
      (F.map3 (T.reidx3 h2 h3
        (T.hcomp3 (T.id3 (T.whiskerL2 (T.id1 z) (T.l (T.comp1 g f))))
          (T.π (T.id1 z) (T.id1 z) g f).hom)))
      (T'.reidx3 h2' h3'
        (T'.hcomp3 (T'.id3 (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (T'.comp1 (F.map1 g) (F.map1 f)))))
          (T'.π (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)).hom)) := by
    have hA := map3_reidx3_heq F h2 h3
        (T.hcomp3 (T.id3 (T.whiskerL2 (T.id1 z) (T.l (T.comp1 g f))))
          (T.π (T.id1 z) (T.id1 z) g f).hom)
    exact HEq.trans hA (HEq.trans hpA3 (HEq.symm (reidx3_heq h2' h3' _)))
  have hmap_reidx_pB : HEq
      (F.map3 (T.reidx3 (T.a_nat1 (T.r (T.id1 z)) g f).symm rfl
        (T.hcomp3 (T.mu (T.id1 z) (T.comp1 g f)).hom
          (T.id3 (T.a (T.comp1 (T.id1 z) (T.id1 z)) g f)))))
      (T'.reidx3 (T'.a_nat1 (T'.r (T'.id1 (F.obj z))) (F.map1 g) (F.map1 f)).symm rfl
        (T'.hcomp3 (T'.mu (T'.id1 (F.obj z)) (T'.comp1 (F.map1 g) (F.map1 f))).hom
          (T'.id3 (T'.a (T'.comp1 (T'.id1 (F.obj z)) (T'.id1 (F.obj z))) (F.map1 g) (F.map1 f))))) := by
    have hA := map3_reidx3_heq F (T.a_nat1 (T.r (T.id1 z)) g f).symm rfl
        (T.hcomp3 (T.mu (T.id1 z) (T.comp1 g f)).hom
          (T.id3 (T.a (T.comp1 (T.id1 z) (T.id1 z)) g f)))
    exact HEq.trans hA (HEq.trans hpB (HEq.symm (reidx3_heq _ rfl _)))
  have hLHS_heq := vcomp3_heq h11g_f h1_gf hboundary_s hboundary_m2 hboundary_e
    hmap_reidx_pA3
    (vcomp3_heq h11g_f h1_gf hboundary_s hboundary_m1 hboundary_m2 hmap_reidx_pA2 hpA1)
  have hEq_T' :
      T'.vcomp3
        (T'.reidx3 h2' h3'
          (T'.hcomp3 (T'.id3 (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (T'.comp1 (F.map1 g) (F.map1 f)))))
            (T'.π (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)).hom))
        (T'.vcomp3
          (T'.reidx3 h1' rfl
            (T'.hcomp3 (T'.whiskerL3 (T'.id1 (F.obj z)) θ_F)
              (T'.id3 (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
                (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))))))
          (T'.hcomp3 (T'.id3 (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)))
            (T'.whiskerR3 (T'.mu (T'.id1 (F.obj z)) (F.map1 g)).hom (F.map1 f)))) =
      T'.vcomp3
        (T'.reidx3 h2' h3'
          (T'.hcomp3 (T'.id3 (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (T'.comp1 (F.map1 g) (F.map1 f)))))
            (T'.π (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)).hom))
        (T'.vcomp3
          (T'.reidx3 h1' rfl
            (T'.hcomp3 (T'.whiskerL3 (T'.id1 (F.obj z)) (T'.lam (F.map1 g) (F.map1 f)).hom)
              (T'.id3 (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
                (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))))))
          (T'.hcomp3 (T'.id3 (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)))
            (T'.whiskerR3 (T'.mu (T'.id1 (F.obj z)) (F.map1 g)).hom (F.map1 f)))) :=
    (eq_of_heq (HEq.trans (HEq.symm hLHS_heq) (HEq.trans (heq_of_eq hmap_hta2) hmap_reidx_pB))).trans
      hta2'.symm
  -- Cancel pA3' on the left and pA1' on the right
  let e3 := cell3Iso_reidx h2' h3'
    (cell3Iso_hcomp_left_id (T'.whiskerL2 (T'.id1 (F.obj z)) (T'.l (T'.comp1 (F.map1 g) (F.map1 f))))
      (T'.π (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f)))
  have hStep1 := cell3Iso_cancel_left e3 (by simpa [e3, cell3Iso_reidx_hom, cell3Iso_hcomp_left_id] using hEq_T')
  let e1 := cell3Iso_hcomp_left_id (T'.a (T'.id1 (F.obj z)) (F.map1 g) (F.map1 f))
    (cell3Iso_whiskerR (T'.mu (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
  have hStep2 := cell3Iso_cancel_right e1 hStep1
  have hStep3 :
      T'.hcomp3 (T'.whiskerL3 (T'.id1 (F.obj z)) θ_F)
        (T'.id3 (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
          (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)))) =
      T'.hcomp3 (T'.whiskerL3 (T'.id1 (F.obj z)) (T'.lam (F.map1 g) (F.map1 f)).hom)
        (T'.id3 (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
          (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)))) :=
    eq_of_heq (HEq.trans (HEq.symm (reidx3_heq h1' rfl _)) (HEq.trans (heq_of_eq hStep2) (reidx3_heq h1' rfl _)))
  -- Cancel the invertible 2-cell u' on the right of hcomp3
  have hu_inv : T'.comp2
      (T'.comp2 (T'.a (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
        (T'.whiskerR2 (T'.a (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f)))
      (T'.comp2 (T'.whiskerR2 (T'.a_inv (T'.id1 (F.obj z)) (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))
        (T'.a_inv (T'.id1 (F.obj z)) (T'.comp1 (T'.id1 (F.obj z)) (F.map1 g)) (F.map1 f))) =
      T'.id2 _ := by
    rw [T'.comp2_assoc, ← T'.comp2_assoc (T'.whiskerR2 _ _), ← T'.whiskerR2_comp,
      T'.a_inv_right, T'.whiskerR2_id, T'.comp2_id_left, T'.a_inv_right]
  have hStep4 := hcomp3_cancel_right_id3 _ hu_inv hStep3
  have hStep5 := whiskerL3_id1_inj hStep4
  exact HEq.trans (HEq.symm hθ_F) (heq_of_eq hStep5)

private theorem strict_tri_preserves_rho {T T' : Tricategory} (F : Trihomomorphism T T')
    (hF : IsStrictTrihomomorphism F) {x y z : T.Obj}
    (h : T.Cell1 y z) (g : T.Cell1 x y) :
    HEq (F.map3 (T.rho h g).hom) (T'.rho (F.map1 h) (F.map1 g)).hom := by
  -- Transport F.map3 (T.rho h g).hom to T'.Cell3 (T'.rhoLHS (F.map1 h) (F.map1 g)) (T'.rhoRHS ...)
  have hidx : F.map1 (T.id1 x) = T'.id1 (F.obj x) := hF.map1_id x
  have hhg : F.map1 (T.comp1 h g) = T'.comp1 (F.map1 h) (F.map1 g) := hF.map1_comp h g
  have hg1 : F.map1 (T.comp1 g (T.id1 x)) = T'.comp1 (F.map1 g) (T'.id1 (F.obj x)) :=
    (hF.map1_comp g (T.id1 x)).trans (congrArg (T'.comp1 (F.map1 g)) hidx)
  have hhg_1 : F.map1 (T.comp1 (T.comp1 h g) (T.id1 x)) =
      T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x)) :=
    (hF.map1_comp (T.comp1 h g) (T.id1 x)).trans (congr_comp1 hhg hidx)
  have hh_g1 : F.map1 (T.comp1 h (T.comp1 g (T.id1 x))) =
      T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) :=
    (hF.map1_comp h (T.comp1 g (T.id1 x))).trans (congrArg (T'.comp1 (F.map1 h)) hg1)
  have hrhoLHS : HEq (F.map2 (T.rhoLHS h g)) (T'.rhoLHS (F.map1 h) (F.map1 g)) := by
    change HEq (F.map2 (T.r (T.comp1 h g))) (T'.r (T'.comp1 (F.map1 h) (F.map1 g)))
    exact HEq.trans (hF.map2_r (T.comp1 h g)) (by rw [hhg])
  have hrhoRHS : HEq (F.map2 (T.rhoRHS h g)) (T'.rhoRHS (F.map1 h) (F.map1 g)) := by
    change HEq (F.map2 (T.comp2 (T.whiskerL2 h (T.r g)) (T.a h g (T.id1 x))))
      (T'.comp2 (T'.whiskerL2 (F.map1 h) (T'.r (F.map1 g))) (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))))
    rw [F.map2_comp]
    exact comp2_heq hhg_1 hh_g1 hhg
      (HEq.trans (strict_tri_map2_whiskerL F hF h (T.r g))
        (whiskerL2_heq rfl hg1 rfl (hF.map2_r g)))
      (HEq.trans (hF.map2_a h g (T.id1 x)) (by rw [hidx]))
  rcases transport_cell3 hhg_1 hhg hrhoLHS hrhoRHS (F.map3 (T.rho h g).hom) with ⟨φ_F, hφ_F⟩
  -- Compare T.ta3 h g (T.id1 x) mapped by F with T'.ta3 (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))
  rcases T.ta3 h g (T.id1 x) with ⟨h1, h2, h3, hta3⟩
  rcases T'.ta3 (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) with ⟨h1', h2', h3', hta3'⟩
  -- Abbreviations for 1-cell equalities in ta3 h g (id1 x)
  have h1_1 : F.map1 (T.comp1 (T.id1 x) (T.id1 x)) =
      T'.comp1 (T'.id1 (F.obj x)) (T'.id1 (F.obj x)) :=
    (hF.map1_comp (T.id1 x) (T.id1 x)).trans (congr_comp1 hidx hidx)
  have hhg1_1 : F.map1 (T.comp1 (T.comp1 (T.comp1 h g) (T.id1 x)) (T.id1 x)) =
      T'.comp1 (T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)) :=
    (hF.map1_comp (T.comp1 (T.comp1 h g) (T.id1 x)) (T.id1 x)).trans
      (congr_comp1 hhg_1 hidx)
  have hhg1_1_mid : F.map1 (T.comp1 (T.comp1 h (T.comp1 g (T.id1 x))) (T.id1 x)) =
      T'.comp1 (T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x)))) (T'.id1 (F.obj x)) :=
    (hF.map1_comp (T.comp1 h (T.comp1 g (T.id1 x))) (T.id1 x)).trans
      (congr_comp1 hh_g1 hidx)
  have hg1_1 : F.map1 (T.comp1 (T.comp1 g (T.id1 x)) (T.id1 x)) =
      T'.comp1 (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)) :=
    (hF.map1_comp (T.comp1 g (T.id1 x)) (T.id1 x)).trans (congr_comp1 hg1 hidx)
  have hh_g11 : F.map1 (T.comp1 h (T.comp1 (T.comp1 g (T.id1 x)) (T.id1 x))) =
      T'.comp1 (F.map1 h) (T'.comp1 (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x))) :=
    (hF.map1_comp h (T.comp1 (T.comp1 g (T.id1 x)) (T.id1 x))).trans
      (congrArg (T'.comp1 (F.map1 h)) hg1_1)
  have hg_11 : F.map1 (T.comp1 g (T.comp1 (T.id1 x) (T.id1 x))) =
      T'.comp1 (F.map1 g) (T'.comp1 (T'.id1 (F.obj x)) (T'.id1 (F.obj x))) :=
    (hF.map1_comp g (T.comp1 (T.id1 x) (T.id1 x))).trans (congrArg (T'.comp1 (F.map1 g)) h1_1)
  have hh_g_11 : F.map1 (T.comp1 h (T.comp1 g (T.comp1 (T.id1 x) (T.id1 x)))) =
      T'.comp1 (F.map1 h) (T'.comp1 (F.map1 g) (T'.comp1 (T'.id1 (F.obj x)) (T'.id1 (F.obj x)))) :=
    (hF.map1_comp h (T.comp1 g (T.comp1 (T.id1 x) (T.id1 x)))).trans
      (congrArg (T'.comp1 (F.map1 h)) hg_11)
  have hhg_11 : F.map1 (T.comp1 (T.comp1 h g) (T.comp1 (T.id1 x) (T.id1 x))) =
      T'.comp1 (T'.comp1 (F.map1 h) (F.map1 g)) (T'.comp1 (T'.id1 (F.obj x)) (T'.id1 (F.obj x))) :=
    (hF.map1_comp (T.comp1 h g) (T.comp1 (T.id1 x) (T.id1 x))).trans
      (congr_comp1 hhg h1_1)
  -- Show F.map3 of each piece of T.ta3 is HEq to the corresponding piece in T'.ta3 (with φ_F in qA1)
  have ha_hg1 : HEq (F.map2 (T.a h g (T.id1 x)))
      (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) :=
    HEq.trans (hF.map2_a h g (T.id1 x)) (by rw [hidx])
  have hqA1 : HEq
      (F.map3 (T.hcomp3 (T.id3 (T.a h g (T.id1 x))) (T.whiskerR3 (T.rho h g).hom (T.id1 x))))
      (T'.hcomp3 (T'.id3 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))))
        (T'.whiskerR3 φ_F (T'.id1 (F.obj x)))) := by
    have hw : HEq (F.map3 (T.whiskerR3 (T.rho h g).hom (T.id1 x)))
        (T'.whiskerR3 φ_F (T'.id1 (F.obj x))) :=
      HEq.trans (strict_tri_map3_whiskerR F hF (T.rho h g).hom (T.id1 x))
        (whiskerR3_heq hhg_1 hhg hidx hrhoLHS hrhoRHS (HEq.symm hφ_F))
    have hws : HEq (F.map2 (T.whiskerR2 (T.rhoLHS h g) (T.id1 x)))
        (T'.whiskerR2 (T'.rhoLHS (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))) :=
      HEq.trans (strict_tri_map2_whiskerR F hF (T.rhoLHS h g) (T.id1 x))
        (whiskerR2_heq hhg_1 hhg hidx hrhoLHS)
    have hwt : HEq (F.map2 (T.whiskerR2 (T.rhoRHS h g) (T.id1 x)))
        (T'.whiskerR2 (T'.rhoRHS (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))) :=
      HEq.trans (strict_tri_map2_whiskerR F hF (T.rhoRHS h g) (T.id1 x))
        (whiskerR2_heq hhg_1 hhg hidx hrhoRHS)
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq hhg1_1 hhg_1 hh_g1 hws hwt ha_hg1 ha_hg1
        (by rw [F.map3_id]; exact id3_heq hhg_1 hh_g1 ha_hg1) hw)
  have hu : HEq
      (F.map2 (T.comp2 (T.a h (T.comp1 g (T.id1 x)) (T.id1 x))
        (T.whiskerR2 (T.a h g (T.id1 x)) (T.id1 x))))
      (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
        (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))) := by
    rw [F.map2_comp]
    exact comp2_heq hhg1_1 hhg1_1_mid hh_g11
      (HEq.trans (hF.map2_a h (T.comp1 g (T.id1 x)) (T.id1 x)) (by rw [hg1, hidx]))
      (HEq.trans (strict_tri_map2_whiskerR F hF (T.a h g (T.id1 x)) (T.id1 x))
        (whiskerR2_heq hhg_1 hh_g1 hidx ha_hg1))
  have hmug1 : HEq (F.map3 (T.mu g (T.id1 x)).hom) (T'.mu (F.map1 g) (T'.id1 (F.obj x))).hom :=
    HEq.trans (strict_tri_preserves_mu F hF g (T.id1 x)) (by rw [hidx])
  have hmug1_src : HEq (F.map2 (T.muLHS g (T.id1 x))) (T'.muLHS (F.map1 g) (T'.id1 (F.obj x))) :=
    HEq.trans (strict_tri_map2_whiskerR F hF (T.r g) (T.id1 x))
      (whiskerR2_heq hg1 rfl hidx (hF.map2_r g))
  have hmug1_tgt : HEq (F.map2 (T.muRHS g (T.id1 x))) (T'.muRHS (F.map1 g) (T'.id1 (F.obj x))) := by
    change HEq (F.map2 (T.comp2 (T.whiskerL2 g (T.l (T.id1 x))) (T.a g (T.id1 x) (T.id1 x)))) _
    rw [F.map2_comp]
    exact comp2_heq hg1_1 hg_11 hg1
      (HEq.trans (strict_tri_map2_whiskerL F hF g (T.l (T.id1 x)))
        (whiskerL2_heq rfl h1_1 hidx (HEq.trans (hF.map2_l (T.id1 x)) (by rw [hidx]))))
      (HEq.trans (hF.map2_a g (T.id1 x) (T.id1 x)) (by rw [hidx]))
  have hqA2 : HEq
      (F.map3 (T.hcomp3 (T.whiskerL3 h (T.mu g (T.id1 x)).hom)
        (T.id3 (T.comp2 (T.a h (T.comp1 g (T.id1 x)) (T.id1 x))
          (T.whiskerR2 (T.a h g (T.id1 x)) (T.id1 x))))))
      (T'.hcomp3 (T'.whiskerL3 (F.map1 h) (T'.mu (F.map1 g) (T'.id1 (F.obj x))).hom)
        (T'.id3 (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
          (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))))) := by
    have hwl : HEq (F.map3 (T.whiskerL3 h (T.mu g (T.id1 x)).hom))
        (T'.whiskerL3 (F.map1 h) (T'.mu (F.map1 g) (T'.id1 (F.obj x))).hom) :=
      HEq.trans (strict_tri_map3_whiskerL F hF h (T.mu g (T.id1 x)).hom)
        (whiskerL3_heq rfl hg1_1 hg1 hmug1_src hmug1_tgt hmug1)
    have hwls : HEq (F.map2 (T.whiskerL2 h (T.muLHS g (T.id1 x))))
        (T'.whiskerL2 (F.map1 h) (T'.muLHS (F.map1 g) (T'.id1 (F.obj x)))) :=
      HEq.trans (strict_tri_map2_whiskerL F hF h (T.muLHS g (T.id1 x)))
        (whiskerL2_heq rfl hg1_1 hg1 hmug1_src)
    have hwlt : HEq (F.map2 (T.whiskerL2 h (T.muRHS g (T.id1 x))))
        (T'.whiskerL2 (F.map1 h) (T'.muRHS (F.map1 g) (T'.id1 (F.obj x)))) :=
      HEq.trans (strict_tri_map2_whiskerL F hF h (T.muRHS g (T.id1 x)))
        (whiskerL2_heq rfl hg1_1 hg1 hmug1_tgt)
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq hhg1_1 hh_g11 hh_g1 hu hu hwls hwlt hwl
        (by rw [F.map3_id]; exact id3_heq hhg1_1 hh_g11 hu))
  have hqA3 : HEq
      (F.map3 (T.hcomp3 (T.id3 (T.whiskerL2 h (T.whiskerL2 g (T.l (T.id1 x)))))
        (T.π h g (T.id1 x) (T.id1 x)).hom))
      (T'.hcomp3 (T'.id3 (T'.whiskerL2 (F.map1 h) (T'.whiskerL2 (F.map1 g) (T'.l (T'.id1 (F.obj x))))))
        (T'.π (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))).hom) := by
    have hπ : HEq (F.map3 (T.π h g (T.id1 x) (T.id1 x)).hom)
        (T'.π (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))).hom :=
      HEq.trans (strict_tri_preserves_pi F hF h g (T.id1 x) (T.id1 x)) (by rw [hidx])
    have hπs : HEq (F.map2 (T.pentLHS h g (T.id1 x) (T.id1 x)))
        (T'.pentLHS (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))) := by
      change HEq
        (F.map2 (T.comp2 (T.whiskerL2 h (T.a g (T.id1 x) (T.id1 x)))
          (T.comp2 (T.a h (T.comp1 g (T.id1 x)) (T.id1 x))
            (T.whiskerR2 (T.a h g (T.id1 x)) (T.id1 x))))) _
      rw [F.map2_comp]
      exact comp2_heq hhg1_1 hh_g11 hh_g_11
        (HEq.trans (strict_tri_map2_whiskerL F hF h (T.a g (T.id1 x) (T.id1 x)))
          (whiskerL2_heq rfl hg1_1 hg_11 (HEq.trans (hF.map2_a g (T.id1 x) (T.id1 x)) (by rw [hidx]))))
        hu
    have hπt : HEq (F.map2 (T.pentRHS h g (T.id1 x) (T.id1 x)))
        (T'.pentRHS (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))) := by
      change HEq
        (F.map2 (T.comp2 (T.a h g (T.comp1 (T.id1 x) (T.id1 x)))
          (T.a (T.comp1 h g) (T.id1 x) (T.id1 x)))) _
      rw [F.map2_comp]
      exact comp2_heq hhg1_1 hhg_11 hh_g_11
        (HEq.trans (hF.map2_a h g (T.comp1 (T.id1 x) (T.id1 x))) (by rw [h1_1]))
        (HEq.trans (hF.map2_a (T.comp1 h g) (T.id1 x) (T.id1 x)) (by rw [hhg, hidx]))
    have hwl : HEq (F.map2 (T.whiskerL2 h (T.whiskerL2 g (T.l (T.id1 x)))))
        (T'.whiskerL2 (F.map1 h) (T'.whiskerL2 (F.map1 g) (T'.l (T'.id1 (F.obj x))))) :=
      HEq.trans (strict_tri_map2_whiskerL F hF h (T.whiskerL2 g (T.l (T.id1 x))))
        (whiskerL2_heq rfl hg_11 hg1
          (HEq.trans (strict_tri_map2_whiskerL F hF g (T.l (T.id1 x)))
            (whiskerL2_heq rfl h1_1 hidx (HEq.trans (hF.map2_l (T.id1 x)) (by rw [hidx])))))
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq hhg1_1 hh_g_11 hh_g1 hπs hπt hwl hwl
        (by rw [F.map3_id]; exact id3_heq hh_g_11 hh_g1 hwl) hπ)
  have hqB : HEq
      (F.map3 (T.hcomp3 (T.id3 (T.a h g (T.id1 x))) (T.mu (T.comp1 h g) (T.id1 x)).hom))
      (T'.hcomp3 (T'.id3 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))))
        (T'.mu (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))).hom) := by
    have hmu : HEq (F.map3 (T.mu (T.comp1 h g) (T.id1 x)).hom)
        (T'.mu (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))).hom :=
      HEq.trans (strict_tri_preserves_mu F hF (T.comp1 h g) (T.id1 x)) (by rw [hhg, hidx])
    have hmus : HEq (F.map2 (T.muLHS (T.comp1 h g) (T.id1 x)))
        (T'.muLHS (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))) :=
      HEq.trans (strict_tri_map2_whiskerR F hF (T.r (T.comp1 h g)) (T.id1 x))
        (whiskerR2_heq hhg_1 hhg hidx (HEq.trans (hF.map2_r (T.comp1 h g)) (by rw [hhg])))
    have hmut : HEq (F.map2 (T.muRHS (T.comp1 h g) (T.id1 x)))
        (T'.muRHS (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))) := by
      change HEq
        (F.map2 (T.comp2 (T.whiskerL2 (T.comp1 h g) (T.l (T.id1 x)))
          (T.a (T.comp1 h g) (T.id1 x) (T.id1 x)))) _
      rw [F.map2_comp]
      exact comp2_heq hhg1_1 hhg_11 hhg_1
        (HEq.trans (strict_tri_map2_whiskerL F hF (T.comp1 h g) (T.l (T.id1 x)))
          (whiskerL2_heq hhg h1_1 hidx (HEq.trans (hF.map2_l (T.id1 x)) (by rw [hidx]))))
        (HEq.trans (hF.map2_a (T.comp1 h g) (T.id1 x) (T.id1 x)) (by rw [hhg, hidx]))
    exact HEq.trans (F.map3_hcomp _ _)
      (hcomp3_heq hhg1_1 hhg_1 hh_g1 hmus hmut ha_hg1 ha_hg1
        (by rw [F.map3_id]; exact id3_heq hhg_1 hh_g1 ha_hg1) hmu)
  -- Combine F.map3 hta3 with hta3' to get an ordinary Eq in T'
  have hmap_hta3 := congrArg F.map3 hta3
  rw [F.map3_vcomp, F.map3_vcomp] at hmap_hta3
  have hb_s : HEq
      (F.map2 (T.comp2 (T.a h g (T.id1 x)) (T.whiskerR2 (T.rhoLHS h g) (T.id1 x))))
      (T'.comp2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)))
        (T'.whiskerR2 (T'.rhoLHS (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x)))) := by
    rw [F.map2_comp]
    exact comp2_heq hhg1_1 hhg_1 hh_g1 ha_hg1
      (HEq.trans (strict_tri_map2_whiskerR F hF (T.rhoLHS h g) (T.id1 x))
        (whiskerR2_heq hhg_1 hhg hidx hrhoLHS))
  have hb_m1 : HEq
      (F.map2 (T.comp2 (T.a h g (T.id1 x)) (T.whiskerR2 (T.rhoRHS h g) (T.id1 x))))
      (T'.comp2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)))
        (T'.whiskerR2 (T'.rhoRHS (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x)))) := by
    rw [F.map2_comp]
    exact comp2_heq hhg1_1 hhg_1 hh_g1 ha_hg1
      (HEq.trans (strict_tri_map2_whiskerR F hF (T.rhoRHS h g) (T.id1 x))
        (whiskerR2_heq hhg_1 hhg hidx hrhoRHS))
  have hb_m2 : HEq
      (F.map2 (T.comp2 (T.whiskerL2 h (T.muRHS g (T.id1 x)))
        (T.comp2 (T.a h (T.comp1 g (T.id1 x)) (T.id1 x))
          (T.whiskerR2 (T.a h g (T.id1 x)) (T.id1 x)))))
      (T'.comp2 (T'.whiskerL2 (F.map1 h) (T'.muRHS (F.map1 g) (T'.id1 (F.obj x))))
        (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
          (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x))))) := by
    rw [F.map2_comp]
    exact comp2_heq hhg1_1 hh_g11 hh_g1
      (HEq.trans (strict_tri_map2_whiskerL F hF h (T.muRHS g (T.id1 x)))
        (whiskerL2_heq rfl hg1_1 hg1 hmug1_tgt)) hu
  have hb_e : HEq
      (F.map2 (T.comp2 (T.a h g (T.id1 x)) (T.muRHS (T.comp1 h g) (T.id1 x))))
      (T'.comp2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)))
        (T'.muRHS (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x)))) := by
    rw [F.map2_comp]
    have hmut : HEq (F.map2 (T.muRHS (T.comp1 h g) (T.id1 x)))
        (T'.muRHS (T'.comp1 (F.map1 h) (F.map1 g)) (T'.id1 (F.obj x))) := by
      change HEq
        (F.map2 (T.comp2 (T.whiskerL2 (T.comp1 h g) (T.l (T.id1 x)))
          (T.a (T.comp1 h g) (T.id1 x) (T.id1 x)))) _
      rw [F.map2_comp]
      exact comp2_heq hhg1_1 hhg_11 hhg_1
        (HEq.trans (strict_tri_map2_whiskerL F hF (T.comp1 h g) (T.l (T.id1 x)))
          (whiskerL2_heq hhg h1_1 hidx (HEq.trans (hF.map2_l (T.id1 x)) (by rw [hidx]))))
        (HEq.trans (hF.map2_a (T.comp1 h g) (T.id1 x) (T.id1 x)) (by rw [hhg, hidx]))
    exact comp2_heq hhg1_1 hhg_1 hh_g1 ha_hg1 hmut
  have hmap_reidx_qA2 : HEq
      (F.map3 (T.reidx3 h1 rfl
        (T.hcomp3 (T.whiskerL3 h (T.mu g (T.id1 x)).hom)
          (T.id3 (T.comp2 (T.a h (T.comp1 g (T.id1 x)) (T.id1 x))
            (T.whiskerR2 (T.a h g (T.id1 x)) (T.id1 x)))))))
      (T'.reidx3 h1' rfl
        (T'.hcomp3 (T'.whiskerL3 (F.map1 h) (T'.mu (F.map1 g) (T'.id1 (F.obj x))).hom)
          (T'.id3 (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
            (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x))))))) := by
    have hA := map3_reidx3_heq F h1 rfl
        (T.hcomp3 (T.whiskerL3 h (T.mu g (T.id1 x)).hom)
          (T.id3 (T.comp2 (T.a h (T.comp1 g (T.id1 x)) (T.id1 x))
            (T.whiskerR2 (T.a h g (T.id1 x)) (T.id1 x)))))
    exact HEq.trans hA (HEq.trans hqA2 (HEq.symm (reidx3_heq h1' rfl _)))
  have hmap_reidx_qA3 : HEq
      (F.map3 (T.reidx3 h2 h3
        (T.hcomp3 (T.id3 (T.whiskerL2 h (T.whiskerL2 g (T.l (T.id1 x)))))
          (T.π h g (T.id1 x) (T.id1 x)).hom)))
      (T'.reidx3 h2' h3'
        (T'.hcomp3 (T'.id3 (T'.whiskerL2 (F.map1 h) (T'.whiskerL2 (F.map1 g) (T'.l (T'.id1 (F.obj x))))))
          (T'.π (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))).hom)) := by
    have hA := map3_reidx3_heq F h2 h3
        (T.hcomp3 (T.id3 (T.whiskerL2 h (T.whiskerL2 g (T.l (T.id1 x)))))
          (T.π h g (T.id1 x) (T.id1 x)).hom)
    exact HEq.trans hA (HEq.trans hqA3 (HEq.symm (reidx3_heq h2' h3' _)))
  have hLHS_heq := vcomp3_heq hhg1_1 hh_g1 hb_s hb_m2 hb_e
    hmap_reidx_qA3
    (vcomp3_heq hhg1_1 hh_g1 hb_s hb_m1 hb_m2 hmap_reidx_qA2 hqA1)
  have hEq_T' :
      T'.vcomp3
        (T'.reidx3 h2' h3'
          (T'.hcomp3 (T'.id3 (T'.whiskerL2 (F.map1 h) (T'.whiskerL2 (F.map1 g) (T'.l (T'.id1 (F.obj x))))))
            (T'.π (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))).hom))
        (T'.vcomp3
          (T'.reidx3 h1' rfl
            (T'.hcomp3 (T'.whiskerL3 (F.map1 h) (T'.mu (F.map1 g) (T'.id1 (F.obj x))).hom)
              (T'.id3 (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
                (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))))))
          (T'.hcomp3 (T'.id3 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))))
            (T'.whiskerR3 φ_F (T'.id1 (F.obj x))))) =
      T'.vcomp3
        (T'.reidx3 h2' h3'
          (T'.hcomp3 (T'.id3 (T'.whiskerL2 (F.map1 h) (T'.whiskerL2 (F.map1 g) (T'.l (T'.id1 (F.obj x))))))
            (T'.π (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))).hom))
        (T'.vcomp3
          (T'.reidx3 h1' rfl
            (T'.hcomp3 (T'.whiskerL3 (F.map1 h) (T'.mu (F.map1 g) (T'.id1 (F.obj x))).hom)
              (T'.id3 (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
                (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))))))
          (T'.hcomp3 (T'.id3 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))))
            (T'.whiskerR3 (T'.rho (F.map1 h) (F.map1 g)).hom (T'.id1 (F.obj x))))) :=
    (eq_of_heq (HEq.trans (HEq.symm hLHS_heq) (HEq.trans (heq_of_eq hmap_hta3) hqB))).trans
      hta3'.symm
  -- Cancel qA3' and qA2' on the left
  let e3 := cell3Iso_reidx h2' h3'
    (cell3Iso_hcomp_left_id (T'.whiskerL2 (F.map1 h) (T'.whiskerL2 (F.map1 g) (T'.l (T'.id1 (F.obj x)))))
      (T'.π (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)) (T'.id1 (F.obj x))))
  have hStep1 := cell3Iso_cancel_left e3 (by simpa [e3, cell3Iso_reidx_hom, cell3Iso_hcomp_left_id] using hEq_T')
  let e2 := cell3Iso_reidx h1' rfl
    (cell3Iso_hcomp_right_id (cell3Iso_whiskerL (F.map1 h) (T'.mu (F.map1 g) (T'.id1 (F.obj x))))
      (T'.comp2 (T'.a (F.map1 h) (T'.comp1 (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))
        (T'.whiskerR2 (T'.a (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) (T'.id1 (F.obj x)))))
  have hStep2 := cell3Iso_cancel_left e2 (by simpa [e2, cell3Iso_reidx_hom, cell3Iso_hcomp_right_id, cell3Iso_whiskerL] using hStep1)
  -- Cancel T'.a on the left of hcomp3
  have hStep3 := hcomp3_cancel_left_id3 (T'.a_inv (F.map1 h) (F.map1 g) (T'.id1 (F.obj x)))
    (T'.a_inv_left (F.map1 h) (F.map1 g) (T'.id1 (F.obj x))) hStep2
  have hStep4 := whiskerR3_id1_inj hStep3
  exact HEq.trans (HEq.symm hφ_F) (heq_of_eq hStep4)

/-! ## Part 4: Concrete Skeletal `Z/2Z`-Tricategory Counterexamples -/

private def skeletalCore : TricategoryCore where
  Obj := Unit
  Cell1 _ _ := Bool
  Cell2 f g := PLift (f = g)
  Cell3 _ _ := Bool
  id2 _ := ⟨rfl⟩
  comp2 β α := ⟨α.down.trans β.down⟩
  comp2_id_left α := by cases α; rfl
  comp2_id_right α := by cases α; rfl
  comp2_assoc γ β α := by cases γ; cases β; cases α; rfl
  id3 _ := false
  vcomp3 θ₂ θ₁ := xor θ₂ θ₁
  vcomp3_id_left θ := by cases θ <;> rfl
  vcomp3_id_right θ := by cases θ <;> rfl
  vcomp3_assoc θ₃ θ₂ θ₁ := by cases θ₃ <;> cases θ₂ <;> cases θ₁ <;> rfl
  hcomp3 η θ := xor η θ
  hcomp3_id _ _ := rfl
  interchange3 η₂ η₁ θ₂ θ₁ := by cases η₂ <;> cases η₁ <;> cases θ₂ <;> cases θ₁ <;> rfl
  hcomp3_assoc ζ η θ := by
    apply heq_of_eq
    cases ζ <;> cases η <;> cases θ <;> rfl
  hcomp3_id2_left θ := by
    apply heq_of_eq
    cases θ <;> rfl
  hcomp3_id2_right θ := by
    apply heq_of_eq
    cases θ <;> rfl
  id1 _ := false
  comp1 g f := xor g f
  whiskerL2 {_ _ _} g {_ _} α := ⟨congrArg (xor g) α.down⟩
  whiskerR2 α f := ⟨congrArg (fun u => xor u f) α.down⟩
  whiskerL2_id _ _ := rfl
  whiskerR2_id _ _ := rfl
  whiskerL2_comp := by intros; rfl
  whiskerR2_comp _ _ _ := rfl
  whiskerL3 {_ _ _} _ {_ _ _ _} θ := θ
  whiskerR3 θ _ := θ
  whiskerL3_id := by intros; rfl
  whiskerR3_id _ _ := rfl
  whiskerL3_vcomp := by intros; rfl
  whiskerR3_vcomp _ _ _ := rfl
  a h g f := ⟨by cases h <;> cases g <;> cases f <;> rfl⟩
  a_inv h g f := ⟨by cases h <;> cases g <;> cases f <;> rfl⟩
  a_inv_left _ _ _ := rfl
  a_inv_right _ _ _ := rfl
  l f := ⟨by cases f <;> rfl⟩
  l_inv f := ⟨by cases f <;> rfl⟩
  l_inv_left _ := rfl
  l_inv_right _ := rfl
  r f := ⟨by cases f <;> rfl⟩
  r_inv f := ⟨by cases f <;> rfl⟩
  r_inv_left _ := rfl
  r_inv_right _ := rfl
  a_nat1 _ _ _ := rfl
  a_nat2 := by intros; rfl
  a_nat3 := by intros; rfl
  l_nat2 _ := rfl
  l_nat3 θ := by
    apply heq_of_eq
    cases θ <;> rfl
  r_nat2 _ := rfl
  r_nat3 θ := by
    apply heq_of_eq
    cases θ <;> rfl

private def mkSkeletalIso {x y : Unit} {f g : Bool}
    (α β : @TricategoryCore.Cell2 skeletalCore x y f g) (b : Bool) :
    @Cell3Iso skeletalCore x y f g α β where
  hom := b
  inv := b
  inv_left := by cases b <;> rfl
  inv_right := by cases b <;> rfl

private def mkSkeletalTricategory
    (π_fn : Bool → Bool → Bool → Bool → Bool)
    (μ_fn : Bool → Bool → Bool)
    (hk5 : ∀ m k h g f,
      xor (xor false (π_fn (xor m k) h g f))
        (xor (xor false (xor (π_fn m k (xor h g) f) false)) (xor false (π_fn m k h g))) =
      xor (xor (π_fn m k h (xor g f)) false)
        (xor (xor false (xor (π_fn m (xor k h) g f) false)) (xor (π_fn k h g f) false)))
    (hta2 : ∀ h g f,
      xor (xor false (π_fn h false g f)) (xor (xor false false) (xor false (μ_fn h g))) =
      xor (μ_fn h (xor g f)) false)
    (hta3 : ∀ h g f,
      xor (xor false (π_fn h g false f)) (xor (xor (μ_fn g f) false) (xor false false)) =
      xor false (μ_fn (xor h g) f)) :
    Tricategory where
  toTricategoryCore := skeletalCore
  π k h g f := mkSkeletalIso _ _ (π_fn k h g f)
  lam _ _ := mkSkeletalIso _ _ false
  mu g f := mkSkeletalIso _ _ (μ_fn g f)
  rho _ _ := mkSkeletalIso _ _ false
  k5 m k h g f := ⟨rfl, rfl, rfl, rfl, rfl, rfl, hk5 m k h g f⟩
  ta2 h g f := ⟨rfl, rfl, rfl, hta2 h g f⟩
  ta3 h g f := ⟨rfl, rfl, rfl, hta3 h g f⟩

private def skeletalIdMap
    (π₁ π₂ : Bool → Bool → Bool → Bool → Bool)
    (μ₁ μ₂ : Bool → Bool → Bool)
    (hk5₁ hta2₁ hta3₁ hk5₂ hta2₂ hta3₂) :
    StrictUnderlyingMap
      (mkSkeletalTricategory π₁ μ₁ hk5₁ hta2₁ hta3₁)
      (mkSkeletalTricategory π₂ μ₂ hk5₂ hta2₂ hta3₂) where
  obj x := x
  map1 f := f
  map2 α := α
  map3 θ := θ
  map1_id _ := rfl
  map1_comp _ _ := rfl
  map2_id _ := rfl
  map2_comp _ _ := rfl
  map2_whiskerL {_ _ _} _ {_ _} _ := HEq.rfl
  map2_whiskerR _ _ := HEq.rfl
  map3_id _ := rfl
  map3_vcomp _ _ := rfl
  map3_hcomp _ _ := HEq.rfl
  map3_whiskerL {_ _ _} _ {_ _ _ _} _ := HEq.rfl
  map3_whiskerR _ _ := HEq.rfl
  map2_a _ _ _ := HEq.rfl
  map2_l _ := HEq.rfl
  map2_r _ := HEq.rfl

private theorem counterexample_pi :
    ∃ (T₁ T₂ : Tricategory) (F : StrictUnderlyingMap T₁ T₂),
      (∀ {x y z} (g : T₁.Cell1 y z) (f : T₁.Cell1 x y),
        HEq (F.map3 (T₁.lam g f).hom) (T₂.lam (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (g : T₁.Cell1 y z) (f : T₁.Cell1 x y),
        HEq (F.map3 (T₁.mu g f).hom) (T₂.mu (F.map1 g) (F.map1 f)).hom) ∧
      (∀ {x y z} (h : T₁.Cell1 y z) (g : T₁.Cell1 x y),
        HEq (F.map3 (T₁.rho h g).hom) (T₂.rho (F.map1 h) (F.map1 g)).hom) ∧
      (∃ (v w x y z : T₁.Obj) (k : T₁.Cell1 y z) (h : T₁.Cell1 x y)
         (g : T₁.Cell1 w x) (f : T₁.Cell1 v w),
        ¬ HEq (F.map3 (T₁.π k h g f).hom)
              (T₂.π (F.map1 k) (F.map1 h) (F.map1 g) (F.map1 f)).hom) := by
  let π₁ : Bool → Bool → Bool → Bool → Bool := fun k h g f => k && h && g && f
  let π₂ : Bool → Bool → Bool → Bool → Bool := fun _ _ _ _ => false
  let μ₀ : Bool → Bool → Bool := fun _ _ => false
  have hk5₁ : ∀ m k h g f,
      xor (xor false (π₁ (xor m k) h g f))
        (xor (xor false (xor (π₁ m k (xor h g) f) false)) (xor false (π₁ m k h g))) =
      xor (xor (π₁ m k h (xor g f)) false)
        (xor (xor false (xor (π₁ m (xor k h) g f) false)) (xor (π₁ k h g f) false)) := by
    intro m k h g f; cases m <;> cases k <;> cases h <;> cases g <;> cases f <;> rfl
  have hta2₁ : ∀ h g f,
      xor (xor false (π₁ h false g f)) (xor (xor false false) (xor false (μ₀ h g))) =
      xor (μ₀ h (xor g f)) false := by
    intro h g f; cases h <;> cases g <;> cases f <;> rfl
  have hta3₁ : ∀ h g f,
      xor (xor false (π₁ h g false f)) (xor (xor (μ₀ g f) false) (xor false false)) =
      xor false (μ₀ (xor h g) f) := by
    intro h g f; cases h <;> cases g <;> cases f <;> rfl
  have hk5₂ : ∀ m k h g f,
      xor (xor false (π₂ (xor m k) h g f))
        (xor (xor false (xor (π₂ m k (xor h g) f) false)) (xor false (π₂ m k h g))) =
      xor (xor (π₂ m k h (xor g f)) false)
        (xor (xor false (xor (π₂ m (xor k h) g f) false)) (xor (π₂ k h g f) false)) := by
    intro m k h g f; rfl
  have hta2₂ : ∀ h g f,
      xor (xor false (π₂ h false g f)) (xor (xor false false) (xor false (μ₀ h g))) =
      xor (μ₀ h (xor g f)) false := by
    intro h g f; rfl
  have hta3₂ : ∀ h g f,
      xor (xor false (π₂ h g false f)) (xor (xor (μ₀ g f) false) (xor false false)) =
      xor false (μ₀ (xor h g) f) := by
    intro h g f; rfl
  refine ⟨mkSkeletalTricategory π₁ μ₀ hk5₁ hta2₁ hta3₁,
          mkSkeletalTricategory π₂ μ₀ hk5₂ hta2₂ hta3₂,
          skeletalIdMap π₁ π₂ μ₀ μ₀ hk5₁ hta2₁ hta3₁ hk5₂ hta2₂ hta3₂,
          ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _; exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl
  · refine ⟨(), (), (), (), (), true, true, true, true, ?_⟩
    intro hEq
    have h : true = false := eq_of_heq hEq
    cases h

private theorem counterexample_mu :
    ∃ (T₃ T₄ : Tricategory) (G : StrictUnderlyingMap T₃ T₄),
      (∀ {v w x y z} (k : T₃.Cell1 y z) (h : T₃.Cell1 x y) (g : T₃.Cell1 w x) (f : T₃.Cell1 v w),
        HEq (G.map3 (T₃.π k h g f).hom)
            (T₄.π (G.map1 k) (G.map1 h) (G.map1 g) (G.map1 f)).hom) ∧
      (∀ {x y z} (g : T₃.Cell1 y z) (f : T₃.Cell1 x y),
        HEq (G.map3 (T₃.lam g f).hom) (T₄.lam (G.map1 g) (G.map1 f)).hom) ∧
      (∀ {x y z} (h : T₃.Cell1 y z) (g : T₃.Cell1 x y),
        HEq (G.map3 (T₃.rho h g).hom) (T₄.rho (G.map1 h) (G.map1 g)).hom) ∧
      (∃ (x y z : T₃.Obj) (g : T₃.Cell1 y z) (f : T₃.Cell1 x y),
        ¬ HEq (G.map3 (T₃.mu g f).hom) (T₄.mu (G.map1 g) (G.map1 f)).hom) := by
  let π₀ : Bool → Bool → Bool → Bool → Bool := fun _ _ _ _ => false
  let μ₁ : Bool → Bool → Bool := fun _ _ => true
  let μ₂ : Bool → Bool → Bool := fun _ _ => false
  have hk5 : ∀ m k h g f,
      xor (xor false (π₀ (xor m k) h g f))
        (xor (xor false (xor (π₀ m k (xor h g) f) false)) (xor false (π₀ m k h g))) =
      xor (xor (π₀ m k h (xor g f)) false)
        (xor (xor false (xor (π₀ m (xor k h) g f) false)) (xor (π₀ k h g f) false)) := by
    intro m k h g f; rfl
  have hta2₁ : ∀ h g f,
      xor (xor false (π₀ h false g f)) (xor (xor false false) (xor false (μ₁ h g))) =
      xor (μ₁ h (xor g f)) false := by
    intro h g f; rfl
  have hta3₁ : ∀ h g f,
      xor (xor false (π₀ h g false f)) (xor (xor (μ₁ g f) false) (xor false false)) =
      xor false (μ₁ (xor h g) f) := by
    intro h g f; rfl
  have hta2₂ : ∀ h g f,
      xor (xor false (π₀ h false g f)) (xor (xor false false) (xor false (μ₂ h g))) =
      xor (μ₂ h (xor g f)) false := by
    intro h g f; rfl
  have hta3₂ : ∀ h g f,
      xor (xor false (π₀ h g false f)) (xor (xor (μ₂ g f) false) (xor false false)) =
      xor false (μ₂ (xor h g) f) := by
    intro h g f; rfl
  refine ⟨mkSkeletalTricategory π₀ μ₁ hk5 hta2₁ hta3₁,
          mkSkeletalTricategory π₀ μ₂ hk5 hta2₂ hta3₂,
          skeletalIdMap π₀ π₀ μ₁ μ₂ hk5 hta2₁ hta3₁ hk5 hta2₂ hta3₂,
          ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _; exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl
  · intro _ _ _ _ _; exact HEq.rfl
  · refine ⟨(), (), (), false, false, ?_⟩
    intro hEq
    have h : true = false := eq_of_heq hEq
    cases h

end OMA.S_mo_298299

theorem OMA.solution : type_of% @OMA.S_mo_298299.main := by
  refine ⟨?_, ?_, OMA.S_mo_298299.counterexample_pi, OMA.S_mo_298299.counterexample_mu⟩
  · intro B C F hF
    exact ⟨fun h g f => OMA.S_mo_298299.strict_pseudofunctor_preserves_a F hF h g f,
           fun f => OMA.S_mo_298299.strict_pseudofunctor_preserves_l F hF f,
           fun f => OMA.S_mo_298299.strict_pseudofunctor_preserves_r F hF f⟩
  · intro T T' F hF
    exact ⟨fun k h g f => OMA.S_mo_298299.strict_tri_preserves_pi F hF k h g f,
           fun g f => OMA.S_mo_298299.strict_tri_preserves_mu F hF g f,
           fun g f => OMA.S_mo_298299.strict_tri_preserves_lam F hF g f,
           fun h g => OMA.S_mo_298299.strict_tri_preserves_rho F hF h g⟩
