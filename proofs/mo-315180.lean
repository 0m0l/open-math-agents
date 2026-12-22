import OMAStatements.S_mo_315180

/-!
# Proof of `mo-315180`: Algebras for the Codensity Monad

Purely constructive proof (zero `Classical.choice`, depending only on `[propext, Quot.sound]`)
of all six clauses of `OMA.S_mo_315180.main`.
-/

namespace OMA.P_mo_315180

open OMA.S_mo_315180

/-! ## Extensionality Helpers -/

section ExtHelpers

private theorem natTrans_ext {C D : SmallCat} {F G : CatFunctor C D}
    {α β : NatTrans F G} (h : ∀ a, α.app a = β.app a) : α = β := by
  cases α with | mk app₁ _ =>
  cases β with | mk app₂ _ =>
  have happ : app₁ = app₂ := funext h
  subst happ; rfl

private theorem catFunctor_ext {C D : SmallCat} {F G : CatFunctor C D}
    (hobj : F.obj = G.obj)
    (hmap : ∀ {a b} (f : C.Hom a b),
      castHom (congrFun hobj a) (congrFun hobj b) (F.map f) = G.map f) :
    F = G := by
  cases F with | mk obj₁ map₁ _ _ =>
  cases G with | mk obj₂ map₂ _ _ =>
  dsimp only at hobj hmap
  subst hobj
  have hm : @map₁ = @map₂ := by funext a b f; exact hmap f
  subst hm; rfl

private theorem emAlgebra_ext {B : SmallCat} {M : SmallMonad B}
    {X Y : EMAlgebra M} (hc : X.carrier = Y.carrier)
    (ha : castHom (congrArg M.T.obj hc) hc X.act = Y.act) :
    X = Y := by
  cases X with | mk c₁ a₁ _ _ =>
  cases Y with | mk c₂ a₂ _ _ =>
  dsimp only at hc ha
  subst hc
  dsimp only [castHom] at ha
  subst ha; rfl

private theorem emAlgHom_ext {B : SmallCat} {M : SmallMonad B}
    {X Y : EMAlgebra M} {f g : EMAlgHom X Y} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private theorem monadMorphism_ext {B : SmallCat} {S M : SmallMonad B}
    {φ ψ : MonadMorphism S M} (h : φ.toNat = ψ.toNat) : φ = ψ := by
  cases φ; cases ψ; dsimp only at h; subst h; rfl

private theorem smallMonad_ext {B : SmallCat} {M₁ M₂ : SmallMonad B}
    (hT : M₁.T = M₂.T)
    (hη : ∀ b, castHom rfl (congrArg (fun F => F.obj b) hT) (M₁.eta.app b) = M₂.eta.app b)
    (hμ : ∀ b, castHom (congrArg (fun F => F.obj (F.obj b)) hT)
      (congrArg (fun F => F.obj b) hT) (M₁.mu.app b) = M₂.mu.app b) :
    M₁ = M₂ := by
  cases M₁ with | mk T₁ η₁ μ₁ _ _ _ =>
  cases M₂ with | mk T₂ η₂ μ₂ _ _ _ =>
  dsimp only at hT hη hμ
  subst hT
  have h1 : η₁ = η₂ := natTrans_ext fun b => hη b
  have h2 : μ₁ = μ₂ := natTrans_ext fun b => hμ b
  subst h1; subst h2; rfl

end ExtHelpers

/-! ## Part 1: Canonical Codensity Monad + Dubuc–Leinster Terminal Property -/

section CodensityTerminal

private theorem codensity_monad_and_terminal
    {A B : SmallCat} {j : CatFunctor A B} (R : CodensityKan j) :
    ∃ (M : SmallMonad B) (K : MonadLift j M) (hT : M.T = R.T),
      (∀ a, B.comp (R.counit.app a)
        (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hT) (M.eta.app (j.obj a))) =
        B.id (j.obj a)) ∧
      (∀ (S : SmallMonad B) (L : MonadLift j S),
        ∃! (φ : MonadMorphism S M),
          CatFunctor.comp (restrictAlg φ) K.lift = L.lift) := by
  -- 1. Extract η : Id_B ⇒ R.T via R.univ (Id_B) (id_j)
  obtain ⟨η, hη, hη_uniq⟩ := R.univ (CatFunctor.id B) (NatTrans.id j)
  have hη_app : ∀ a, B.comp (R.counit.app a) (η.app (j.obj a)) = B.id (j.obj a) :=
    fun a => congrArg (fun α => α.app a) hη
  -- 2. Extract μ : R.T ∘ R.T ⇒ R.T via R.univ (R.T ∘ R.T) (ε ∘ (R.T · ε))
  let μTarget : NatTrans (CatFunctor.comp (CatFunctor.comp R.T R.T) j) j :=
    { app := fun a => B.comp (R.counit.app a) (R.T.map (R.counit.app a))
      naturality := fun {a b} f => by
        have s1 := (B.comp_assoc (j.map f) (R.counit.app a) (R.T.map (R.counit.app a))).symm
        have s2 := congrArg (fun g => B.comp g (R.T.map (R.counit.app a))) (R.counit.naturality f)
        have s3 := B.comp_assoc (R.counit.app b) (R.T.map (j.map f)) (R.T.map (R.counit.app a))
        have s4 := congrArg (B.comp (R.counit.app b))
          ((R.T.map_comp (j.map f) (R.counit.app a)).symm.trans
            ((congrArg R.T.map (R.counit.naturality f)).trans (R.T.map_comp (R.counit.app b) (R.T.map (j.map f)))))
        have s5 := (B.comp_assoc (R.counit.app b) (R.T.map (R.counit.app b)) (R.T.map (R.T.map (j.map f)))).symm
        exact s1.trans (s2.trans (s3.trans (s4.trans s5))) }
  obtain ⟨μ, hμ, hμ_uniq⟩ := R.univ (CatFunctor.comp R.T R.T) μTarget
  have hμ_app : ∀ a,
      B.comp (R.counit.app a) (μ.app (j.obj a)) =
        B.comp (R.counit.app a) (R.T.map (R.counit.app a)) :=
    fun a => congrArg (fun α => α.app a) hμ
  -- 3. Verify the three monad laws via uniqueness in R.univ!
  have h_left_unit : ∀ b, B.comp (μ.app b) (η.app (R.T.obj b)) = B.id (R.T.obj b) := by
    let lhs : NatTrans R.T R.T := NatTrans.vcomp μ (NatTrans.whiskerRight η R.T)
    obtain ⟨u, _, hu_uniq⟩ := R.univ R.T R.counit
    have hl : NatTrans.vcomp R.counit (NatTrans.whiskerRight lhs j) = R.counit := by
      refine natTrans_ext fun a => ?_
      have s1 := (B.comp_assoc (R.counit.app a) (μ.app (j.obj a)) (η.app (R.T.obj (j.obj a)))).symm
      have s2 := congrArg (fun g => B.comp g (η.app (R.T.obj (j.obj a)))) (hμ_app a)
      have s3 := B.comp_assoc (R.counit.app a) (R.T.map (R.counit.app a)) (η.app (R.T.obj (j.obj a)))
      have s4 := congrArg (B.comp (R.counit.app a)) (η.naturality (R.counit.app a))
      have s5 := (B.comp_assoc (R.counit.app a) (η.app (j.obj a)) (R.counit.app a)).symm
      have s6 := (congrArg (fun g => B.comp g (R.counit.app a)) (hη_app a)).trans (B.id_comp (R.counit.app a))
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))
    have hr : NatTrans.vcomp R.counit (NatTrans.whiskerRight (NatTrans.id R.T) j) = R.counit := by
      refine natTrans_ext fun a => B.comp_id _
    have heq : lhs = NatTrans.id R.T := (hu_uniq lhs hl).trans (hu_uniq (NatTrans.id R.T) hr).symm
    intro b
    exact congrArg (fun α => α.app b) heq
  have h_right_unit : ∀ b, B.comp (μ.app b) (R.T.map (η.app b)) = B.id (R.T.obj b) := by
    let lhs : NatTrans R.T R.T := NatTrans.vcomp μ (NatTrans.whiskerLeft R.T η)
    obtain ⟨u, _, hu_uniq⟩ := R.univ R.T R.counit
    have hl : NatTrans.vcomp R.counit (NatTrans.whiskerRight lhs j) = R.counit := by
      refine natTrans_ext fun a => ?_
      have s1 := (B.comp_assoc (R.counit.app a) (μ.app (j.obj a)) (R.T.map (η.app (j.obj a)))).symm
      have s2 := congrArg (fun g => B.comp g (R.T.map (η.app (j.obj a)))) (hμ_app a)
      have s3 := B.comp_assoc (R.counit.app a) (R.T.map (R.counit.app a)) (R.T.map (η.app (j.obj a)))
      have s4 := congrArg (B.comp (R.counit.app a))
        ((R.T.map_comp (R.counit.app a) (η.app (j.obj a))).symm.trans
          ((congrArg R.T.map (hη_app a)).trans (R.T.map_id (j.obj a))))
      have s5 := B.comp_id (R.counit.app a)
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    have hr : NatTrans.vcomp R.counit (NatTrans.whiskerRight (NatTrans.id R.T) j) = R.counit := by
      refine natTrans_ext fun a => B.comp_id _
    have heq : lhs = NatTrans.id R.T := (hu_uniq lhs hl).trans (hu_uniq (NatTrans.id R.T) hr).symm
    intro b
    exact congrArg (fun α => α.app b) heq
  have h_assoc : ∀ b, B.comp (μ.app b) (μ.app (R.T.obj b)) = B.comp (μ.app b) (R.T.map (μ.app b)) := by
    let T3 : CatFunctor B B := CatFunctor.comp R.T (CatFunctor.comp R.T R.T)
    let lhs : NatTrans T3 R.T :=
      { app := fun b => B.comp (μ.app b) (μ.app (R.T.obj b))
        naturality := fun {x y} f => by
          have s1 := (B.comp_assoc (R.T.map f) (μ.app x) (μ.app (R.T.obj x))).symm
          have s2 := congrArg (fun g => B.comp g (μ.app (R.T.obj x))) (μ.naturality f)
          have s3 := B.comp_assoc (μ.app y) (R.T.map (R.T.map f)) (μ.app (R.T.obj x))
          have s4 := congrArg (B.comp (μ.app y)) (μ.naturality (R.T.map f))
          have s5 := (B.comp_assoc (μ.app y) (μ.app (R.T.obj y)) (R.T.map (R.T.map (R.T.map f)))).symm
          exact s1.trans (s2.trans (s3.trans (s4.trans s5))) }
    let rhs : NatTrans T3 R.T :=
      { app := fun b => B.comp (μ.app b) (R.T.map (μ.app b))
        naturality := fun {x y} f => by
          have s1 := (B.comp_assoc (R.T.map f) (μ.app x) (R.T.map (μ.app x))).symm
          have s2 := congrArg (fun g => B.comp g (R.T.map (μ.app x))) (μ.naturality f)
          have s3 := B.comp_assoc (μ.app y) (R.T.map (R.T.map f)) (R.T.map (μ.app x))
          have s4 := congrArg (B.comp (μ.app y))
            ((R.T.map_comp (R.T.map f) (μ.app x)).symm.trans
              ((congrArg R.T.map (μ.naturality f)).trans (R.T.map_comp (μ.app y) (R.T.map (R.T.map f)))))
          have s5 := (B.comp_assoc (μ.app y) (R.T.map (μ.app y)) (R.T.map (R.T.map (R.T.map f)))).symm
          exact s1.trans (s2.trans (s3.trans (s4.trans s5))) }
    let target : NatTrans (CatFunctor.comp T3 j) j :=
      NatTrans.vcomp R.counit (NatTrans.whiskerRight rhs j)
    obtain ⟨u, _, hu_uniq⟩ := R.univ T3 target
    have hl : NatTrans.vcomp R.counit (NatTrans.whiskerRight lhs j) = target := by
      refine natTrans_ext fun a => ?_
      have s1 := (B.comp_assoc (R.counit.app a) (μ.app (j.obj a)) (μ.app (R.T.obj (j.obj a)))).symm
      have s2 := congrArg (fun f => B.comp f (μ.app (R.T.obj (j.obj a)))) (hμ_app a)
      have s3 := B.comp_assoc (R.counit.app a) (R.T.map (R.counit.app a)) (μ.app (R.T.obj (j.obj a)))
      have s4 := congrArg (B.comp (R.counit.app a)) (μ.naturality (R.counit.app a))
      have s5 := (B.comp_assoc (R.counit.app a) (μ.app (j.obj a)) (R.T.map (R.T.map (R.counit.app a)))).symm
      have s6 := congrArg (fun f => B.comp f (R.T.map (R.T.map (R.counit.app a)))) (hμ_app a)
      have s7 := B.comp_assoc (R.counit.app a) (R.T.map (R.counit.app a)) (R.T.map (R.T.map (R.counit.app a)))
      have s8 := congrArg (B.comp (R.counit.app a))
        ((R.T.map_comp (R.counit.app a) (R.T.map (R.counit.app a))).symm.trans
          ((congrArg R.T.map (hμ_app a).symm).trans (R.T.map_comp (R.counit.app a) (μ.app (j.obj a)))))
      have s9 := (B.comp_assoc (R.counit.app a) (R.T.map (R.counit.app a)) (R.T.map (μ.app (j.obj a)))).symm
      have s10 := (congrArg (fun f => B.comp f (R.T.map (μ.app (j.obj a)))) (hμ_app a).symm).trans
        (B.comp_assoc (R.counit.app a) (μ.app (j.obj a)) (R.T.map (μ.app (j.obj a))))
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans s10))))))))
    have heq : lhs = rhs := (hu_uniq lhs hl).trans (hu_uniq rhs rfl).symm
    intro b
    exact congrArg (fun α => α.app b) heq
  -- 4. Package M and canonical comparison lift K : MonadLift j M
  let M : SmallMonad B :=
    { T := R.T
      eta := η
      mu := μ
      left_unit := h_left_unit
      right_unit := h_right_unit
      assoc := h_assoc }
  let K : MonadLift j M :=
    { lift :=
        { obj := fun a =>
            { carrier := j.obj a
              act := R.counit.app a
              unit := hη_app a
              assoc := hμ_app a }
          map := fun f =>
            { hom := j.map f
              comm := R.counit.naturality f }
          map_id := fun a => emAlgHom_ext (j.map_id a)
          map_comp := fun g f => emAlgHom_ext (j.map_comp g f) }
      fac := rfl }
  refine ⟨M, K, rfl, hη_app, ?_⟩
  -- 5. Dubuc–Leinster terminal property for any (S, L : MonadLift j S)
  intro S L
  -- Extract act_a : S.T (j a) → j a from L.fac : emForget S ∘ L.lift = j
  have hobj_eq : ∀ a, (L.lift.obj a).carrier = j.obj a :=
    fun a => congrFun (congrArg CatFunctor.obj L.fac) a
  let actAt : (a : A.Obj) → B.Hom (S.T.obj (j.obj a)) (j.obj a) :=
    fun a => castHom (congrArg S.T.obj (hobj_eq a)) (hobj_eq a) (L.lift.obj a).act
  have hmap_eq : ∀ {a b} (f : A.Hom a b),
      castHom (hobj_eq a) (hobj_eq b) (L.lift.map f).hom = j.map f := by
    intro a b f
    have hstep : ∀ {G : CatFunctor A B} (hG : G = j),
        castHom (congrFun (congrArg CatFunctor.obj hG) a)
          (congrFun (congrArg CatFunctor.obj hG) b) (G.map f) = j.map f := by
      intro G hG; subst hG; rfl
    exact hstep L.fac
  have h_act_nat : ∀ {a b} (f : A.Hom a b),
      B.comp (j.map f) (actAt a) = B.comp (actAt b) (S.T.map (j.map f)) := by
    intro a b f
    have hc := (L.lift.map f).comm
    have hf := hmap_eq f
    -- Eliminate hobj_eq a and hobj_eq b via a general cast lemma
    have hgen : ∀ {x₁ x₂ y₁ y₂ : B.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (ax : B.Hom (S.T.obj x₁) x₁) (ay : B.Hom (S.T.obj y₁) y₁)
        (g : B.Hom x₁ y₁) (g' : B.Hom x₂ y₂),
        B.comp g ax = B.comp ay (S.T.map g) →
        castHom hx hy g = g' →
        B.comp g' (castHom (congrArg S.T.obj hx) hx ax) =
          B.comp (castHom (congrArg S.T.obj hy) hy ay) (S.T.map g') := by
      intro _ _ _ _ hx hy ax ay g g' hcomm hgg'
      subst hx; subst hy; dsimp [castHom] at hgg' ⊢; subst hgg'; exact hcomm
    exact hgen (hobj_eq a) (hobj_eq b) (L.lift.obj a).act (L.lift.obj b).act
      (L.lift.map f).hom (j.map f) hc hf
  have h_act_unit : ∀ a, B.comp (actAt a) (S.eta.app (j.obj a)) = B.id (j.obj a) := by
    intro a
    have hgen : ∀ {x₁ x₂ : B.Obj} (hx : x₁ = x₂) (ax : B.Hom (S.T.obj x₁) x₁),
        B.comp ax (S.eta.app x₁) = B.id x₁ →
        B.comp (castHom (congrArg S.T.obj hx) hx ax) (S.eta.app x₂) = B.id x₂ := by
      intro _ _ hx ax hu; subst hx; exact hu
    exact hgen (hobj_eq a) (L.lift.obj a).act (L.lift.obj a).unit
  have h_act_assoc : ∀ a,
      B.comp (actAt a) (S.mu.app (j.obj a)) = B.comp (actAt a) (S.T.map (actAt a)) := by
    intro a
    have hgen : ∀ {x₁ x₂ : B.Obj} (hx : x₁ = x₂) (ax : B.Hom (S.T.obj x₁) x₁),
        B.comp ax (S.mu.app x₁) = B.comp ax (S.T.map ax) →
        B.comp (castHom (congrArg S.T.obj hx) hx ax) (S.mu.app x₂) =
          B.comp (castHom (congrArg S.T.obj hx) hx ax)
            (S.T.map (castHom (congrArg S.T.obj hx) hx ax)) := by
      intro _ _ hx ax ha; subst hx; exact ha
    exact hgen (hobj_eq a) (L.lift.obj a).act (L.lift.obj a).assoc
  let β : NatTrans (CatFunctor.comp S.T j) j :=
    { app := actAt, naturality := h_act_nat }
  obtain ⟨φNat, hφNat, hφNat_uniq⟩ := R.univ S.T β
  have hφ_app : ∀ a, B.comp (R.counit.app a) (φNat.app (j.obj a)) = actAt a :=
    fun a => congrArg (fun α => α.app a) hφNat
  -- Prove φNat is a monad morphism S ⇒ M
  have hφ_eta : ∀ b, B.comp (φNat.app b) (S.eta.app b) = η.app b := by
    let lhs : NatTrans (CatFunctor.id B) R.T := NatTrans.vcomp φNat S.eta
    have hl : NatTrans.vcomp R.counit (NatTrans.whiskerRight lhs j) = NatTrans.id j :=
      natTrans_ext fun a =>
        (B.comp_assoc (R.counit.app a) (φNat.app (j.obj a)) (S.eta.app (j.obj a))).symm.trans
          ((congrArg (fun f => B.comp f (S.eta.app (j.obj a))) (hφ_app a)).trans (h_act_unit a))
    have heq : lhs = η := hη_uniq lhs hl
    intro b
    exact congrArg (fun α => α.app b) heq
  have hφ_mu : ∀ b,
      B.comp (φNat.app b) (S.mu.app b) =
        B.comp (μ.app b) (B.comp (R.T.map (φNat.app b)) (φNat.app (S.T.obj b))) := by
    let S2 : CatFunctor B B := CatFunctor.comp S.T S.T
    let lhs : NatTrans S2 R.T := NatTrans.vcomp φNat S.mu
    let rhs : NatTrans S2 R.T :=
      { app := fun b => B.comp (μ.app b) (B.comp (R.T.map (φNat.app b)) (φNat.app (S.T.obj b)))
        naturality := fun {x y} f => by
          have s1 := (B.comp_assoc (R.T.map f) (μ.app x)
            (B.comp (R.T.map (φNat.app x)) (φNat.app (S.T.obj x)))).symm
          have s2 := congrArg (fun g => B.comp g (B.comp (R.T.map (φNat.app x)) (φNat.app (S.T.obj x)))) (μ.naturality f)
          have s3 := B.comp_assoc (μ.app y) (R.T.map (R.T.map f))
            (B.comp (R.T.map (φNat.app x)) (φNat.app (S.T.obj x)))
          have s4 := congrArg (B.comp (μ.app y))
            ((B.comp_assoc (R.T.map (R.T.map f)) (R.T.map (φNat.app x)) (φNat.app (S.T.obj x))).symm)
          have s5 := congrArg (B.comp (μ.app y))
            (congrArg (fun g => B.comp g (φNat.app (S.T.obj x)))
              ((R.T.map_comp (R.T.map f) (φNat.app x)).symm.trans
                ((congrArg R.T.map (φNat.naturality f)).trans (R.T.map_comp (φNat.app y) (S.T.map f)))))
          have s6 := congrArg (B.comp (μ.app y))
            (B.comp_assoc (R.T.map (φNat.app y)) (R.T.map (S.T.map f)) (φNat.app (S.T.obj x)))
          have s7 := congrArg (B.comp (μ.app y))
            (congrArg (B.comp (R.T.map (φNat.app y))) (φNat.naturality (S.T.map f)))
          have s8 := congrArg (B.comp (μ.app y))
            ((B.comp_assoc (R.T.map (φNat.app y)) (φNat.app (S.T.obj y)) (S.T.map (S.T.map f))).symm)
          have s9 := (B.comp_assoc (μ.app y)
            (B.comp (R.T.map (φNat.app y)) (φNat.app (S.T.obj y))) (S.T.map (S.T.map f))).symm
          exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9))))))) }
    let target : NatTrans (CatFunctor.comp S2 j) j :=
      NatTrans.vcomp R.counit (NatTrans.whiskerRight lhs j)
    obtain ⟨u, _, hu_uniq⟩ := R.univ S2 target
    have hr : NatTrans.vcomp R.counit (NatTrans.whiskerRight rhs j) = target := by
      refine natTrans_ext fun a => ?_
      have s1 := (B.comp_assoc (R.counit.app a) (μ.app (j.obj a))
        (B.comp (R.T.map (φNat.app (j.obj a))) (φNat.app (S.T.obj (j.obj a))))).symm
      have s2 := congrArg (fun f => B.comp f (B.comp (R.T.map (φNat.app (j.obj a))) (φNat.app (S.T.obj (j.obj a))))) (hμ_app a)
      have s3 := B.comp_assoc (R.counit.app a) (R.T.map (R.counit.app a))
        (B.comp (R.T.map (φNat.app (j.obj a))) (φNat.app (S.T.obj (j.obj a))))
      have s4 := congrArg (B.comp (R.counit.app a))
        ((B.comp_assoc (R.T.map (R.counit.app a)) (R.T.map (φNat.app (j.obj a))) (φNat.app (S.T.obj (j.obj a)))).symm)
      have s5 := congrArg (B.comp (R.counit.app a))
        (congrArg (fun f => B.comp f (φNat.app (S.T.obj (j.obj a))))
          ((R.T.map_comp (R.counit.app a) (φNat.app (j.obj a))).symm.trans (congrArg R.T.map (hφ_app a))))
      have s6 := congrArg (B.comp (R.counit.app a)) (φNat.naturality (actAt a))
      have s7 := (B.comp_assoc (R.counit.app a) (φNat.app (j.obj a)) (S.T.map (actAt a))).symm
      have s8 := (congrArg (fun f => B.comp f (S.T.map (actAt a))) (hφ_app a)).trans (h_act_assoc a).symm
      have s9 := (congrArg (fun f => B.comp f (S.mu.app (j.obj a))) (hφ_app a).symm).trans
        (B.comp_assoc (R.counit.app a) (φNat.app (j.obj a)) (S.mu.app (j.obj a)))
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))))))
    have heq : lhs = rhs := (hu_uniq lhs rfl).trans (hu_uniq rhs hr).symm
    intro b
    exact congrArg (fun α => α.app b) heq
  let φ : MonadMorphism S M := ⟨φNat, hφ_eta, hφ_mu⟩
  refine ⟨φ, ?_, ?_⟩
  · -- CatFunctor.comp (restrictAlg φ) K.lift = L.lift
    have hobj : (CatFunctor.comp (restrictAlg φ) K.lift).obj = L.lift.obj := by
      funext a
      refine emAlgebra_ext (hobj_eq a).symm ?_
      have hinv : ∀ {x₁ x₂ : B.Obj} (hx : x₁ = x₂) (ax : B.Hom (S.T.obj x₁) x₁),
          castHom (congrArg S.T.obj hx.symm) hx.symm (castHom (congrArg S.T.obj hx) hx ax) = ax := by
        intro _ _ hx ax; subst hx; rfl
      exact (congrArg (castHom (congrArg S.T.obj (hobj_eq a).symm) (hobj_eq a).symm) (hφ_app a)).trans
        (hinv (hobj_eq a) (L.lift.obj a).act)
    refine catFunctor_ext hobj fun {a b} f => ?_
    refine emAlgHom_ext ?_
    have hcast_hom : ∀ {X₁ X₂ Y₁ Y₂ : EMAlgebra S} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
        (g : EMAlgHom X₁ Y₁),
        (castHom (C := emAlgCat S) hX hY g).hom =
          castHom (congrArg EMAlgebra.carrier hX) (congrArg EMAlgebra.carrier hY) g.hom := by
      intro _ _ _ _ hX hY g; subst hX; subst hY; rfl
    refine (hcast_hom (congrFun hobj a) (congrFun hobj b) _).trans ?_
    have hinv : ∀ {x₁ x₂ y₁ y₂ : B.Obj} (hx : x₁ = x₂) (hy : y₁ = y₂)
        (g : B.Hom x₁ y₁) (g' : B.Hom x₂ y₂),
        castHom hx hy g = g' → castHom hx.symm hy.symm g' = g := by
      intro _ _ _ _ hx hy g g' h; subst hx; subst hy; exact h.symm
    exact hinv (hobj_eq a) (hobj_eq b) (L.lift.map f).hom (j.map f) (hmap_eq f)
  · -- Uniqueness of φ
    intro ψ hψ
    refine monadMorphism_ext ?_
    refine hφNat_uniq ψ.toNat (natTrans_ext fun a => ?_)
    dsimp [NatTrans.vcomp, NatTrans.whiskerRight, β]
    have hobj_a : ((CatFunctor.comp (restrictAlg ψ) K.lift).obj a) = L.lift.obj a :=
      congrFun (congrArg CatFunctor.obj hψ) a
    have hact_eq : ∀ {X Y : EMAlgebra S} (hXY : X = Y),
        X.act = castHom (congrArg S.T.obj (congrArg EMAlgebra.carrier hXY.symm))
          (congrArg EMAlgebra.carrier hXY.symm) Y.act := by
      intro X Y hXY; subst hXY; rfl
    exact hact_eq hobj_a

end CodensityTerminal

/-! ## Part 2: Adjunction Rule (`F ⊣ j` implies `Ran_j j = j ∘ F`) -/

section AdjunctionRule

private def adjCodensityKan {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) : CodensityKan j where
  T := CatFunctor.comp j F
  counit :=
    { app := fun a => j.map (adj.counit.app a)
      naturality := fun f =>
        (j.map_comp f (adj.counit.app _)).symm.trans <|
          (congrArg j.map (adj.counit.naturality f)).trans <|
          j.map_comp (adj.counit.app _) (F.map (j.map f)) }
  univ G β := by
    let α : NatTrans G (CatFunctor.comp j F) :=
      { app := fun b => B.comp (β.app (F.obj b)) (G.map (adj.unit.app b))
        naturality := fun {b₁ b₂} f => by
          have s1 := (B.comp_assoc (j.map (F.map f)) (β.app (F.obj b₁)) (G.map (adj.unit.app b₁))).symm
          have s2 := congrArg (fun x => B.comp x (G.map (adj.unit.app b₁))) (β.naturality (F.map f))
          have s3 := B.comp_assoc (β.app (F.obj b₂)) (G.map (j.map (F.map f))) (G.map (adj.unit.app b₁))
          have s4 := congrArg (B.comp (β.app (F.obj b₂)))
            ((G.map_comp (j.map (F.map f)) (adj.unit.app b₁)).symm.trans
              ((congrArg G.map (adj.unit.naturality f)).trans (G.map_comp (adj.unit.app b₂) f)))
          have s5 := (B.comp_assoc (β.app (F.obj b₂)) (G.map (adj.unit.app b₂)) (G.map f)).symm
          exact s1.trans (s2.trans (s3.trans (s4.trans s5))) }
    refine ⟨α, ?_, ?_⟩
    · refine natTrans_ext fun a => ?_
      have s1 := (B.comp_assoc (j.map (adj.counit.app a)) (β.app (F.obj (j.obj a))) (G.map (adj.unit.app (j.obj a)))).symm
      have s2 := congrArg (fun x => B.comp x (G.map (adj.unit.app (j.obj a)))) (β.naturality (adj.counit.app a))
      have s3 := B.comp_assoc (β.app a) (G.map (j.map (adj.counit.app a))) (G.map (adj.unit.app (j.obj a)))
      have s4 := congrArg (B.comp (β.app a))
        ((G.map_comp (j.map (adj.counit.app a)) (adj.unit.app (j.obj a))).symm.trans
          ((congrArg G.map (adj.triangle_right a)).trans (G.map_id (j.obj a))))
      have s5 := B.comp_id (β.app a)
      exact s1.trans (s2.trans (s3.trans (s4.trans s5)))
    · intro α' hα'
      have hα'_app : ∀ a, B.comp (j.map (adj.counit.app a)) (α'.app (j.obj a)) = β.app a :=
        fun a => congrArg (fun γ => γ.app a) hα'
      refine natTrans_ext fun b => ?_
      have s1 := (B.id_comp (α'.app b)).symm
      have s2 := congrArg (fun x => B.comp x (α'.app b))
        ((j.map_id (F.obj b)).symm.trans
          ((congrArg j.map (adj.triangle_left b).symm).trans
            (j.map_comp (adj.counit.app (F.obj b)) (F.map (adj.unit.app b)))))
      have s3 := B.comp_assoc (j.map (adj.counit.app (F.obj b))) (j.map (F.map (adj.unit.app b))) (α'.app b)
      have s4 := congrArg (B.comp (j.map (adj.counit.app (F.obj b)))) (α'.naturality (adj.unit.app b))
      have s5 := (B.comp_assoc (j.map (adj.counit.app (F.obj b))) (α'.app (j.obj (F.obj b))) (G.map (adj.unit.app b))).symm
      have s6 := congrArg (fun x => B.comp x (G.map (adj.unit.app b))) (hα'_app (F.obj b))
      exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans s6))))

private theorem adj_codensity_rule {A B : SmallCat} {F : CatFunctor B A} {j : CatFunctor A B}
    (adj : SmallAdjunction F j) :
    ∃ (R : CodensityKan j) (hT : R.T = CatFunctor.comp j F),
      (∀ a, castHom (congrArg (fun G => G.obj (j.obj a)) hT) rfl (R.counit.app a) =
        j.map (adj.counit.app a)) ∧
      (∀ (M : SmallMonad B) (hMT : M.T = CatFunctor.comp j F),
        (∀ a, B.comp (j.map (adj.counit.app a))
          (castHom rfl (congrArg (fun G => G.obj (j.obj a)) hMT) (M.eta.app (j.obj a))) =
          B.id (j.obj a)) →
        (∀ a, B.comp (j.map (adj.counit.app a))
          (castHom (congrArg (fun G => G.obj (G.obj (j.obj a))) hMT)
            (congrArg (fun G => G.obj (j.obj a)) hMT) (M.mu.app (j.obj a))) =
          B.comp (j.map (adj.counit.app a)) (j.map (F.map (j.map (adj.counit.app a))))) →
        M = adjMonad adj) := by
  let R := adjCodensityKan adj
  refine ⟨R, rfl, fun _ => rfl, ?_⟩
  intro M hMT hη hμ
  cases M with | mk MT Mη Mμ Mlu Mru Massoc =>
  dsimp only at hMT hη hμ
  subst hMT
  dsimp only [castHom] at hη hμ
  refine smallMonad_ext rfl ?_ ?_
  · obtain ⟨u, _, hu_uniq⟩ := R.univ (CatFunctor.id B) (NatTrans.id j)
    have h1 : NatTrans.vcomp R.counit (NatTrans.whiskerRight Mη j) = NatTrans.id j :=
      natTrans_ext hη
    have h2 : NatTrans.vcomp R.counit (NatTrans.whiskerRight (adjMonad adj).eta j) = NatTrans.id j :=
      natTrans_ext fun a => adj.triangle_right a
    have heq : Mη = (adjMonad adj).eta := (hu_uniq Mη h1).trans (hu_uniq _ h2).symm
    intro b; exact congrArg (fun α => α.app b) heq
  · let tgt : NatTrans (CatFunctor.comp (CatFunctor.comp R.T R.T) j) j :=
      NatTrans.vcomp R.counit (NatTrans.whiskerRight (adjMonad adj).mu j)
    obtain ⟨u, _, hu_uniq⟩ := R.univ (CatFunctor.comp R.T R.T) tgt
    have h1 : NatTrans.vcomp R.counit (NatTrans.whiskerRight Mμ j) = tgt := by
      refine natTrans_ext fun a => ?_
      have hnat : A.comp (adj.counit.app a) (F.map (j.map (adj.counit.app a))) =
          A.comp (adj.counit.app a) (adj.counit.app (F.obj (j.obj a))) :=
        (adj.counit.naturality (adj.counit.app a)).symm
      exact (hμ a).trans <|
        (j.map_comp _ _).symm.trans <|
          (congrArg j.map hnat).trans <|
            j.map_comp _ _
    have heq : Mμ = (adjMonad adj).mu := (hu_uniq Mμ h1).trans (hu_uniq _ rfl).symm
    intro b; exact congrArg (fun α => α.app b) heq

end AdjunctionRule

/-! ## Part 3: Density Rule (`IsDense j` implies `Alg(T_j) ≅ B`) -/

section DensityRule

private def idMonad (B : SmallCat) : SmallMonad B where
  T := CatFunctor.id B
  eta := NatTrans.id (CatFunctor.id B)
  mu := NatTrans.id (CatFunctor.id B)
  left_unit b := B.id_comp (B.id b)
  right_unit b := B.id_comp (B.id b)
  assoc _ := rfl

private def emAlgIdInv (B : SmallCat) : CatFunctor B (emAlgCat (idMonad B)) where
  obj b :=
    { carrier := b
      act := B.id b
      unit := B.id_comp (B.id b)
      assoc := rfl }
  map f :=
    { hom := f
      comm := (B.comp_id f).trans (B.id_comp f).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

private def emAlgIdMonadIso (B : SmallCat) : CatIso (emAlgCat (idMonad B)) B where
  toFun := emForget (idMonad B)
  invFun := emAlgIdInv B
  left_inv := by
    have hobj : (CatFunctor.comp (emAlgIdInv B) (emForget (idMonad B))).obj =
        (CatFunctor.id (emAlgCat (idMonad B))).obj := by
      funext X
      refine emAlgebra_ext rfl ?_
      have hu : B.comp X.act (B.id X.carrier) = B.id X.carrier := X.unit
      exact hu.symm.trans (B.comp_id X.act)
    refine catFunctor_ext hobj fun {X Y} f => ?_
    refine emAlgHom_ext ?_
    have hcast_hom : ∀ {X₁ X₂ Y₁ Y₂ : EMAlgebra (idMonad B)} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
        (g : EMAlgHom X₁ Y₁),
        (castHom (C := emAlgCat (idMonad B)) hX hY g).hom =
          castHom (congrArg EMAlgebra.carrier hX) (congrArg EMAlgebra.carrier hY) g.hom := by
      intro _ _ _ _ hX hY g; subst hX; subst hY; rfl
    exact (hcast_hom (congrFun hobj X) (congrFun hobj Y) _).trans rfl
  right_inv := rfl

private theorem dense_codensity_rule {A B : SmallCat} {j : CatFunctor A B}
    (hd : IsDense j) :
    ∃ (R : CodensityKan j) (M : SmallMonad B),
      R.T = CatFunctor.id B ∧ M.T = CatFunctor.id B ∧
      Nonempty (CatIso (emAlgCat M) B) :=
  ⟨⟨CatFunctor.id B, NatTrans.id j, hd⟩, idMonad B, rfl, rfl, ⟨emAlgIdMonadIso B⟩⟩

end DensityRule

/-! ## Part 4: Pointwise `Type` Witness (`Cont Bool = Ran_j j`) -/

section ContWitness

private theorem typeNat_ext {F G : TypeFunctor} {α β : TypeNat F G}
    (h : ∀ X x, α.app X x = β.app X x) : α = β := by
  cases α with | mk app₁ _ =>
  cases β with | mk app₂ _ =>
  have ha : app₁ = app₂ := funext fun X => funext fun x => h X x
  subst ha; rfl

private def contBoolUniv (F : TypeFunctor) :
    TypeNat F (contFunctor Bool) ≃ (F.obj Bool → Bool) where
  toFun α y := α.app Bool y id
  invFun β :=
    { app := fun _ y k => β (F.map k y)
      naturality := fun f y => by
        funext k
        dsimp [contFunctor]
        exact congrArg β (F.map_comp k f y) }
  left_inv α := typeNat_ext fun X x => by
    funext k
    have hn := congrFun (α.naturality k x) id
    dsimp [contFunctor] at hn
    exact hn.symm
  right_inv β := by
    funext y
    exact congrArg β (F.map_id y)

private theorem contBool_non_identity :
    ∃ Φ : (contFunctor Bool).obj Bool, ∀ b : Bool, (fun k => k b) ≠ Φ := by
  refine ⟨fun _ => true, fun b h => ?_⟩
  have hval := congrFun h (fun _ => false)
  exact Bool.noConfusion hval

end ContWitness

/-! ## Part 5: Positive and Negative Small-Category Witnesses -/

section ConcreteWitnesses

/-- Left adjoint `F : arrowCat → unitCat` to `trueInclFunctor : unitCat ↪ arrowCat`. -/
private def arrowToUnit : CatFunctor arrowCat unitCat where
  obj _ := ()
  map _ := ()
  map_id _ := rfl
  map_comp _ _ := rfl

private def trueInclAdj : SmallAdjunction arrowToUnit trueInclFunctor where
  unit :=
    { app := fun _ => ⟨Or.inr rfl⟩
      naturality := fun _ => rfl }
  counit :=
    { app := fun _ => ()
      naturality := fun _ => rfl }
  triangle_left _ := rfl
  triangle_right _ := rfl

private theorem trueIncl_positive_witness :
    ∃ (R : CodensityKan trueInclFunctor) (M : SmallMonad arrowCat),
      M.T = R.T ∧ M.T ≠ CatFunctor.id arrowCat ∧
      Nonempty (CatIso (emAlgCat M) unitCat) := by
  let R := adjCodensityKan trueInclAdj
  let M := adjMonad trueInclAdj
  refine ⟨R, M, rfl, ?_, ?_⟩
  · intro h
    have hfalse : M.T.obj false = (CatFunctor.id arrowCat).obj false :=
      congrFun (congrArg CatFunctor.obj h) false
    exact Bool.noConfusion hfalse
  · have hcarrier_true : ∀ (X : EMAlgebra M), X.carrier = true := by
      intro X
      cases hc : X.carrier
      · have hact := X.act.down
        rw [hc] at hact
        rcases hact with h | h <;> exact Bool.noConfusion h
      · rfl
    have harrow_sub : ∀ {x y : Bool} (u v : arrowCat.Hom x y), u = v := by
      intro _ _ u v; cases u; cases v; rfl
    let toU : CatFunctor (emAlgCat M) unitCat :=
      { obj := fun _ => (), map := fun _ => (), map_id := fun _ => rfl, map_comp := fun _ _ => rfl }
    let fromU : CatFunctor unitCat (emAlgCat M) :=
      { obj := fun _ =>
          { carrier := true, act := ⟨Or.inr rfl⟩, unit := rfl, assoc := rfl }
        map := fun _ => { hom := ⟨Or.inr rfl⟩, comm := rfl }
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    refine ⟨⟨toU, fromU, ?_, ?_⟩⟩
    · have hobj : (CatFunctor.comp fromU toU).obj = (CatFunctor.id (emAlgCat M)).obj := by
        funext X
        refine emAlgebra_ext (hcarrier_true X).symm ?_
        exact harrow_sub _ _
      refine catFunctor_ext hobj fun {X Y} f => emAlgHom_ext (harrow_sub _ _)
    · rfl

private theorem collapse_negative_witness :
    IsDense collapseFunctor ∧
      ∃ (M : SmallMonad unitCat),
        M.T = CatFunctor.id unitCat ∧
        Nonempty (CatIso (emAlgCat M) unitCat) ∧
        IsEmpty (CatIso (emAlgCat M) arrowCat) := by
  have hd : IsDense collapseFunctor := by
    intro F β
    refine ⟨{ app := fun _ => (), naturality := fun _ => rfl }, ?_, ?_⟩
    · exact natTrans_ext fun _ => rfl
    · intro α _; exact natTrans_ext fun _ => rfl
  refine ⟨hd, idMonad unitCat, rfl, ⟨emAlgIdMonadIso unitCat⟩, ?_⟩
  refine ⟨fun iso => ?_⟩
  have heq : iso.invFun.obj false = iso.invFun.obj true :=
    emAlgebra_ext rfl rfl
  have h1 : iso.toFun.obj (iso.invFun.obj false) = false :=
    congrFun (congrArg CatFunctor.obj iso.right_inv) false
  have h2 : iso.toFun.obj (iso.invFun.obj true) = true :=
    congrFun (congrArg CatFunctor.obj iso.right_inv) true
  have hft : false = true := h1.symm.trans ((congrArg iso.toFun.obj heq).trans h2)
  exact Bool.noConfusion hft

end ConcreteWitnesses

end OMA.P_mo_315180

/-! ## Final Theorem Binding (`OMA.solution`) -/

theorem OMA.solution : type_of% @OMA.S_mo_315180.main :=
  ⟨fun R => OMA.P_mo_315180.codensity_monad_and_terminal R,
   fun adj => OMA.P_mo_315180.adj_codensity_rule adj,
   fun hd => OMA.P_mo_315180.dense_codensity_rule hd,
   ⟨fun F => ⟨OMA.P_mo_315180.contBoolUniv F⟩, OMA.P_mo_315180.contBool_non_identity⟩,
   OMA.P_mo_315180.trueIncl_positive_witness,
   OMA.P_mo_315180.collapse_negative_witness⟩
