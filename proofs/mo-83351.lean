import OMAStatements.S_mo_83351

namespace OMA.S_mo_83351

/-! ### Basic Helpers -/

private lemma eq_toZeroMap {r : Nat} (σ : SimplexMap r 0) : σ = toZeroMap r := by
  cases σ
  simp only [toZeroMap]
  congr
  funext i
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (by omega)))

private lemma toZeroMap_zero : toZeroMap 0 = SimplexMap.id 0 := by
  simp only [toZeroMap, SimplexMap.id]
  congr; funext i
  exact Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm

private lemma toZeroMap_comp {m n : Nat} (σ : SimplexMap m n) :
    SimplexMap.comp (toZeroMap n) σ = toZeroMap m := rfl

private lemma comp0_id_left.{u} (C : SimpCat.{u}) {X Y : C.Obj} (f : (C.Hom X Y).obj 0) :
    C.comp0 (C.id Y) f = f := by
  have h := C.id_comp 0 f
  rw [toZeroMap_zero, (C.Hom Y Y).map_id] at h
  exact h

private lemma comp0_id_right.{u} (C : SimpCat.{u}) {X Y : C.Obj} (f : (C.Hom X Y).obj 0) :
    C.comp0 f (C.id X) = f := by
  have h := C.comp_id 0 f
  rw [toZeroMap_zero, (C.Hom X X).map_id] at h
  exact h

private lemma comp0_assoc.{u} (C : SimpCat.{u}) {W X Y Z : C.Obj}
    (h : (C.Hom Y Z).obj 0) (g : (C.Hom X Y).obj 0) (f : (C.Hom W X).obj 0) :
    C.comp0 (C.comp0 h g) f = C.comp0 h (C.comp0 g f) :=
  C.comp_assoc 0 h g f

private lemma ssetHom_ext {A B : SSet} {f g : SSetHom A B}
    (h : ∀ q x, f.toFun q x = g.toFun q x) : f = g := by
  cases f; cases g; dsimp only at h
  have hf : _ = _ := funext fun q => funext fun x => h q x
  subst hf; rfl

private lemma simpPShHom_ext.{u} {C : SimpCat.{u}} {F G : SimpPSh C} {α β : SimpPShHom F G}
    (h : ∀ X q x, α.toFun X q x = β.toFun X q x) : α = β := by
  cases α; cases β; dsimp only at h
  have hf : _ = _ := funext fun X => funext fun q => funext fun x => h X q x
  subst hf; rfl

private lemma pshMapSimplex_ext.{u} {C : SimpCat.{u}} {F G : SimpPSh C} {q : Nat}
    {η₁ η₂ : PShMapSimplex F G q}
    (h : ∀ X r x σ, η₁.toFun X r x σ = η₂.toFun X r x σ) : η₁ = η₂ := by
  cases η₁; cases η₂; dsimp only at h
  have hf : _ = _ := funext fun X => funext fun r => funext fun x => funext fun σ => h X r x σ
  subst hf; rfl

private lemma matchFam_ext.{u} {C : SimpCat.{u}} {F : SimpPSh C} {U : C.Obj} {S : Sieve C U} {q : Nat}
    {m₁ m₂ : MatchFam F S q}
    (h : ∀ {V : C.Obj} (f : (C.Hom V U).obj 0) (hf : S.mem f), m₁.val f hf = m₂.val f hf) :
    m₁ = m₂ := by
  cases m₁ with
  | mk v1 c1 =>
    cases m₂ with
    | mk v2 c2 =>
      dsimp only at h
      have hv : @v1 = @v2 := funext fun V => funext fun f => funext fun hf => h f hf
      subst hv; rfl

private lemma sieve_ext.{u} {C : SimpCat.{u}} {U : C.Obj} {S₁ S₂ : Sieve C U}
    (h : ∀ {V : C.Obj} (f : (C.Hom V U).obj 0), S₁.mem f ↔ S₂.mem f) : S₁ = S₂ := by
  cases S₁ with
  | mk m1 c1 =>
    cases S₂ with
    | mk m2 c2 =>
      dsimp only at h
      have hm : @m1 = @m2 := funext fun V => funext fun f => propext (h f)
      subst hm; rfl

private lemma pullbackSieve_id.{u} {C : SimpCat.{u}} {U : C.Obj} (S : Sieve C U) :
    pullbackSieve S (C.id U) = S :=
  sieve_ext fun f => by dsimp only [pullbackSieve]; rw [comp0_id_left]

private lemma pullbackSieve_comp.{u} {C : SimpCat.{u}} {U V W : C.Obj}
    (S : Sieve C U) (f : (C.Hom V U).obj 0) (g : (C.Hom W V).obj 0) :
    pullbackSieve (pullbackSieve S f) g = pullbackSieve S (C.comp0 f g) :=
  sieve_ext fun h => by dsimp only [pullbackSieve]; rw [comp0_assoc]

/-! ### Part 1: Canonical Topology `canTopology` -/

private lemma sieveDescent_of_mem_id.{u} {C : SimpCat.{u}} (F : SimpPSh C) {U : C.Obj}
    (S : Sieve C U) (hid : S.mem (C.id U)) : IsSieveDescent F S := by
  intro q m
  refine ⟨m.val (C.id U) hid, ?_, ?_⟩
  · apply matchFam_ext
    intro V g hg
    dsimp only [resToMatch]
    rw [m.compat (C.id U) hid g]
    have hcomp : C.comp0 (C.id U) g = g := comp0_id_left C g
    have hval : ∀ (f₁ f₂ : (C.Hom V U).obj 0) (hf₁ : S.mem f₁) (hf₂ : S.mem f₂),
        f₁ = f₂ → m.val f₁ hf₁ = m.val f₂ hf₂ := by
      intro f₁ f₂ hf₁ hf₂ h; subst h; rfl
    exact hval _ _ _ _ hcomp
  · intro x' hx'
    have h1 := congrArg (fun k : MatchFam F S q => k.val (C.id U) hid) hx'
    dsimp only [resToMatch] at h1
    rw [F.act_id] at h1
    exact h1

private def restrictMatchFam.{u} {C : SimpCat.{u}} {F : SimpPSh C} {U V : C.Obj}
    {S : Sieve C U} {q : Nat} (m : MatchFam F S q) (f : (C.Hom V U).obj 0) :
    MatchFam F (pullbackSieve S f) q where
  val := fun g hg => m.val (C.comp0 f g) hg
  compat := fun {W V'} g hg h => by
    rw [m.compat (C.comp0 f g) hg h]
    have hcomp : C.comp0 (C.comp0 f g) h = C.comp0 f (C.comp0 g h) := comp0_assoc C f g h
    have hval : ∀ (f₁ f₂ : (C.Hom W U).obj 0) (hf₁ : S.mem f₁) (hf₂ : S.mem f₂),
        f₁ = f₂ → m.val f₁ hf₁ = m.val f₂ hf₂ := by
      intro f₁ f₂ hf₁ hf₂ h; subst h; rfl
    exact hval _ _ _ _ hcomp

private lemma resToMatch_restrict.{u} {C : SimpCat.{u}} (F : SimpPSh C) {U V : C.Obj}
    (S : Sieve C U) (q : Nat) (x : (F.obj U).obj q) (f : (C.Hom V U).obj 0) :
    resToMatch F (pullbackSieve S f) q (F.act q ((C.Hom V U).map (toZeroMap q) f) x) =
      restrictMatchFam (resToMatch F S q x) f := by
  apply matchFam_ext
  intro W g hg
  dsimp only [resToMatch, restrictMatchFam]
  rw [← F.act_comp]
  have h := C.comp.nat (toZeroMap q) (f, g)
  exact congrArg (fun k => F.act q k x) h

private def canTopology.{u} (C : SimpCat.{u}) : GrothendieckTopology C where
  cov := CanCov C
  max_mem := fun U _ f W => sieveDescent_of_mem_id (simpYoneda C W) (pullbackSieve (maxSieve C U) f) trivial
  stable := fun S f hS _ g W => by
    rw [pullbackSieve_comp]
    exact hS (C.comp0 f g) W
  trans := fun {U} S R hS hR V f W => by
    let F := simpYoneda C W
    intro q m
    -- For each g : T → V in pullbackSieve S f, get unique amalgamation a(g) of restrictMatchFam m g
    have hAmalg : ∀ {T : C.Obj} (g : (C.Hom T V).obj 0) (hg : (pullbackSieve S f).mem g),
        ∃ a : (F.obj T).obj q,
          resToMatch F (pullbackSieve (pullbackSieve R f) g) q a = restrictMatchFam m g ∧
          ∀ a', resToMatch F (pullbackSieve (pullbackSieve R f) g) q a' = restrictMatchFam m g → a' = a := by
      intro T g hg
      have hd := hR (C.comp0 f g) hg (C.id T) W
      rw [pullbackSieve_id, ← pullbackSieve_comp] at hd
      exact hd q (restrictMatchFam m g)
    let aVal : ∀ {T : C.Obj} (g : (C.Hom T V).obj 0), (pullbackSieve S f).mem g → (F.obj T).obj q :=
      fun g hg => Classical.choose (hAmalg g hg)
    have haSpec : ∀ {T : C.Obj} (g : (C.Hom T V).obj 0) (hg : (pullbackSieve S f).mem g),
        resToMatch F (pullbackSieve (pullbackSieve R f) g) q (aVal g hg) = restrictMatchFam m g :=
      fun g hg => (Classical.choose_spec (hAmalg g hg)).1
    have haUniq : ∀ {T : C.Obj} (g : (C.Hom T V).obj 0) (hg : (pullbackSieve S f).mem g)
        (a' : (F.obj T).obj q),
        resToMatch F (pullbackSieve (pullbackSieve R f) g) q a' = restrictMatchFam m g → a' = aVal g hg :=
      fun g hg => (Classical.choose_spec (hAmalg g hg)).2
    let mS : MatchFam F (pullbackSieve S f) q :=
      { val := fun g hg => aVal g hg
        compat := fun {Z T} g hg k => by
          apply haUniq (C.comp0 g k) ((pullbackSieve S f).closed g k hg)
          apply matchFam_ext
          intro Y r hr
          dsimp only [resToMatch, restrictMatchFam]
          rw [← F.act_comp]
          have hnat := C.comp.nat (toZeroMap q) (k, r)
          have h1 : F.act q (C.comp.toFun q ((C.Hom Z T).map (toZeroMap q) k, (C.Hom Y Z).map (toZeroMap q) r)) (aVal g hg) =
              F.act q ((C.Hom Y T).map (toZeroMap q) (C.comp0 k r)) (aVal g hg) :=
            congrArg (fun u => F.act q u (aVal g hg)) hnat
          rw [h1]
          have hmem : (pullbackSieve (pullbackSieve R f) g).mem (C.comp0 k r) := by
            dsimp only [pullbackSieve] at hr ⊢
            rw [← comp0_assoc C g k r]
            exact hr
          have ha := congrArg (fun u : MatchFam F (pullbackSieve (pullbackSieve R f) g) q =>
            u.val (C.comp0 k r) hmem) (haSpec g hg)
          dsimp only [resToMatch, restrictMatchFam] at ha
          rw [ha]
          have hcomp : C.comp0 g (C.comp0 k r) = C.comp0 (C.comp0 g k) r := (comp0_assoc C g k r).symm
          have hval : ∀ (f₁ f₂ : (C.Hom Y V).obj 0) (hf₁ : (pullbackSieve R f).mem f₁)
              (hf₂ : (pullbackSieve R f).mem f₂), f₁ = f₂ → m.val f₁ hf₁ = m.val f₂ hf₂ := by
            intro f₁ f₂ hf₁ hf₂ h; subst h; rfl
          exact hval _ _ _ _ hcomp }
    rcases hS f W q mS with ⟨x, hx, hxUniq⟩
    refine ⟨x, ?_, ?_⟩
    · apply matchFam_ext
      intro T h hh
      dsimp only [resToMatch]
      have hdS := hS (C.comp0 f h) W q (resToMatch F (pullbackSieve S (C.comp0 f h)) q (m.val h hh))
      rcases hdS with ⟨y, hy, hyUniq⟩
      have hEq1 : m.val h hh = y := hyUniq (m.val h hh) rfl
      have hEq2 : F.act q ((C.Hom T V).map (toZeroMap q) h) x = y := by
        apply hyUniq
        apply matchFam_ext
        intro Z k hk
        dsimp only [resToMatch]
        rw [← F.act_comp]
        have hnat := C.comp.nat (toZeroMap q) (h, k)
        have hact : F.act q (C.comp.toFun q ((C.Hom T V).map (toZeroMap q) h, (C.Hom Z T).map (toZeroMap q) k)) x =
            F.act q ((C.Hom Z V).map (toZeroMap q) (C.comp0 h k)) x :=
          congrArg (fun u => F.act q u x) hnat
        rw [hact]
        have hhk : (pullbackSieve S f).mem (C.comp0 h k) := by
          dsimp only [pullbackSieve] at hk ⊢
          rw [← comp0_assoc]
          exact hk
        have hx_hk := congrArg (fun u : MatchFam F (pullbackSieve S f) q => u.val (C.comp0 h k) hhk) hx
        dsimp only [resToMatch, mS] at hx_hk
        rw [hx_hk, m.compat h hh k]
        have hmem_id : (pullbackSieve (pullbackSieve R f) (C.comp0 h k)).mem (C.id Z) := by
          dsimp only [pullbackSieve]
          rw [comp0_id_right]
          exact (pullbackSieve R f).closed h k hh
        have ha_id := congrArg (fun u : MatchFam F (pullbackSieve (pullbackSieve R f) (C.comp0 h k)) q =>
          u.val (C.id Z) hmem_id) (haSpec (C.comp0 h k) hhk)
        dsimp only [resToMatch, restrictMatchFam] at ha_id
        rw [F.act_id] at ha_id
        rw [ha_id]
        have hcomp : C.comp0 (C.comp0 h k) (C.id Z) = C.comp0 h k := comp0_id_right C (C.comp0 h k)
        have hval : ∀ (f₁ f₂ : (C.Hom Z V).obj 0) (hf₁ : (pullbackSieve R f).mem f₁)
            (hf₂ : (pullbackSieve R f).mem f₂), f₁ = f₂ → m.val f₁ hf₁ = m.val f₂ hf₂ := by
          intro f₁ f₂ hf₁ hf₂ h; subst h; rfl
        exact hval _ _ _ _ hcomp
      exact hEq2.trans hEq1.symm
    · intro x' hx'
      apply hxUniq
      apply matchFam_ext
      intro T g hg
      dsimp only [resToMatch, mS]
      apply haUniq g hg
      rw [resToMatch_restrict, hx']

private lemma part1_univ.{u} (C : SimpCat.{u}) :
    ∃ (J_can : GrothendieckTopology C),
      (∀ U S, J_can.cov U S ↔ CanCov C U S) ∧
      (∀ W : C.Obj, IsSimpSheaf J_can (simpYoneda C W)) ∧
      (∀ (J : GrothendieckTopology C),
        (∀ W : C.Obj, IsSimpSheaf J (simpYoneda C W)) ↔
        (∀ U S, J.cov U S → J_can.cov U S)) := by
  refine ⟨canTopology C, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro W U S hS
    have hd := hS (C.id U) W
    rw [pullbackSieve_id] at hd
    exact hd
  · intro J
    constructor
    · intro hSub U S hCov V f W
      exact hSub W V (pullbackSieve S f) (J.stable S f hCov)
    · intro hLe W U S hCov
      have hd := (hLe U S hCov) (C.id U) W
      rw [pullbackSieve_id] at hd
      exact hd

/-! ### Part 2: Simplicial Yoneda Lemma -/

private def yonedaTo {C : SimpCat.{0}} (W : C.Obj) (F : SimpPSh C) :
    SSetHom (pshMapSSet (simpYoneda C W) F) (F.obj W) where
  toFun := fun q η => η.toFun W q ((C.Hom W W).map (toZeroMap q) (C.id W)) (SimplexMap.id q)
  nat := fun {m n} σ η => by
    dsimp only [pshMapSSet]
    have h := η.nat_simp W σ ((C.Hom W W).map (toZeroMap n) (C.id W)) (SimplexMap.id n)
    dsimp only [simpYoneda] at h
    rw [← (C.Hom W W).map_comp] at h
    exact h

private def yonedaFrom {C : SimpCat.{0}} (W : C.Obj) (F : SimpPSh C) :
    SSetHom (F.obj W) (pshMapSSet (simpYoneda C W) F) where
  toFun := fun q x =>
    { toFun := fun _ r f σ => F.act r f ((F.obj W).map σ x)
      nat_simp := fun _ τ f σ => by
        dsimp only [simpYoneda]
        rw [(F.obj W).map_comp σ τ x]
        exact F.act_nat τ f ((F.obj W).map σ x)
      nat_act := fun r g f σ => by
        dsimp only [simpYoneda]
        exact F.act_comp r f g ((F.obj W).map σ x) }
  nat := fun σ x => by
    dsimp only [pshMapSSet]
    apply pshMapSimplex_ext
    intro X r f τ
    exact congrArg (fun z => F.act r f z) ((F.obj W).map_comp σ τ x).symm

private lemma yoneda_to_from {C : SimpCat.{0}} (W : C.Obj) (F : SimpPSh C) :
    SSetHom.comp (yonedaTo W F) (yonedaFrom W F) = SSetHom.id (F.obj W) := by
  apply ssetHom_ext
  intro q x
  dsimp only [SSetHom.comp, SSetHom.id, yonedaTo, yonedaFrom]
  rw [(F.obj W).map_id, F.act_id]

private lemma yoneda_from_to {C : SimpCat.{0}} (W : C.Obj) (F : SimpPSh C) :
    SSetHom.comp (yonedaFrom W F) (yonedaTo W F) = SSetHom.id (pshMapSSet (simpYoneda C W) F) := by
  apply ssetHom_ext
  intro q η
  dsimp only [SSetHom.comp, SSetHom.id, yonedaTo, yonedaFrom]
  apply pshMapSimplex_ext
  intro X r f σ
  dsimp only
  have h1 := η.nat_simp W σ ((C.Hom W W).map (toZeroMap q) (C.id W)) (SimplexMap.id q)
  dsimp only [simpYoneda] at h1
  rw [← (C.Hom W W).map_comp] at h1
  have h2 := η.nat_act r f ((C.Hom W W).map (toZeroMap r) (C.id W)) σ
  dsimp only [simpYoneda] at h2
  exact (congrArg (F.act r f) h1.symm).trans
    (h2.symm.trans (congrArg (fun u => η.toFun X r u σ) (C.id_comp r f)))

private lemma part2 (C : SimpCat.{0}) (W : C.Obj) (F : SimpPSh C) :
    SSetIso (pshMapSSet (simpYoneda C W) F) (F.obj W) :=
  ⟨yonedaTo W F, yonedaFrom W F, yoneda_from_to W F, yoneda_to_from W F⟩

/-! ### Part 3: Big-Site Equivalence `Sh_{J_can}(E) ≃ E` -/

/-- Canonical 0-morphism `genRep G g r → X` corresponding to `x ∈ (X.obj g).obj r`. -/
private def elemMor (G : SmallCat) (X : (simpPShCat G).Obj) (g : G.Obj) (r : Nat)
    (x : (X.obj g).obj r) : ((simpPShCat G).Hom (genRep G g r) X).obj 0 :=
  PShMapSimplex.mk
    (fun _ k p _ => X.act k p.1 ((X.obj g).map p.2 x))
    (fun _ τ p _ => by
      dsimp only [genRep, tensorSimplex, prodSSet, simpYoneda, smallCatToSimp, constSSet, stdSimplex]
      rw [(X.obj g).map_comp p.2 τ x]
      exact X.act_nat τ p.1 ((X.obj g).map p.2 x))
    (fun k h p _ => by
      dsimp only [genRep, tensorSimplex, prodSSet, simpYoneda, smallCatToSimp, constSSet, stdSimplex]
      exact X.act_comp k p.1 h ((X.obj g).map p.2 x))

/-- 0-morphism `genRep G g m → genRep G g n` induced by `τ : SimplexMap m n`. -/
private def genRepSimpMor (G : SmallCat) (g : G.Obj) {m n : Nat} (τ : SimplexMap m n) :
    ((simpPShCat G).Hom (genRep G g m) (genRep G g n)).obj 0 :=
  PShMapSimplex.mk
    (fun _ _ p _ => (p.1, SimplexMap.comp τ p.2))
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)

/-- 0-morphism `genRep G g₁ r → genRep G g₂ r` induced by `h : G.Hom g₁ g₂`. -/
private def genRepObjMor (G : SmallCat) {g₁ g₂ : G.Obj} (r : Nat) (h : G.Hom g₁ g₂) :
    ((simpPShCat G).Hom (genRep G g₁ r) (genRep G g₂ r)).obj 0 :=
  PShMapSimplex.mk
    (fun _ _ p _ => (G.comp h p.1, p.2))
    (fun _ _ _ _ => rfl)
    (fun _ k p _ => Prod.ext (G.comp_assoc h p.1 k).symm rfl)

private lemma repSieve_canCov (G : SmallCat) (X : (simpPShCat G).Obj) :
    CanCov (simpPShCat G) X (repSieve G X) := by
  intro T f W q m
  have helemMem : ∀ (g : G.Obj) (r : Nat) (x : (T.obj g).obj r),
      (pullbackSieve (repSieve G X) f).mem (elemMor G T g r x) := by
    intro g r x
    exact ⟨g, r, (simpPShCat G).comp0 f (elemMor G T g r x), (simpPShCat G).id _,
      comp0_id_right (simpPShCat G) _⟩
  let η : PShMapSimplex T W q :=
    { toFun := fun g r x σ =>
        (m.val (elemMor G T g r x) (helemMem g r x)).toFun g r (G.id g, SimplexMap.id r) σ
      nat_simp := fun {m' n'} g τ x σ => by
        have hcomp : (simpPShCat G).comp0 (elemMor G T g n' x) (genRepSimpMor G g τ) =
            elemMor G T g m' ((T.obj g).map τ x) := by
          apply pshMapSimplex_ext
          intro g' k p _
          dsimp only [SimpCat.comp0, simpPShCat, elemMor, genRepSimpMor]
          rw [(T.obj g).map_comp τ p.2 x]
        have hcompat := m.compat (elemMor G T g n' x) (helemMem g n' x) (genRepSimpMor G g τ)
        have hval : m.val ((simpPShCat G).comp0 (elemMor G T g n' x) (genRepSimpMor G g τ))
            ((pullbackSieve (repSieve G X) f).closed _ _ (helemMem g n' x)) =
            m.val (elemMor G T g m' ((T.obj g).map τ x)) (helemMem g m' ((T.obj g).map τ x)) := by
          have haux : ∀ (u₁ u₂ : ((simpPShCat G).Hom (genRep G g m') T).obj 0)
              (h₁ : (pullbackSieve (repSieve G X) f).mem u₁)
              (h₂ : (pullbackSieve (repSieve G X) f).mem u₂),
              u₁ = u₂ → m.val u₁ h₁ = m.val u₂ h₂ := by
            intro u₁ u₂ h₁ h₂ heq; subst heq; rfl
          exact haux _ _ _ _ hcomp
        rw [← hval, ← hcompat]
        dsimp only [simpYoneda, simpPShCat, pshMapSSet, genRepSimpMor]
        have hns := (m.val (elemMor G T g n' x) (helemMem g n' x)).nat_simp g τ (G.id g, SimplexMap.id n') σ
        exact hns
      nat_act := fun {g₁ g₂} r h y σ => by
        have hcomp : (simpPShCat G).comp0 (elemMor G T g₂ r y) (genRepObjMor G r h) =
            elemMor G T g₁ r (T.act r h y) := by
          apply pshMapSimplex_ext
          intro g' k p _
          dsimp only [SimpCat.comp0, simpPShCat, elemMor, genRepObjMor]
          rw [← T.act_nat p.2 h y]
          exact T.act_comp k h p.1 ((T.obj g₂).map p.2 y)
        have hcompat := m.compat (elemMor G T g₂ r y) (helemMem g₂ r y) (genRepObjMor G r h)
        have hval : m.val ((simpPShCat G).comp0 (elemMor G T g₂ r y) (genRepObjMor G r h))
            ((pullbackSieve (repSieve G X) f).closed _ _ (helemMem g₂ r y)) =
            m.val (elemMor G T g₁ r (T.act r h y)) (helemMem g₁ r (T.act r h y)) := by
          have haux : ∀ (u₁ u₂ : ((simpPShCat G).Hom (genRep G g₁ r) T).obj 0)
              (h₁ : (pullbackSieve (repSieve G X) f).mem u₁)
              (h₂ : (pullbackSieve (repSieve G X) f).mem u₂),
              u₁ = u₂ → m.val u₁ h₁ = m.val u₂ h₂ := by
            intro u₁ u₂ h₁ h₂ heq; subst heq; rfl
          exact haux _ _ _ _ hcomp
        rw [← hval, ← hcompat]
        dsimp only [simpYoneda, simpPShCat, pshMapSSet, genRepObjMor]
        have hna := (m.val (elemMor G T g₂ r y) (helemMem g₂ r y)).nat_act r h (G.id g₂, SimplexMap.id r) σ
        dsimp only [genRep, tensorSimplex, prodSSet, simpYoneda, smallCatToSimp, constSSet] at hna
        rw [G.id_comp h] at hna
        rw [G.comp_id h]
        exact hna }
  refine ⟨η, ?_, ?_⟩
  · apply matchFam_ext
    intro V u hu
    apply pshMapSimplex_ext
    intro g r v σ
    dsimp only [resToMatch, simpYoneda, simpPShCat, pshMapSSet, η]
    have hcomp : (simpPShCat G).comp0 u (elemMor G V g r v) =
        elemMor G T g r (u.toFun g r v (toZeroMap r)) := by
      apply pshMapSimplex_ext
      intro g' k p σ'
      dsimp only [SimpCat.comp0, simpPShCat, elemMor]
      rw [eq_toZeroMap σ']
      exact (u.nat_act k p.1 ((V.obj g).map p.2 v) (toZeroMap k)).trans
        (congrArg (T.act k p.1) (u.nat_simp g p.2 v (toZeroMap r)))
    have hcompat := m.compat u hu (elemMor G V g r v)
    have hval : m.val ((simpPShCat G).comp0 u (elemMor G V g r v))
        ((pullbackSieve (repSieve G X) f).closed _ _ hu) =
        m.val (elemMor G T g r (u.toFun g r v (toZeroMap r)))
          (helemMem g r (u.toFun g r v (toZeroMap r))) := by
      have haux : ∀ (u₁ u₂ : ((simpPShCat G).Hom (genRep G g r) T).obj 0)
          (h₁ : (pullbackSieve (repSieve G X) f).mem u₁)
          (h₂ : (pullbackSieve (repSieve G X) f).mem u₂),
          u₁ = u₂ → m.val u₁ h₁ = m.val u₂ h₂ := by
        intro u₁ u₂ h₁ h₂ heq; subst heq; rfl
      exact haux _ _ _ _ hcomp
    rw [toZeroMap_comp, ← hval, ← hcompat]
    dsimp only [simpYoneda, simpPShCat, pshMapSSet, elemMor]
    have hvid : V.act r (G.id g) v = v := V.act_id g r v
    rw [(V.obj g).map_id, hvid]
  · intro η' hη'
    apply pshMapSimplex_ext
    intro g r x σ
    have h1 := congrArg (fun k : MatchFam (simpYoneda (simpPShCat G) W) (pullbackSieve (repSieve G X) f) q =>
      (k.val (elemMor G T g r x) (helemMem g r x)).toFun g r (G.id g, SimplexMap.id r) σ) hη'
    dsimp only [resToMatch, simpYoneda, simpPShCat, pshMapSSet, elemMor] at h1
    have htid : T.act r (G.id g) x = x := T.act_id g r x
    rw [(T.obj g).map_id, htid] at h1
    exact h1

private lemma simpYoneda_cotensorPreserving (G : SmallCat) (X : (simpPShCat G).Obj) :
    IsCotensorPreserving G (simpYoneda (simpPShCat G) X) := by
  intro Y r
  let inv : SSetHom (cotensorSSet r ((simpYoneda (simpPShCat G) X).obj Y))
      ((simpYoneda (simpPShCat G) X).obj (tensorSimplex G Y r)) :=
    { toFun := fun q ζ =>
        { toFun := fun g k p σ => (ζ.toFun k (p.2, σ)).toFun g k p.1 (SimplexMap.id k)
          nat_simp := fun {m n} g τ p σ => by
            have h1 := ζ.nat τ (p.2, σ)
            exact (congrArg (fun u : PShMapSimplex Y X m =>
              u.toFun g m ((Y.obj g).map τ p.1) (SimplexMap.id m)) h1).trans
              ((ζ.toFun n (p.2, σ)).nat_simp g τ p.1 (SimplexMap.id n))
          nat_act := fun k h p σ => (ζ.toFun k (p.2, σ)).nat_act k h p.1 (SimplexMap.id k) }
      nat := fun σ ζ => by
        apply pshMapSimplex_ext
        intro g k p τ
        rfl }
  refine ⟨inv, ?_, ?_⟩
  · apply ssetHom_ext
    intro q η
    apply pshMapSimplex_ext
    intro g k p σ
    rfl
  · apply ssetHom_ext
    intro q ζ
    apply ssetHom_ext
    intro k p
    apply pshMapSimplex_ext
    intro g m y τ
    have h1 := ζ.nat τ p
    dsimp only [prodSSet, stdSimplex, simpYoneda, simpPShCat, pshMapSSet] at h1 ⊢
    have h2 := congrArg (fun u : PShMapSimplex Y X m => u.toFun g m y (SimplexMap.id m)) h1
    exact h2

private lemma resBigPSh_simpYoneda_iso (G : SmallCat) (X : (simpPShCat G).Obj) :
    SimpPShIso (resBigPSh G (simpYoneda (simpPShCat G) X)) X := by
  let α : SimpPShHom (resBigPSh G (simpYoneda (simpPShCat G) X)) X :=
    { toFun := fun g q η => (yonedaTo g X).toFun q η
      nat_simp := fun g σ η => (yonedaTo g X).nat σ η
      nat_act := fun {g₁ g₂} q h η => by
        dsimp only [resBigPSh, simpYoneda, simpPShCat, pshMapSSet, repHom, yonedaTo, smallCatToSimp, constSSet]
        have hna := η.nat_act q h (G.id g₂) (SimplexMap.id q)
        dsimp only [simpYoneda, smallCatToSimp, constSSet] at hna
        rw [G.id_comp h] at hna
        rw [G.comp_id h]
        exact hna }
  let β : SimpPShHom X (resBigPSh G (simpYoneda (simpPShCat G) X)) :=
    { toFun := fun g q x => (yonedaFrom g X).toFun q x
      nat_simp := fun g σ x => (yonedaFrom g X).nat σ x
      nat_act := fun {g₁ g₂} q h y => by
        apply pshMapSimplex_ext
        intro g' r k σ
        dsimp only [resBigPSh, simpYoneda, simpPShCat, pshMapSSet, repHom, yonedaFrom]
        rw [← X.act_nat σ h y]
        exact (X.act_comp r h k ((X.obj g₂).map σ y)).symm }
  refine ⟨α, β, ?_, ?_⟩
  · apply simpPShHom_ext
    intro g q η
    exact congrArg (fun f : SSetHom _ _ => f.toFun q η) (yoneda_from_to g X)
  · apply simpPShHom_ext
    intro g q x
    exact congrArg (fun f : SSetHom _ _ => f.toFun q x) (yoneda_to_from g X)

/-- Natural transformation `Φ → simpYoneda E (resBigPSh G Φ)` for any `Φ : SimpPSh (simpPShCat G)`. -/
private def bigSheafUnit (G : SmallCat) (Φ : SimpPSh (simpPShCat G)) :
    SimpPShHom Φ (simpYoneda (simpPShCat G) (resBigPSh G Φ)) where
  toFun := fun X q z =>
    { toFun := fun g r x σ =>
        Φ.act r ((simpPShCat G).comp.toFun r
          (((simpPShCat G).Hom (genRep G g r) X).map (toZeroMap r) (elemMor G X g r x),
           tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id r)))
          ((Φ.obj X).map σ z)
      nat_simp := fun {m n} g τ x σ => by
        have hmor : (simpPShCat G).comp.toFun m
            (((simpPShCat G).Hom (genRep G g m) X).map (toZeroMap m) (elemMor G X g m ((X.obj g).map τ x)),
             tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id m)) =
            ((simpPShCat G).Hom (simpYoneda (smallCatToSimp G) g) X).map τ
              ((simpPShCat G).comp.toFun n
                (((simpPShCat G).Hom (genRep G g n) X).map (toZeroMap n) (elemMor G X g n x),
                 tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id n))) := by
          apply pshMapSimplex_ext
          intro g' k h ρ
          dsimp only [simpPShCat, pshMapSSet, elemMor, tensorIncl]
          exact congrArg (X.act k h) ((X.obj g).map_comp τ ρ x).symm
        rw [hmor, (Φ.obj X).map_comp σ τ z]
        exact Φ.act_nat τ _ ((Φ.obj X).map σ z)
      nat_act := fun {g₁ g₂} r h y σ => by
        dsimp only [resBigPSh]
        have hmor : (simpPShCat G).comp.toFun r
            (((simpPShCat G).Hom (genRep G g₁ r) X).map (toZeroMap r) (elemMor G X g₁ r (X.act r h y)),
             tensorIncl G (simpYoneda (smallCatToSimp G) g₁) (SimplexMap.id r)) =
            (simpPShCat G).comp.toFun r
              ((simpPShCat G).comp.toFun r
                (((simpPShCat G).Hom (genRep G g₂ r) X).map (toZeroMap r) (elemMor G X g₂ r y),
                 tensorIncl G (simpYoneda (smallCatToSimp G) g₂) (SimplexMap.id r)),
               repHom G r h) := by
          apply pshMapSimplex_ext
          intro g' k u ρ
          dsimp only [simpPShCat, pshMapSSet, elemMor, tensorIncl, repHom]
          exact (congrArg (X.act k u) (X.act_nat ρ h y).symm).trans
            (X.act_comp k h u ((X.obj g₂).map ρ y)).symm
        exact (congrArg (fun k => Φ.act r k ((Φ.obj X).map σ z)) hmor).trans
          (Φ.act_comp r _ (repHom G r h) ((Φ.obj X).map σ z)) }
  nat_simp := fun X σ z => by
    apply pshMapSimplex_ext
    intro g r x τ
    dsimp only [simpYoneda, simpPShCat, pshMapSSet]
    rw [(Φ.obj X).map_comp σ τ z]
  nat_act := fun {X Y} q f y => by
    apply pshMapSimplex_ext
    intro g r x σ
    change Φ.act r ((simpPShCat G).comp.toFun r
        (((simpPShCat G).Hom (genRep G g r) X).map (toZeroMap r) (elemMor G X g r x),
         tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id r)))
        ((Φ.obj X).map σ (Φ.act q f y)) =
      Φ.act r ((simpPShCat G).comp.toFun r
        (((simpPShCat G).Hom (genRep G g r) Y).map (toZeroMap r) (elemMor G Y g r (f.toFun g r x σ)),
         tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id r)))
        ((Φ.obj Y).map σ y)
    rw [← Φ.act_nat σ f y]
    have hmor2 : (simpPShCat G).comp.toFun r
        (((simpPShCat G).Hom X Y).map σ f,
         (simpPShCat G).comp.toFun r
           (((simpPShCat G).Hom (genRep G g r) X).map (toZeroMap r) (elemMor G X g r x),
            tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id r))) =
        (simpPShCat G).comp.toFun r
          (((simpPShCat G).Hom (genRep G g r) Y).map (toZeroMap r) (elemMor G Y g r (f.toFun g r x σ)),
           tensorIncl G (simpYoneda (smallCatToSimp G) g) (SimplexMap.id r)) := by
      apply pshMapSimplex_ext
      intro g' k h ρ
      dsimp only [simpPShCat, pshMapSSet, elemMor, tensorIncl]
      exact (f.nat_act k h ((X.obj g).map ρ x) (SimplexMap.comp σ ρ)).trans
        (congrArg (Y.act k h) (f.nat_simp g ρ x σ))
    exact (Φ.act_comp r (((simpPShCat G).Hom X Y).map σ f) _ ((Φ.obj Y).map σ y)).symm.trans
      (congrArg (fun k => Φ.act r k ((Φ.obj Y).map σ y)) hmor2)

private lemma simpYoneda_resBigPSh_iso (G : SmallCat) (Φ : SimpPSh (simpPShCat G))
    (hCot : IsCotensorPreserving G Φ) (hSh : IsSimpSheaf (canTopology (simpPShCat G)) Φ) :
    SimpPShIso (simpYoneda (simpPShCat G) (resBigPSh G Φ)) Φ := by
  let β := bigSheafUnit G Φ
  -- Step 1: β is bijective at every genRep G g r
  have hGenBij : ∀ (g : G.Obj) (r : Nat) (q : Nat),
      (∀ z₁ z₂ : (Φ.obj (genRep G g r)).obj q, β.toFun _ q z₁ = β.toFun _ q z₂ → z₁ = z₂) ∧
      (∀ η : ((simpYoneda (simpPShCat G) (resBigPSh G Φ)).obj (genRep G g r)).obj q,
        ∃ z : (Φ.obj (genRep G g r)).obj q, β.toFun _ q z = η) := by
    intro g r q
    rcases hCot (simpYoneda (smallCatToSimp G) g) r with ⟨invΦ, hinvΦ1, hinvΦ2⟩
    rcases simpYoneda_cotensorPreserving G (resBigPSh G Φ) (simpYoneda (smallCatToSimp G) g) r with
      ⟨invY, hinvY1, hinvY2⟩
    -- At y(g), β is literally yonedaFrom g (resBigPSh G Φ)
    let yF := yonedaFrom (C := smallCatToSimp G) g (resBigPSh G Φ)
    let yT := yonedaTo (C := smallCatToSimp G) g (resBigPSh G Φ)
    have hBetaAtY : ∀ (k : Nat) (w : ((resBigPSh G Φ).obj g).obj k),
        β.toFun (simpYoneda (smallCatToSimp G) g) k w = yF.toFun k w := by
      intro k w
      apply pshMapSimplex_ext
      intro g' m h σ
      dsimp only [β, bigSheafUnit, yF, yonedaFrom, resBigPSh]
      have hmor : (simpPShCat G).comp.toFun m
          (((simpPShCat G).Hom (genRep G g' m) (simpYoneda (smallCatToSimp G) g)).map (toZeroMap m)
            (elemMor G (simpYoneda (smallCatToSimp G) g) g' m h),
           tensorIncl G (simpYoneda (smallCatToSimp G) g') (SimplexMap.id m)) =
          repHom G m h := by
        apply pshMapSimplex_ext
        intro g'' l u ρ
        dsimp only [simpPShCat, pshMapSSet, elemMor, tensorIncl, repHom, simpYoneda, smallCatToSimp, constSSet]
      exact congrArg (fun u => Φ.act m u ((Φ.obj (simpYoneda (smallCatToSimp G) g)).map σ w)) hmor
    have hCotNat : ∀ (z : (Φ.obj (genRep G g r)).obj q) (k : Nat)
        (p : (prodSSet (stdSimplex r) (stdSimplex q)).obj k),
        ((cotensorComparison G (simpYoneda (simpPShCat G) (resBigPSh G Φ))
          (simpYoneda (smallCatToSimp G) g) r).toFun q (β.toFun (genRep G g r) q z)).toFun k p =
        yF.toFun k
          (((cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q z).toFun k p) := by
      intro z k p
      dsimp only [cotensorComparison, genRep]
      exact (congrArg _ (β.nat_simp (genRep G g r) p.2 z).symm).trans
        ((β.nat_act k (tensorIncl G (simpYoneda (smallCatToSimp G) g) p.1) _).symm.trans (hBetaAtY k _))
    constructor
    · intro z₁ z₂ hEq
      have h1 : (cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q z₁ =
          (cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q z₂ := by
        apply ssetHom_ext
        intro k p
        have h2 := congrArg (fun η =>
          ((cotensorComparison G (simpYoneda (simpPShCat G) (resBigPSh G Φ))
            (simpYoneda (smallCatToSimp G) g) r).toFun q η).toFun k p) hEq
        rw [hCotNat z₁ k p, hCotNat z₂ k p] at h2
        have h3 := congrArg (yT.toFun k) h2
        have htf := yoneda_to_from (C := smallCatToSimp G) g (resBigPSh G Φ)
        have htf1 := congrArg (fun f : SSetHom ((resBigPSh G Φ).obj g) ((resBigPSh G Φ).obj g) =>
          f.toFun k (((cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q z₁).toFun k p)) htf
        have htf2 := congrArg (fun f : SSetHom ((resBigPSh G Φ).obj g) ((resBigPSh G Φ).obj g) =>
          f.toFun k (((cotensorComparison G Φ (simpYoneda (smallCatToSimp G) g) r).toFun q z₂).toFun k p)) htf
        dsimp only [SSetHom.comp, SSetHom.id] at htf1 htf2
        rw [htf1, htf2] at h3
        exact h3
      have h4 := congrArg (invΦ.toFun q) h1
      have h5 := congrArg (fun f : SSetHom _ _ => f.toFun q z₁) hinvΦ1
      have h6 := congrArg (fun f : SSetHom _ _ => f.toFun q z₂) hinvΦ1
      dsimp only [SSetHom.comp, SSetHom.id] at h5 h6
      rw [h5, h6] at h4
      exact h4
    · intro η
      let ζ : (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g))).obj q :=
        SSetHom.comp yT
          ((cotensorComparison G (simpYoneda (simpPShCat G) (resBigPSh G Φ))
            (simpYoneda (smallCatToSimp G) g) r).toFun q η)
      refine ⟨invΦ.toFun q ζ, ?_⟩
      have h1 : (cotensorComparison G (simpYoneda (simpPShCat G) (resBigPSh G Φ))
          (simpYoneda (smallCatToSimp G) g) r).toFun q (β.toFun (genRep G g r) q (invΦ.toFun q ζ)) =
          (cotensorComparison G (simpYoneda (simpPShCat G) (resBigPSh G Φ))
            (simpYoneda (smallCatToSimp G) g) r).toFun q η := by
        apply ssetHom_ext
        intro k p
        refine (hCotNat (invΦ.toFun q ζ) k p).trans ?_
        have hinv := congrArg (fun f : SSetHom (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g)))
            (cotensorSSet r (Φ.obj (simpYoneda (smallCatToSimp G) g))) => (f.toFun q ζ).toFun k p) hinvΦ2
        dsimp only [SSetHom.comp, SSetHom.id] at hinv
        rw [hinv]
        dsimp only [ζ, SSetHom.comp]
        have hft := congrArg (fun f : SSetHom _ _ => f.toFun k
          (((cotensorComparison G (simpYoneda (simpPShCat G) (resBigPSh G Φ))
            (simpYoneda (smallCatToSimp G) g) r).toFun q η).toFun k p))
          (yoneda_from_to (C := smallCatToSimp G) g (resBigPSh G Φ))
        dsimp only [SSetHom.comp, SSetHom.id] at hft
        exact hft
      have h2 := congrArg (invY.toFun q) h1
      have h3 := congrArg (fun f : SSetHom _ _ => f.toFun q (β.toFun _ q (invΦ.toFun q ζ))) hinvY1
      have h4 := congrArg (fun f : SSetHom _ _ => f.toFun q η) hinvY1
      dsimp only [SSetHom.comp, SSetHom.id] at h3 h4
      exact h3.symm.trans (h2.trans h4)
  -- Step 2: β is injective at every X : (simpPShCat G).Obj
  have hInj : ∀ (X : (simpPShCat G).Obj) (q : Nat) (z₁ z₂ : (Φ.obj X).obj q),
      β.toFun X q z₁ = β.toFun X q z₂ → z₁ = z₂ := by
    intro X q z₁ z₂ hEq
    have hRes : resToMatch Φ (repSieve G X) q z₁ = resToMatch Φ (repSieve G X) q z₂ := by
      apply matchFam_ext
      intro T h hh
      rcases hh with ⟨g, r, αh, βh, rfl⟩
      dsimp only [resToMatch, SimpCat.comp0]
      have hnat := (simpPShCat G).comp.nat (toZeroMap q) (αh, βh)
      dsimp only [prodSSet] at hnat
      rw [← hnat, Φ.act_comp, Φ.act_comp]
      have hgen : Φ.act q (((simpPShCat G).Hom (genRep G g r) X).map (toZeroMap q) αh) z₁ =
          Φ.act q (((simpPShCat G).Hom (genRep G g r) X).map (toZeroMap q) αh) z₂ := by
        apply (hGenBij g r q).1
        rw [β.nat_act, β.nat_act, hEq]
      exact congrArg (fun u => Φ.act q _ u) hgen
    rcases hSh X (repSieve G X) (repSieve_canCov G X) q (resToMatch Φ (repSieve G X) q z₂) with
      ⟨_, _, hUniq⟩
    exact (hUniq z₁ hRes).trans (hUniq z₂ rfl).symm
  -- Step 3: β is surjective at every X : (simpPShCat G).Obj
  have hSurj : ∀ (X : (simpPShCat G).Obj) (q : Nat)
      (η : ((simpYoneda (simpPShCat G) (resBigPSh G Φ)).obj X).obj q),
      ∃ z : (Φ.obj X).obj q, β.toFun X q z = η := by
    intro X q η
    have hLoc : ∀ {T : (simpPShCat G).Obj} (h : ((simpPShCat G).Hom T X).obj 0),
        (repSieve G X).mem h →
        ∃ u : (Φ.obj T).obj q,
          β.toFun T q u = (simpYoneda (simpPShCat G) (resBigPSh G Φ)).act q
            (((simpPShCat G).Hom T X).map (toZeroMap q) h) η := by
      intro T h hh
      rcases hh with ⟨g, r, αh, βh, rfl⟩
      rcases (hGenBij g r q).2
        ((simpYoneda (simpPShCat G) (resBigPSh G Φ)).act q
          (((simpPShCat G).Hom (genRep G g r) X).map (toZeroMap q) αh) η) with ⟨w, hw⟩
      refine ⟨Φ.act q (((simpPShCat G).Hom T (genRep G g r)).map (toZeroMap q) βh) w, ?_⟩
      rw [β.nat_act, hw, ← (simpYoneda (simpPShCat G) (resBigPSh G Φ)).act_comp]
      exact congrArg (fun k => (simpYoneda (simpPShCat G) (resBigPSh G Φ)).act q k η)
        ((simpPShCat G).comp.nat (toZeroMap q) (αh, βh))
    let m : MatchFam Φ (repSieve G X) q :=
      { val := fun h hh => Classical.choose (hLoc h hh)
        compat := fun {W T} h hh k => by
          apply hInj W q
          rw [β.nat_act, Classical.choose_spec (hLoc h hh),
              Classical.choose_spec (hLoc ((simpPShCat G).comp0 h k) ((repSieve G X).closed h k hh)),
              ← (simpYoneda (simpPShCat G) (resBigPSh G Φ)).act_comp]
          exact congrArg (fun u => (simpYoneda (simpPShCat G) (resBigPSh G Φ)).act q u η)
            ((simpPShCat G).comp.nat (toZeroMap q) (h, k)) }
    rcases hSh X (repSieve G X) (repSieve_canCov G X) q m with ⟨z, hz, _⟩
    refine ⟨z, ?_⟩
    have hResY : resToMatch (simpYoneda (simpPShCat G) (resBigPSh G Φ)) (repSieve G X) q (β.toFun X q z) =
        resToMatch (simpYoneda (simpPShCat G) (resBigPSh G Φ)) (repSieve G X) q η := by
      apply matchFam_ext
      intro T h hh
      dsimp only [resToMatch]
      rw [← β.nat_act]
      have hz_h := congrArg (fun u : MatchFam Φ (repSieve G X) q => u.val h hh) hz
      dsimp only [resToMatch, m] at hz_h
      rw [hz_h]
      exact Classical.choose_spec (hLoc h hh)
    have hdY := repSieve_canCov G X (simpPShCat G |>.id X) (resBigPSh G Φ)
    rw [pullbackSieve_id] at hdY
    rcases hdY q (resToMatch (simpYoneda (simpPShCat G) (resBigPSh G Φ)) (repSieve G X) q η) with
      ⟨_, _, hUniqY⟩
    exact (hUniqY (β.toFun X q z) hResY).trans (hUniqY η rfl).symm
  -- Step 4: Assemble inverse SimpPShHom α
  let α : SimpPShHom (simpYoneda (simpPShCat G) (resBigPSh G Φ)) Φ :=
    { toFun := fun X q η => Classical.choose (hSurj X q η)
      nat_simp := fun X σ η => by
        apply hInj X _
        rw [Classical.choose_spec (hSurj X _ _), β.nat_simp, Classical.choose_spec (hSurj X _ η)]
      nat_act := fun {X Y} q f y => by
        apply hInj X q
        rw [Classical.choose_spec (hSurj X q _), β.nat_act, Classical.choose_spec (hSurj Y q y)] }
  refine ⟨α, β, ?_, ?_⟩
  · apply simpPShHom_ext
    intro X q η
    exact Classical.choose_spec (hSurj X q η)
  · apply simpPShHom_ext
    intro X q z
    apply hInj X q
    exact Classical.choose_spec (hSurj X q (β.toFun X q z))

private lemma part3 (G : SmallCat) :
    ∃ (J_can : GrothendieckTopology (simpPShCat G)),
      (∀ U S, J_can.cov U S ↔ CanCov (simpPShCat G) U S) ∧
      (∀ X : (simpPShCat G).Obj, J_can.cov X (repSieve G X)) ∧
      (∀ X : (simpPShCat G).Obj,
        IsCotensorPreserving G (simpYoneda (simpPShCat G) X) ∧
        IsSimpSheaf J_can (simpYoneda (simpPShCat G) X)) ∧
      (∀ X : (simpPShCat G).Obj, SimpPShIso (resBigPSh G (simpYoneda (simpPShCat G) X)) X) ∧
      (∀ Φ : SimpPSh (simpPShCat G),
        IsCotensorPreserving G Φ → IsSimpSheaf J_can Φ →
        SimpPShIso (simpYoneda (simpPShCat G) (resBigPSh G Φ)) Φ) :=
  ⟨canTopology (simpPShCat G),
   fun _ _ => Iff.rfl,
   repSieve_canCov G,
   fun X => ⟨simpYoneda_cotensorPreserving G X, fun U S hS => by
     have hd := hS ((simpPShCat G).id U) X
     rw [pullbackSieve_id] at hd; exact hd⟩,
   resBigPSh_simpYoneda_iso G,
   simpYoneda_resBigPSh_iso G⟩

/-! ### Part 4: Strict Fineness & Non-Degeneracy on `SSet = simpPShCat UnitCat` -/

private lemma part4 :
    CanCov (simpPShCat UnitCat) (ssetObj emptySSet) (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) ∧
    ¬ (trivTopology (simpPShCat UnitCat)).cov (ssetObj emptySSet) (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) ∧
    CanCov (simpPShCat UnitCat) (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve ∧
    ¬ (trivTopology (simpPShCat UnitCat)).cov (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve ∧
    ∃ (Φ : SimpPSh (simpPShCat UnitCat)),
      IsSimpSheaf (trivTopology (simpPShCat UnitCat)) Φ ∧
      ¬ (∀ U S, CanCov (simpPShCat UnitCat) U S → IsSieveDescent Φ S) := by
  have hEmptyCan : CanCov (simpPShCat UnitCat) (ssetObj emptySSet)
      (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) := by
    intro T f W q m
    let η : PShMapSimplex T W q :=
      { toFun := fun g r x _ => Empty.elim (f.toFun g r x (toZeroMap r))
        nat_simp := fun g τ x _ => Empty.elim (f.toFun g _ x (toZeroMap _))
        nat_act := fun r h y _ => Empty.elim (f.toFun _ r y (toZeroMap r)) }
    refine ⟨η, matchFam_ext fun _ hh => False.elim hh, fun η' _ => ?_⟩
    apply pshMapSimplex_ext
    intro g r x _
    exact Empty.elim (f.toFun g r x (toZeroMap r))
  have hEmptyNotTriv : ¬ (trivTopology (simpPShCat UnitCat)).cov (ssetObj emptySSet)
      (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) := fun h =>
    h ((simpPShCat UnitCat).id (ssetObj emptySSet))
  have hCoprodCan : CanCov (simpPShCat UnitCat)
      (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve := by
    intro T f W q m
    -- Split T into left and right sub-presheaves along f
    let TL : (simpPShCat UnitCat).Obj :=
      { obj := fun _ =>
          { obj := fun r => { x : (T.obj ()).obj r // ∃ a, f.toFun () r x (toZeroMap r) = Sum.inl a }
            map := fun σ x => ⟨(T.obj ()).map σ x.val, by
              rcases x.property with ⟨a, ha⟩
              refine ⟨SimplexMap.comp a σ, ?_⟩
              have h := f.nat_simp () σ x.val (toZeroMap _)
              dsimp only [ssetObj, coprodSSet, stdSimplex] at h
              exact h.trans (by rw [ha]; rfl)⟩
            map_id := fun n x => Subtype.ext ((T.obj ()).map_id n x.val)
            map_comp := fun g' f' x => Subtype.ext ((T.obj ()).map_comp g' f' x.val) }
        act := fun r _ x => x
        act_nat := fun _ _ _ => rfl
        act_id := fun _ _ _ => rfl
        act_comp := fun _ _ _ _ => rfl }
    let TR : (simpPShCat UnitCat).Obj :=
      { obj := fun _ =>
          { obj := fun r => { x : (T.obj ()).obj r // ∃ b, f.toFun () r x (toZeroMap r) = Sum.inr b }
            map := fun σ x => ⟨(T.obj ()).map σ x.val, by
              rcases x.property with ⟨b, hb⟩
              refine ⟨SimplexMap.comp b σ, ?_⟩
              have h := f.nat_simp () σ x.val (toZeroMap _)
              dsimp only [ssetObj, coprodSSet, stdSimplex] at h
              exact h.trans (by rw [hb]; rfl)⟩
            map_id := fun n x => Subtype.ext ((T.obj ()).map_id n x.val)
            map_comp := fun g' f' x => Subtype.ext ((T.obj ()).map_comp g' f' x.val) }
        act := fun r _ x => x
        act_nat := fun _ _ _ => rfl
        act_id := fun _ _ _ => rfl
        act_comp := fun _ _ _ _ => rfl }
    let inclL : ((simpPShCat UnitCat).Hom TL T).obj 0 :=
      PShMapSimplex.mk (fun _ _ x _ => x.val) (fun _ _ _ _ => rfl)
        (fun r h x _ => by cases h; exact (T.act_id () r x.val).symm)
    let inclR : ((simpPShCat UnitCat).Hom TR T).obj 0 :=
      PShMapSimplex.mk (fun _ _ x _ => x.val) (fun _ _ _ _ => rfl)
        (fun r h x _ => by cases h; exact (T.act_id () r x.val).symm)
    have hLMem : (pullbackSieve binaryCoprodSieve f).mem inclL :=
      Or.inl fun r x σ => by rw [eq_toZeroMap σ]; exact x.property
    have hRMem : (pullbackSieve binaryCoprodSieve f).mem inclR :=
      Or.inr fun r x σ => by rw [eq_toZeroMap σ]; exact x.property
    let η : PShMapSimplex T W q :=
      { toFun := fun g r x σ =>
          match hfx : f.toFun () r x (toZeroMap r) with
          | Sum.inl a => (m.val inclL hLMem).toFun g r ⟨x, a, hfx⟩ σ
          | Sum.inr b => (m.val inclR hRMem).toFun g r ⟨x, b, hfx⟩ σ
        nat_simp := fun {m' n'} g τ x σ => by
          cases g
          have hns := f.nat_simp () τ x (toZeroMap n')
          dsimp only [ssetObj, coprodSSet, stdSimplex] at hns
          split
          · rename_i a' ha'
            split
            · rename_i a ha
              exact (m.val inclL hLMem).nat_simp () τ ⟨x, a, ha⟩ σ
            · rename_i b hb
              rw [hb] at hns
              exact absurd (ha'.symm.trans hns) (fun h => by cases h)
          · rename_i b' hb'
            split
            · rename_i a ha
              rw [ha] at hns
              exact absurd (hb'.symm.trans hns) (fun h => by cases h)
            · rename_i b hb
              exact (m.val inclR hRMem).nat_simp () τ ⟨x, b, hb⟩ σ
        nat_act := fun {g₁ g₂} r h y σ => by
          cases g₁; cases g₂; cases h
          have hid : T.act r () y = y := T.act_id () r y
          have hidW : ∀ z, W.act r () z = z := W.act_id () r
          rw [hid, hidW] }
    refine ⟨η, ?_, ?_⟩
    · apply matchFam_ext
      intro V u hu
      apply pshMapSimplex_ext
      intro g r v σ
      cases g
      dsimp only [resToMatch, simpYoneda, simpPShCat, pshMapSSet, η]
      cases hu with
      | inl hL =>
        let uL : ((simpPShCat UnitCat).Hom V TL).obj 0 :=
          PShMapSimplex.mk
            (fun _ r' v' σ' => ⟨u.toFun () r' v' σ', by
              rw [eq_toZeroMap σ']; exact hL r' v' (toZeroMap r')⟩)
            (fun _ τ v' σ' => Subtype.ext (u.nat_simp () τ v' σ'))
            (fun {X Y} r' h' v' σ' => by
              cases X; cases Y; cases h'; apply Subtype.ext
              exact (u.nat_act r' () v' σ').trans (T.act_id () r' _))
        have hcomp : (simpPShCat UnitCat).comp0 inclL uL = u := by
          apply pshMapSimplex_ext; intro g' r' v' σ'; cases g'; rfl
        have hcompat := m.compat inclL hLMem uL
        have hval : m.val ((simpPShCat UnitCat).comp0 inclL uL)
            ((pullbackSieve binaryCoprodSieve f).closed _ _ hLMem) = m.val u (Or.inl hL) := by
          have haux : ∀ (u₁ u₂ : ((simpPShCat UnitCat).Hom V T).obj 0)
              (h₁ : (pullbackSieve binaryCoprodSieve f).mem u₁)
              (h₂ : (pullbackSieve binaryCoprodSieve f).mem u₂),
              u₁ = u₂ → m.val u₁ h₁ = m.val u₂ h₂ := by
            intro u₁ u₂ h₁ h₂ heq; subst heq; rfl
          exact haux _ _ _ _ hcomp
        rw [← hval, ← hcompat]
        dsimp only [simpYoneda, simpPShCat, pshMapSSet, uL]
        split
        · rfl
        · rename_i b hb
          rcases hL r v (toZeroMap r) with ⟨a, ha⟩
          exact absurd (hb.symm.trans ha) (fun h => by cases h)
      | inr hR =>
        let uR : ((simpPShCat UnitCat).Hom V TR).obj 0 :=
          PShMapSimplex.mk
            (fun _ r' v' σ' => ⟨u.toFun () r' v' σ', by
              rw [eq_toZeroMap σ']; exact hR r' v' (toZeroMap r')⟩)
            (fun _ τ v' σ' => Subtype.ext (u.nat_simp () τ v' σ'))
            (fun {X Y} r' h' v' σ' => by
              cases X; cases Y; cases h'; apply Subtype.ext
              exact (u.nat_act r' () v' σ').trans (T.act_id () r' _))
        have hcomp : (simpPShCat UnitCat).comp0 inclR uR = u := by
          apply pshMapSimplex_ext; intro g' r' v' σ'; cases g'; rfl
        have hcompat := m.compat inclR hRMem uR
        have hval : m.val ((simpPShCat UnitCat).comp0 inclR uR)
            ((pullbackSieve binaryCoprodSieve f).closed _ _ hRMem) = m.val u (Or.inr hR) := by
          have haux : ∀ (u₁ u₂ : ((simpPShCat UnitCat).Hom V T).obj 0)
              (h₁ : (pullbackSieve binaryCoprodSieve f).mem u₁)
              (h₂ : (pullbackSieve binaryCoprodSieve f).mem u₂),
              u₁ = u₂ → m.val u₁ h₁ = m.val u₂ h₂ := by
            intro u₁ u₂ h₁ h₂ heq; subst heq; rfl
          exact haux _ _ _ _ hcomp
        rw [← hval, ← hcompat]
        dsimp only [simpYoneda, simpPShCat, pshMapSSet, uR]
        split
        · rename_i a ha
          rcases hR r v (toZeroMap r) with ⟨b, hb⟩
          exact absurd (ha.symm.trans hb) (fun h => by cases h)
        · rfl
    · intro η' hη'
      apply pshMapSimplex_ext
      intro g r x σ
      cases g
      dsimp only [η]
      split
      · rename_i a ha
        have h1 := congrArg (fun k : MatchFam (simpYoneda (simpPShCat UnitCat) W)
          (pullbackSieve binaryCoprodSieve f) q => (k.val inclL hLMem).toFun () r ⟨x, a, ha⟩ σ) hη'
        exact h1
      · rename_i b hb
        have h1 := congrArg (fun k : MatchFam (simpYoneda (simpPShCat UnitCat) W)
          (pullbackSieve binaryCoprodSieve f) q => (k.val inclR hRMem).toFun () r ⟨x, b, hb⟩ σ) hη'
        exact h1
  have hCoprodNotTriv : ¬ (trivTopology (simpPShCat UnitCat)).cov
      (ssetObj (coprodSSet (stdSimplex 0) (stdSimplex 0))) binaryCoprodSieve := by
    intro h
    have hid := h ((simpPShCat UnitCat).id _)
    cases hid with
    | inl hL =>
      rcases hL 0 (Sum.inr (SimplexMap.id 0)) (SimplexMap.id 0) with ⟨a, ha⟩
      cases ha
    | inr hR =>
      rcases hR 0 (Sum.inl (SimplexMap.id 0)) (SimplexMap.id 0) with ⟨b, hb⟩
      cases hb
  let constBool : SimpPSh (simpPShCat UnitCat) :=
    { obj := fun _ => constSSet Bool
      act := fun _ _ b => b
      act_nat := fun _ _ _ => rfl
      act_id := fun _ _ _ => rfl
      act_comp := fun _ _ _ _ => rfl }
  refine ⟨hEmptyCan, hEmptyNotTriv, hCoprodCan, hCoprodNotTriv, constBool, ?_, ?_⟩
  · intro U S hS
    exact sieveDescent_of_mem_id constBool S (hS ((simpPShCat UnitCat).id U))
  · intro hCan
    have hd := hCan (ssetObj emptySSet) (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) hEmptyCan
    rcases hd 0 (resToMatch constBool (emptySieve (simpPShCat UnitCat) (ssetObj emptySSet)) 0 false) with
      ⟨b, _, hUniq⟩
    have hft : false = true :=
      (hUniq false rfl).trans (hUniq true (matchFam_ext fun _ hh => False.elim hh)).symm
    exact Bool.noConfusion hft

end OMA.S_mo_83351

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_83351.main :=
  ⟨⟨OMA.S_mo_83351.part1_univ.{0}, OMA.S_mo_83351.part1_univ.{1}⟩,
   OMA.S_mo_83351.part2,
   OMA.S_mo_83351.part3,
   OMA.S_mo_83351.part4⟩
