import OMAStatements.S_mo_152341

/-!
# Proof of MathOverflow 152341: Čech-local equivalences of simplicial presheaves

All helper definitions and lemmas are marked `private` and are reachable from `OMA.solution`.
-/

namespace OMA.S_mo_152341_Proof

open OMA.S_mo_152341

/-! ### Extensionality and Basic Algebraic Lemmas -/

private theorem pshMap_ext {C : SmallCat} {F G : PSh C} {f g : PShMap F G}
    (h : ∀ (c : C.Obj) (x : F.obj c), f.app c x = g.app c x) : f = g := by
  cases f with | mk af nf =>
  cases g with | mk ag ng =>
  have happ : af = ag := funext fun c => funext fun x => h c x
  cases happ
  rfl

private theorem simplexHom_ext {m n : Nat} {θ φ : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), θ.toFun i = φ.toFun i) : θ = φ := by
  cases θ with | mk tf _ =>
  cases φ with | mk tg _ =>
  have hfun : tf = tg := funext h
  cases hfun
  rfl

private theorem ssetMap_ext {X Y : SSet} {f g : SSetMap X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f with | mk af _ =>
  cases g with | mk ag _ =>
  have happ : af = ag := funext fun n => funext fun x => h n x
  cases happ
  rfl

private theorem sPShMap_ext {C : SmallCat} {X Y : sPSh C} {f g : sPShMap X Y}
    (h : ∀ (c : C.Obj) (n : Nat) (x : (X.obj c).obj n), (f.app c).app n x = (g.app c).app n x) :
    f = g := by
  cases f with | mk af _ =>
  cases g with | mk ag _ =>
  have happ : af = ag := funext fun c => ssetMap_ext (h c)
  cases happ
  rfl

private theorem sieve_ext {C : SmallCat} {c : C.Obj} {S T : Sieve C c}
    (h : ∀ {d : C.Obj} (g : C.Hom d c), S.mem g ↔ T.mem g) : S = T := by
  cases S with | mk ms _ =>
  cases T with | mk mt _ =>
  have hm : @ms = @mt := funext fun d => funext fun g => propext (h g)
  cases hm
  rfl

/-! ### Part 1: Simplicial Homotopy Equivalences, sHom, and Whitehead Criterion -/

private theorem homotopyRel_comp_left {X Y Z : SSet} (h : SSetMap Y Z)
    {f g : SSetMap X Y} (hr : HomotopyRel f g) :
    HomotopyRel (ssetComp h f) (ssetComp h g) := by
  induction hr with
  | refl a => exact HomotopyRel.refl (ssetComp h a)
  | step hs =>
    rcases hs with ⟨H, h0, h1⟩
    refine HomotopyRel.step ⟨ssetComp h H, ?_, ?_⟩
    · apply ssetMap_ext; intro n x
      exact congrArg (h.app n) (congrArg (fun (k : SSetMap X Y) => k.app n x) h0)
    · apply ssetMap_ext; intro n x
      exact congrArg (h.app n) (congrArg (fun (k : SSetMap X Y) => k.app n x) h1)
  | symm _ ih => exact HomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2

private theorem homotopyRel_comp_right {X Y Z : SSet} {f g : SSetMap Y Z}
    (hr : HomotopyRel f g) (h : SSetMap X Y) :
    HomotopyRel (ssetComp f h) (ssetComp g h) := by
  induction hr with
  | refl a => exact HomotopyRel.refl (ssetComp a h)
  | step hs =>
    rcases hs with ⟨H, h0, h1⟩
    let H' : SSetMap (ssetProd X (stdSimplex 1)) Z :=
      { app := fun n p => H.app n (h.app n p.1, p.2)
        naturality := fun θ p => by
          have hn := H.naturality θ (h.app _ p.1, p.2)
          change H.app _ (h.app _ (X.map θ p.1), simplexComp p.2 θ) = _
          rw [h.naturality θ p.1]
          exact hn }
    refine HomotopyRel.step ⟨H', ?_, ?_⟩
    · apply ssetMap_ext; intro n x
      exact congrArg (fun (k : SSetMap Y Z) => k.app n (h.app n x)) h0
    · apply ssetMap_ext; intro n x
      exact congrArg (fun (k : SSetMap Y Z) => k.app n (h.app n x)) h1
  | symm _ ih => exact HomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2

private theorem isHomotopyEquiv_comp {X Y Z : SSet} {f : SSetMap X Y} {g : SSetMap Y Z}
    (hf : IsHomotopyEquiv f) (hg : IsHomotopyEquiv g) :
    IsHomotopyEquiv (ssetComp g f) := by
  rcases hf with ⟨fi, hfi1, hfi2⟩
  rcases hg with ⟨gi, hgi1, hgi2⟩
  refine ⟨ssetComp fi gi, ?_, ?_⟩
  · have h1 : HomotopyRel (ssetComp (ssetComp fi gi) (ssetComp g f)) (ssetComp fi (ssetComp (ssetComp gi g) f)) :=
      HomotopyRel.refl _
    have h2 : HomotopyRel (ssetComp fi (ssetComp (ssetComp gi g) f)) (ssetComp fi (ssetComp (ssetId Y) f)) :=
      homotopyRel_comp_left fi (homotopyRel_comp_right hgi1 f)
    exact HomotopyRel.trans h1 (HomotopyRel.trans h2 hfi1)
  · have h1 : HomotopyRel (ssetComp (ssetComp g f) (ssetComp fi gi)) (ssetComp g (ssetComp (ssetComp f fi) gi)) :=
      HomotopyRel.refl _
    have h2 : HomotopyRel (ssetComp g (ssetComp (ssetComp f fi) gi)) (ssetComp g (ssetComp (ssetId Y) gi)) :=
      homotopyRel_comp_left g (homotopyRel_comp_right hfi2 gi)
    exact HomotopyRel.trans h1 (HomotopyRel.trans h2 hgi2)

private theorem pi0Map_homotopyRel {X Y : SSet} {f g : SSetMap X Y}
    (hr : HomotopyRel f g) (q : Pi0 X) : pi0Map f q = pi0Map g q := by
  induction hr with
  | refl _ => rfl
  | step hs =>
    rcases hs with ⟨H, h0, h1⟩
    refine Quot.inductionOn q (fun x => ?_)
    apply Quot.sound
    let s0 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
    let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
    let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
    refine ⟨H.app 1 (X.map s0 x, simplexId 1), ?_, ?_⟩
    · have hid : simplexComp s0 d1 = simplexId 0 :=
        simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
      have hx : X.map d1 (X.map s0 x) = x :=
        (X.map_comp s0 d1 x).symm.trans ((congrArg (fun k => X.map k x) hid).trans (X.map_id 0 x))
      have hnat := (H.naturality d1 (X.map s0 x, simplexId 1)).symm
      have he0 := congrArg (fun (k : SSetMap X Y) => k.app 0 x) h0
      refine hnat.trans ?_
      change H.app 0 (X.map d1 (X.map s0 x), simplexComp (simplexId 1) d1) = _
      rw [hx]
      exact he0
    · have hid : simplexComp s0 d0 = simplexId 0 :=
        simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
      have hx : X.map d0 (X.map s0 x) = x :=
        (X.map_comp s0 d0 x).symm.trans ((congrArg (fun k => X.map k x) hid).trans (X.map_id 0 x))
      have hnat := (H.naturality d0 (X.map s0 x, simplexId 1)).symm
      have he1 := congrArg (fun (k : SSetMap X Y) => k.app 0 x) h1
      refine hnat.trans ?_
      change H.app 0 (X.map d0 (X.map s0 x), simplexComp (simplexId 1) d0) = _
      rw [hx]
      exact he1
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem sHomPrecomp_comp {C : SmallCat} {X Y W : sPSh C}
    (f : sPShMap X Y) (g : sPShMap Y W) (Z : sPSh C) :
    sHomPrecomp (sPShComp g f) Z = ssetComp (sHomPrecomp f Z) (sHomPrecomp g Z) := by
  apply ssetMap_ext
  intro n φ
  apply sPShMap_ext
  intro c k p
  rfl

private theorem sHomPrecomp_id {C : SmallCat} (X Z : sPSh C) :
    sHomPrecomp (sPShId X) Z = ssetId (sHom X Z) := by
  apply ssetMap_ext
  intro n φ
  apply sPShMap_ext
  intro c k p
  rfl

private theorem sHomPrecomp_globalHomotopyRel {C : SmallCat} {X Y : sPSh C}
    {f g : sPShMap X Y} (hr : GlobalHomotopyRel f g) (Z : sPSh C) :
    HomotopyRel (sHomPrecomp f Z) (sHomPrecomp g Z) := by
  induction hr with
  | refl a => exact HomotopyRel.refl (sHomPrecomp a Z)
  | step hs =>
    rcases hs with ⟨H, h0, h1⟩
    let Hstar : SSetMap (ssetProd (sHom Y Z) (stdSimplex 1)) (sHom X Z) :=
      { app := fun n p =>
          { app := fun c =>
              { app := fun k q => (p.1.app c).app k ((H.app c).app k (q.1, simplexComp p.2 q.2), q.2)
                naturality := fun θ q => by
                  have hnat1 := (p.1.app c).naturality θ ((H.app c).app _ (q.1, simplexComp p.2 q.2), q.2)
                  have hnat2 := (H.app c).naturality θ (q.1, simplexComp p.2 q.2)
                  change (p.1.app c).app _ ((H.app c).app _ (((sPShTensor X (stdSimplex 1)).obj c).map θ (q.1, simplexComp p.2 q.2)), simplexComp q.2 θ) = _
                  rw [hnat2]
                  exact hnat1 }
            naturality := fun {c d} α => by
              apply ssetMap_ext
              intro k q
              have hp := congrArg (fun (w : SSetMap ((sPShTensor Y (stdSimplex n)).obj c) (Z.obj d)) =>
                  w.app k ((H.app c).app k (q.1, simplexComp p.2 q.2), q.2)) (p.1.naturality α)
              have hh := congrArg (fun (w : SSetMap ((sPShTensor X (stdSimplex 1)).obj c) (Y.obj d)) =>
                  w.app k (q.1, simplexComp p.2 q.2)) (H.naturality α)
              change (p.1.app d).app k ((ssetComp (H.app d) ((sPShTensor X (stdSimplex 1)).map α)).app k (q.1, simplexComp p.2 q.2), q.2) =
                (Z.map α).app k ((p.1.app c).app k ((H.app c).app k (q.1, simplexComp p.2 q.2), q.2))
              rw [hh]
              exact hp }
        naturality := fun θ p => by
          apply sPShMap_ext
          intro c k q
          rfl }
    refine HomotopyRel.step ⟨Hstar, ?_, ?_⟩
    · apply ssetMap_ext; intro n φ
      apply sPShMap_ext; intro c k q
      have h0' := congrArg (fun (w : sPShMap X Y) => (w.app c).app k q.1) h0
      exact congrArg (fun y => (φ.app c).app k (y, q.2)) h0'
    · apply ssetMap_ext; intro n φ
      apply sPShMap_ext; intro c k q
      have h1' := congrArg (fun (w : sPShMap X Y) => (w.app c).app k q.1) h1
      exact congrArg (fun y => (φ.app c).app k (y, q.2)) h1'
  | symm _ ih => exact HomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2

private def sHomEvalZero {C : SmallCat} {X Y : sPSh C} (φ : (sHom X Y).obj 0) : sPShMap X Y where
  app := fun c =>
    { app := fun n x => (φ.app c).app n (x, { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ })
      naturality := fun θ x => (φ.app c).naturality θ (x, { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }) }
  naturality := fun {c d} g => by
    apply ssetMap_ext; intro n x
    exact congrArg (fun (w : SSetMap ((sPShTensor X (stdSimplex 0)).obj c) (Y.obj d)) =>
        w.app n (x, { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }))
      (φ.naturality g)

private def sHomMkZero {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) : (sHom X Y).obj 0 where
  app := fun c =>
    { app := fun n p => (f.app c).app n p.1
      naturality := fun θ p => (f.app c).naturality θ p.1 }
  naturality := fun {c d} g => by
    apply ssetMap_ext; intro n p
    exact congrArg (fun (w : SSetMap (X.obj c) (Y.obj d)) => w.app n p.1) (f.naturality g)

private theorem sHomEvalZero_mkZero {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) :
    sHomEvalZero (sHomMkZero f) = f := by
  apply sPShMap_ext; intro c n x; rfl

private theorem pi0_sHom_eq_implies_globalHomotopyRel {C : SmallCat} {X Y : sPSh C}
    {φ ψ : (sHom X Y).obj 0}
    (h : Quot.mk (Pi0Rel (sHom X Y)) φ = Quot.mk (Pi0Rel (sHom X Y)) ψ) :
    GlobalHomotopyRel (sHomEvalZero φ) (sHomEvalZero ψ) := by
  let P : Pi0 (sHom X Y) → Prop :=
    Quot.lift (fun α => GlobalHomotopyRel (sHomEvalZero φ) (sHomEvalZero α)) (by
      intro a b ⟨H, ha, hb⟩
      have hab : GlobalHomotopic (sHomEvalZero a) (sHomEvalZero b) := by
        refine ⟨H, ?_, ?_⟩
        · apply sPShMap_ext; intro c n x
          exact congrArg (fun (w : (sHom X Y).obj 0) => (sHomEvalZero w).app c |>.app n x) ha
        · apply sPShMap_ext; intro c n x
          exact congrArg (fun (w : (sHom X Y).obj 0) => (sHomEvalZero w).app c |>.app n x) hb
      exact propext
        ⟨fun h1 => GlobalHomotopyRel.trans h1 (GlobalHomotopyRel.step hab),
         fun h1 => GlobalHomotopyRel.trans h1 (GlobalHomotopyRel.symm (GlobalHomotopyRel.step hab))⟩)
  have hP : P (Quot.mk (Pi0Rel (sHom X Y)) φ) := GlobalHomotopyRel.refl _
  rw [h] at hP
  exact hP

private theorem globalHomotopyRel_implies_pi0_sHom_eq {C : SmallCat} {X Y : sPSh C}
    {f g : sPShMap X Y} (hr : GlobalHomotopyRel f g) :
    Quot.mk (Pi0Rel (sHom X Y)) (sHomMkZero f) = Quot.mk (Pi0Rel (sHom X Y)) (sHomMkZero g) := by
  induction hr with
  | refl _ => rfl
  | step hs =>
    rcases hs with ⟨H, h0, h1⟩
    apply Quot.sound
    refine ⟨H, ?_, ?_⟩
    · apply sPShMap_ext; intro c n p
      exact congrArg (fun (w : sPShMap X Y) => (w.app c).app n p.1) h0
    · apply sPShMap_ext; intro c n p
      exact congrArg (fun (w : sPShMap X Y) => (w.app c).app n p.1) h1
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem globalHomotopyRel_comp_left {C : SmallCat} {X Y Z : sPSh C}
    (h : sPShMap Y Z) {f g : sPShMap X Y} (hr : GlobalHomotopyRel f g) :
    GlobalHomotopyRel (sPShComp h f) (sPShComp h g) := by
  induction hr with
  | refl a => exact GlobalHomotopyRel.refl (sPShComp h a)
  | step hs =>
    rcases hs with ⟨H, h0, h1⟩
    refine GlobalHomotopyRel.step ⟨sPShComp h H, ?_, ?_⟩
    · apply sPShMap_ext; intro c n x
      exact congrArg ((h.app c).app n) (congrArg (fun (w : sPShMap X Y) => (w.app c).app n x) h0)
    · apply sPShMap_ext; intro c n x
      exact congrArg ((h.app c).app n) (congrArg (fun (w : sPShMap X Y) => (w.app c).app n x) h1)
  | symm _ ih => exact GlobalHomotopyRel.symm ih
  | trans _ _ ih1 ih2 => exact GlobalHomotopyRel.trans ih1 ih2

private theorem part1_fundamental (site : Site) :
    (∀ {X Y : sPSh site.C} (f : sPShMap X Y),
      IsGlobalHomotopyEquiv f → IsCechLocalEquiv site f) ∧
    (∀ (c : site.C.Obj) (S : Sieve site.C c),
      site.top.J c S → IsCechLocalEquiv site (discSPShMap (sieveIncl S))) ∧
    (∀ {X Y Z : sPSh site.C} (f : sPShMap X Y) (g : sPShMap Y Z),
      IsCechLocalEquiv site f → IsCechLocalEquiv site g →
      IsCechLocalEquiv site (sPShComp g f)) ∧
    (∀ {X Y : sPSh site.C} (f : sPShMap X Y),
      IsCechLocal site X → IsCechLocal site Y →
      (IsCechLocalEquiv site f ↔ IsGlobalHomotopyEquiv f)) := by
  have h1 : ∀ {X Y : sPSh site.C} (f : sPShMap X Y),
      IsGlobalHomotopyEquiv f → IsCechLocalEquiv site f := by
    intro X Y f ⟨g, hgf, hfg⟩ Z _
    refine ⟨sHomPrecomp g Z, ?_, ?_⟩
    · rw [← sHomPrecomp_comp, ← sHomPrecomp_id]
      exact sHomPrecomp_globalHomotopyRel hfg Z
    · rw [← sHomPrecomp_comp, ← sHomPrecomp_id]
      exact sHomPrecomp_globalHomotopyRel hgf Z
  refine ⟨h1, ?_, ?_, ?_⟩
  · intro c S hS Z hZ
    exact hZ c S hS
  · intro X Y Z f g hf hg W hW
    rw [sHomPrecomp_comp]
    exact isHomotopyEquiv_comp (hg W hW) (hf W hW)
  · intro X Y f hX hY
    refine ⟨fun hf => ?_, h1 f⟩
    rcases hf X hX with ⟨Φ, hΦ1, hΦ2⟩
    rcases hf Y hY with ⟨Ψ, hΨ1, _⟩
    let g0 : (sHom Y X).obj 0 := Φ.app 0 (sHomMkZero (sPShId X))
    let g : sPShMap Y X := sHomEvalZero g0
    have hgf_pi0 : Quot.mk (Pi0Rel (sHom X X)) ((sHomPrecomp f X).app 0 g0) =
        Quot.mk (Pi0Rel (sHom X X)) (sHomMkZero (sPShId X)) := by
      have h := pi0Map_homotopyRel hΦ2 (Quot.mk (Pi0Rel (sHom X X)) (sHomMkZero (sPShId X)))
      exact h
    have hgf_rel : GlobalHomotopyRel (sPShComp g f) (sPShId X) := by
      have h := pi0_sHom_eq_implies_globalHomotopyRel hgf_pi0
      have heq1 : sHomEvalZero ((sHomPrecomp f X).app 0 g0) = sPShComp g f := by
        apply sPShMap_ext; intro c n x; rfl
      rw [heq1, sHomEvalZero_mkZero] at h
      exact h
    have hfgf : GlobalHomotopyRel (sPShComp (sPShComp f g) f) (sPShComp (sPShId Y) f) := by
      have h := globalHomotopyRel_comp_left f hgf_rel
      have hl : sPShComp f (sPShComp g f) = sPShComp (sPShComp f g) f := by
        apply sPShMap_ext; intro c n x; rfl
      have hr : sPShComp f (sPShId X) = sPShComp (sPShId Y) f := by
        apply sPShMap_ext; intro c n x; rfl
      rw [hl, hr] at h
      exact h
    have hpi0_eq : pi0Map (sHomPrecomp f Y) (Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShComp f g))) =
        pi0Map (sHomPrecomp f Y) (Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShId Y))) := by
      have h := globalHomotopyRel_implies_pi0_sHom_eq hfgf
      have hl : (sHomPrecomp f Y).app 0 (sHomMkZero (sPShComp f g)) =
          sHomMkZero (sPShComp (sPShComp f g) f) := by
        apply sPShMap_ext; intro c n p; rfl
      have hr : (sHomPrecomp f Y).app 0 (sHomMkZero (sPShId Y)) =
          sHomMkZero (sPShComp (sPShId Y) f) := by
        apply sPShMap_ext; intro c n p; rfl
      change Quot.mk (Pi0Rel (sHom X Y)) ((sHomPrecomp f Y).app 0 (sHomMkZero (sPShComp f g))) =
        Quot.mk (Pi0Rel (sHom X Y)) ((sHomPrecomp f Y).app 0 (sHomMkZero (sPShId Y)))
      rw [hl, hr]
      exact h
    have hfg_pi0 : Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShComp f g)) =
        Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShId Y)) := by
      have hL := pi0Map_homotopyRel hΨ1 (Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShComp f g)))
      have hR := pi0Map_homotopyRel hΨ1 (Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShId Y)))
      have hcomp : pi0Map (ssetComp Ψ (sHomPrecomp f Y))
            (Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShComp f g))) =
          pi0Map (ssetComp Ψ (sHomPrecomp f Y))
            (Quot.mk (Pi0Rel (sHom Y Y)) (sHomMkZero (sPShId Y))) :=
        congrArg (pi0Map Ψ) hpi0_eq
      exact hL.symm.trans (hcomp.trans hR)
    have hfg_rel : GlobalHomotopyRel (sPShComp f g) (sPShId Y) := by
      have h := pi0_sHom_eq_implies_globalHomotopyRel hfg_pi0
      rw [sHomEvalZero_mkZero, sHomEvalZero_mkZero] at h
      exact h
    exact ⟨g, hgf_rel, hfg_rel⟩

/-! ### Part 2: Discrete Mapping Spaces, Sheaves, Grothendieck Sheafification, and Local Bijectivity -/

private theorem discSSet_homotopyRel_eq {A B : Type} {f g : SSetMap (discSSet A) (discSSet B)}
    (hr : HomotopyRel f g) : f = g := by
  induction hr with
  | refl _ => rfl
  | @step f' g' hs =>
    rcases hs with ⟨H, h0, h1⟩
    apply ssetMap_ext
    intro n a
    let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
    let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
    let v0 : SimplexHom 0 n := { toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩, mono := fun _ => Nat.le_refl _ }
    have hfn : f'.app n a = f'.app 0 a := (f'.naturality v0 a).symm
    have hgn : g'.app n a = g'.app 0 a := (g'.naturality v0 a).symm
    have he0 : f'.app 0 a = H.app 0 (a, d1) :=
      (congrArg (fun (k : SSetMap (discSSet A) (discSSet B)) => k.app 0 a) h0).symm
    have he1 : g'.app 0 a = H.app 0 (a, d0) :=
      (congrArg (fun (k : SSetMap (discSSet A) (discSSet B)) => k.app 0 a) h1).symm
    have hH0 : H.app 0 (a, d1) = H.app 1 (a, simplexId 1) := H.naturality d1 (a, simplexId 1)
    have hH1 : H.app 0 (a, d0) = H.app 1 (a, simplexId 1) := H.naturality d0 (a, simplexId 1)
    rw [hfn, hgn, he0, he1, hH0, hH1]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem discSSet_isHomotopyEquiv_iff {A B : Type} (φ : A → B) :
    IsHomotopyEquiv ({ app := fun _ => φ, naturality := fun _ _ => rfl } :
      SSetMap (discSSet A) (discSSet B)) ↔
    ∃ ψ : B → A, (∀ a, ψ (φ a) = a) ∧ (∀ b, φ (ψ b) = b) := by
  constructor
  · intro ⟨g, hgf, hfg⟩
    have hgf' := discSSet_homotopyRel_eq hgf
    have hfg' := discSSet_homotopyRel_eq hfg
    refine ⟨g.app 0, fun a => ?_, fun b => ?_⟩
    · exact congrArg (fun (k : SSetMap (discSSet A) (discSSet A)) => k.app 0 a) hgf'
    · exact congrArg (fun (k : SSetMap (discSSet B) (discSSet B)) => k.app 0 b) hfg'
  · intro ⟨ψ, h1, h2⟩
    refine ⟨{ app := fun _ => ψ, naturality := fun _ _ => rfl }, ?_, ?_⟩
    · have heq : ssetComp { app := fun _ => ψ, naturality := fun _ _ => rfl }
          ({ app := fun _ => φ, naturality := fun _ _ => rfl } : SSetMap (discSSet A) (discSSet B)) =
          ssetId (discSSet A) :=
        ssetMap_ext (fun _ a => h1 a)
      rw [heq]; exact HomotopyRel.refl _
    · have heq : ssetComp ({ app := fun _ => φ, naturality := fun _ _ => rfl } :
          SSetMap (discSSet A) (discSSet B)) { app := fun _ => ψ, naturality := fun _ _ => rfl } =
          ssetId (discSSet B) :=
        ssetMap_ext (fun _ b => h2 b)
      rw [heq]; exact HomotopyRel.refl _

private def sHomToDiscMap {C : SmallCat} (X : sPSh C) (G : PSh C) :
    SSetMap (sHom X (discSPSh G)) (discSSet (PShMap (pi0PSh X) G)) where
  app := fun n φ =>
    { app := fun c =>
        Quot.lift (fun x => (φ.app c).app 0 (x, { toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩, mono := fun _ => Nat.le_refl _ })) (by
          intro x y ⟨e, hx, hy⟩
          let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
          let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
          let c1 : SimplexHom 1 n := { toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩, mono := fun _ => Nat.le_refl _ }
          have h1 := (φ.app c).naturality d1 (e, c1)
          have h2 := (φ.app c).naturality d0 (e, c1)
          change (φ.app c).app 0 ((X.obj c).map d1 e, _) = (φ.app c).app 1 (e, c1) at h1
          change (φ.app c).app 0 ((X.obj c).map d0 e, _) = (φ.app c).app 1 (e, c1) at h2
          rw [hx] at h1
          rw [hy] at h2
          exact h1.trans h2.symm)
      naturality := fun {c d} g q =>
        Quot.inductionOn q (fun x => by
          exact congrArg (fun (w : SSetMap ((sPShTensor X (stdSimplex n)).obj c) ((discSPSh G).obj d)) =>
              w.app 0 (x, { toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩, mono := fun _ => Nat.le_refl _ }))
            (φ.naturality g)) }
  naturality := fun {m n} θ φ => by
    apply pshMap_ext
    intro c q
    refine Quot.inductionOn q (fun x => ?_)
    let s0 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
    let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
    let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
    let edge : SimplexHom 1 n :=
      { toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ n⟩ | _ + 1 => θ.toFun ⟨0, Nat.zero_lt_succ m⟩
        mono := fun {i j} hij => by
          generalize i.val = a at hij ⊢
          generalize j.val = b at hij ⊢
          match a, b with
          | 0, _ => exact Nat.zero_le _
          | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
          | _ + 1, _ + 1 => exact Nat.le_refl _ }
    have hid1 : simplexComp s0 d1 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hid0 : simplexComp s0 d0 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hx1 : (X.obj c).map d1 ((X.obj c).map s0 x) = x :=
      ((X.obj c).map_comp s0 d1 x).symm.trans ((congrArg (fun k => (X.obj c).map k x) hid1).trans ((X.obj c).map_id 0 x))
    have hx0 : (X.obj c).map d0 ((X.obj c).map s0 x) = x :=
      ((X.obj c).map_comp s0 d0 x).symm.trans ((congrArg (fun k => (X.obj c).map k x) hid0).trans ((X.obj c).map_id 0 x))
    have h1 := (φ.app c).naturality d1 ((X.obj c).map s0 x, edge)
    have h2 := (φ.app c).naturality d0 ((X.obj c).map s0 x, edge)
    change (φ.app c).app 0 ((X.obj c).map d1 ((X.obj c).map s0 x), simplexComp edge d1) = _ at h1
    change (φ.app c).app 0 ((X.obj c).map d0 ((X.obj c).map s0 x), simplexComp edge d0) = _ at h2
    rw [hx1] at h1
    rw [hx0] at h2
    have he1 : simplexComp edge d1 = { toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩, mono := fun _ => Nat.le_refl _ } :=
      simplexHom_ext (fun _ => rfl)
    have he0 : simplexComp edge d0 = simplexComp θ { toFun := fun _ => ⟨0, Nat.zero_lt_succ m⟩, mono := fun _ => Nat.le_refl _ } :=
      simplexHom_ext (fun _ => rfl)
    rw [he1] at h1
    rw [he0] at h2
    exact h2.trans h1.symm

private def discMapToSHom {C : SmallCat} (X : sPSh C) (G : PSh C) :
    SSetMap (discSSet (PShMap (pi0PSh X) G)) (sHom X (discSPSh G)) where
  app := fun _ ψ =>
    { app := fun c =>
        { app := fun k p =>
            ψ.app c (Quot.mk (Pi0Rel (X.obj c))
              ((X.obj c).map { toFun := fun _ => ⟨0, Nat.zero_lt_succ k⟩, mono := fun _ => Nat.le_refl _ } p.1))
          naturality := fun {m k} θ p => by
            let v0m : SimplexHom 0 m := { toFun := fun _ => ⟨0, Nat.zero_lt_succ m⟩, mono := fun _ => Nat.le_refl _ }
            let v0k : SimplexHom 0 k := { toFun := fun _ => ⟨0, Nat.zero_lt_succ k⟩, mono := fun _ => Nat.le_refl _ }
            let e : SimplexHom 1 k :=
              { toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ k⟩ | _ + 1 => θ.toFun ⟨0, Nat.zero_lt_succ m⟩
                mono := fun {i j} hij => by
                  generalize i.val = a at hij ⊢
                  generalize j.val = b at hij ⊢
                  match a, b with
                  | 0, _ => exact Nat.zero_le _
                  | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
                  | _ + 1, _ + 1 => exact Nat.le_refl _ }
            have hq : Quot.mk (Pi0Rel (X.obj c)) ((X.obj c).map v0k p.1) =
                Quot.mk (Pi0Rel (X.obj c)) ((X.obj c).map v0m ((X.obj c).map θ p.1)) := by
              apply Quot.sound
              refine ⟨(X.obj c).map e p.1, ?_, ?_⟩
              · rw [← (X.obj c).map_comp]; rfl
              · rw [← (X.obj c).map_comp, ← (X.obj c).map_comp]; rfl
            exact congrArg (ψ.app c) hq.symm }
      naturality := fun {c d} g => by
        apply ssetMap_ext; intro k p
        let v0k : SimplexHom 0 k := { toFun := fun _ => ⟨0, Nat.zero_lt_succ k⟩, mono := fun _ => Nat.le_refl _ }
        have hnat := ψ.naturality g (Quot.mk (Pi0Rel (X.obj c)) ((X.obj c).map v0k p.1))
        have hX := (X.map g).naturality v0k p.1
        change ψ.app d (Quot.mk (Pi0Rel (X.obj d)) ((X.obj d).map v0k ((X.map g).app k p.1))) =
          G.map g (ψ.app c (Quot.mk (Pi0Rel (X.obj c)) ((X.obj c).map v0k p.1)))
        rw [← hX]
        exact hnat }
  naturality := fun _ _ => by
    apply sPShMap_ext; intro c k p; rfl

private theorem sHom_disc_iso {C : SmallCat} (X : sPSh C) (G : PSh C) :
    ssetComp (sHomToDiscMap X G) (discMapToSHom X G) = ssetId (discSSet (PShMap (pi0PSh X) G)) ∧
    ssetComp (discMapToSHom X G) (sHomToDiscMap X G) = ssetId (sHom X (discSPSh G)) := by
  constructor
  · apply ssetMap_ext; intro n ψ
    apply pshMap_ext; intro c q
    refine Quot.inductionOn q (fun x => ?_)
    have hid : (X.obj c).map { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ } x = x := by
      have h : ({ toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ } : SimplexHom 0 0) = simplexId 0 :=
        simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
      rw [h]; exact (X.obj c).map_id 0 x
    change ψ.app c (Quot.mk (Pi0Rel (X.obj c)) ((X.obj c).map _ x)) = ψ.app c (Quot.mk (Pi0Rel (X.obj c)) x)
    rw [hid]
  · apply ssetMap_ext; intro n φ
    apply sPShMap_ext; intro c k p
    cases p with | mk x u =>
    let v0k : SimplexHom 0 k := { toFun := fun _ => ⟨0, Nat.zero_lt_succ k⟩, mono := fun _ => Nat.le_refl _ }
    have hnat := (φ.app c).naturality v0k (x, u)
    change (φ.app c).app 0 ((X.obj c).map v0k x, simplexComp u v0k) = (φ.app c).app k (x, u) at hnat
    let s0 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
    let d1 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
    let d0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
    let edge : SimplexHom 1 n :=
      { toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ n⟩ | _ + 1 => u.toFun ⟨0, Nat.zero_lt_succ k⟩
        mono := fun {i j} hij => by
          generalize i.val = a at hij ⊢
          generalize j.val = b at hij ⊢
          match a, b with
          | 0, _ => exact Nat.zero_le _
          | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
          | _ + 1, _ + 1 => exact Nat.le_refl _ }
    let x0 := (X.obj c).map v0k x
    have hid1 : simplexComp s0 d1 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hid0 : simplexComp s0 d0 = simplexId 0 :=
      simplexHom_ext (fun i => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).symm)
    have hx1 : (X.obj c).map d1 ((X.obj c).map s0 x0) = x0 :=
      ((X.obj c).map_comp s0 d1 x0).symm.trans ((congrArg (fun w => (X.obj c).map w x0) hid1).trans ((X.obj c).map_id 0 x0))
    have hx0 : (X.obj c).map d0 ((X.obj c).map s0 x0) = x0 :=
      ((X.obj c).map_comp s0 d0 x0).symm.trans ((congrArg (fun w => (X.obj c).map w x0) hid0).trans ((X.obj c).map_id 0 x0))
    have h1 := (φ.app c).naturality d1 ((X.obj c).map s0 x0, edge)
    have h2 := (φ.app c).naturality d0 ((X.obj c).map s0 x0, edge)
    change (φ.app c).app 0 ((X.obj c).map d1 ((X.obj c).map s0 x0), simplexComp edge d1) = _ at h1
    change (φ.app c).app 0 ((X.obj c).map d0 ((X.obj c).map s0 x0), simplexComp edge d0) = _ at h2
    rw [hx1] at h1
    rw [hx0] at h2
    have he1 : simplexComp edge d1 = { toFun := fun _ => ⟨0, Nat.zero_lt_succ n⟩, mono := fun _ => Nat.le_refl _ } :=
      simplexHom_ext (fun _ => rfl)
    have he0 : simplexComp edge d0 = simplexComp u v0k :=
      simplexHom_ext (fun _ => rfl)
    rw [he1] at h1
    rw [he0] at h2
    exact h1.trans (h2.symm.trans hnat)

private theorem sHomPrecomp_disc_iff {C : SmallCat} {X Y : sPSh C} (f : sPShMap X Y) (G : PSh C) :
    IsHomotopyEquiv (sHomPrecomp f (discSPSh G)) ↔
    ∃ ψ : PShMap (pi0PSh X) G → PShMap (pi0PSh Y) G,
      (∀ α, ψ (pshComp α (pi0PShMap f)) = α) ∧
      (∀ β, pshComp (ψ β) (pi0PShMap f) = β) := by
  have ⟨hX1, hX2⟩ := sHom_disc_iso X G
  have ⟨hY1, hY2⟩ := sHom_disc_iso Y G
  let pre : SSetMap (discSSet (PShMap (pi0PSh Y) G)) (discSSet (PShMap (pi0PSh X) G)) :=
    { app := fun _ α => pshComp α (pi0PShMap f), naturality := fun _ _ => rfl }
  have hcomm1 : ssetComp (sHomToDiscMap X G) (sHomPrecomp f (discSPSh G)) =
      ssetComp pre (sHomToDiscMap Y G) := by
    apply ssetMap_ext; intro n φ
    apply pshMap_ext; intro c q
    refine Quot.inductionOn q (fun _ => rfl)
  have hcomm2 : ssetComp (sHomPrecomp f (discSPSh G)) (discMapToSHom Y G) =
      ssetComp (discMapToSHom X G) pre := by
    apply ssetMap_ext; intro n α
    apply sPShMap_ext; intro c k p
    let v0k : SimplexHom 0 k := { toFun := fun _ => ⟨0, Nat.zero_lt_succ k⟩, mono := fun _ => Nat.le_refl _ }
    change α.app c (Quot.mk (Pi0Rel (Y.obj c)) ((Y.obj c).map v0k ((f.app c).app k p.1))) =
      α.app c (Quot.mk (Pi0Rel (Y.obj c)) ((f.app c).app 0 ((X.obj c).map v0k p.1)))
    rw [(f.app c).naturality v0k p.1]
  rw [← discSSet_isHomotopyEquiv_iff]
  constructor
  · intro hf
    have hpre : pre = ssetComp (sHomToDiscMap X G) (ssetComp (sHomPrecomp f (discSPSh G)) (discMapToSHom Y G)) := by
      rw [hcomm2]
      apply ssetMap_ext; intro n α
      exact (congrArg (fun (k : SSetMap _ _) => k.app n (pre.app n α)) hX1).symm
    change IsHomotopyEquiv pre
    rw [hpre]
    have h1 : IsHomotopyEquiv (sHomToDiscMap X G) :=
      ⟨discMapToSHom X G, by rw [hX2]; exact HomotopyRel.refl _, by rw [hX1]; exact HomotopyRel.refl _⟩
    have h2 : IsHomotopyEquiv (discMapToSHom Y G) :=
      ⟨sHomToDiscMap Y G, by rw [hY1]; exact HomotopyRel.refl _, by rw [hY2]; exact HomotopyRel.refl _⟩
    exact isHomotopyEquiv_comp (isHomotopyEquiv_comp h2 hf) h1
  · intro hpre
    have hf : sHomPrecomp f (discSPSh G) =
        ssetComp (discMapToSHom X G) (ssetComp pre (sHomToDiscMap Y G)) := by
      rw [← hcomm1]
      apply ssetMap_ext; intro n φ
      exact (congrArg (fun (k : SSetMap _ _) => k.app n ((sHomPrecomp f (discSPSh G)).app n φ)) hX2).symm
    rw [hf]
    have h1 : IsHomotopyEquiv (discMapToSHom X G) :=
      ⟨sHomToDiscMap X G, by rw [hX1]; exact HomotopyRel.refl _, by rw [hX2]; exact HomotopyRel.refl _⟩
    have h2 : IsHomotopyEquiv (sHomToDiscMap Y G) :=
      ⟨discMapToSHom Y G, by rw [hY2]; exact HomotopyRel.refl _, by rw [hY1]; exact HomotopyRel.refl _⟩
    exact isHomotopyEquiv_comp (isHomotopyEquiv_comp h2 hpre) h1

private def pi0DiscToPSh {C : SmallCat} (F : PSh C) : PShMap (pi0PSh (discSPSh F)) F where
  app := fun _ => Quot.lift (fun x => x) (fun _ _ ⟨_, h1, h2⟩ => h1.symm.trans h2)
  naturality := fun _ q => Quot.inductionOn q (fun _ => rfl)

private def pshToPi0Disc {C : SmallCat} (F : PSh C) : PShMap F (pi0PSh (discSPSh F)) where
  app := fun c x => Quot.mk (Pi0Rel (discSSet (F.obj c))) x
  naturality := fun _ _ => rfl

private theorem pi0Disc_iso {C : SmallCat} (F : PSh C) :
    pshComp (pi0DiscToPSh F) (pshToPi0Disc F) = pshId F ∧
    pshComp (pshToPi0Disc F) (pi0DiscToPSh F) = pshId (pi0PSh (discSPSh F)) :=
  ⟨pshMap_ext (fun _ _ => rfl),
   pshMap_ext (fun _ q => Quot.inductionOn q (fun _ => rfl))⟩

private theorem sHomPrecomp_disc_disc_iff {C : SmallCat} {F F' : PSh C} (f : PShMap F F') (G : PSh C) :
    IsHomotopyEquiv (sHomPrecomp (discSPShMap f) (discSPSh G)) ↔
    ∃ ψ : PShMap F G → PShMap F' G,
      (∀ α, ψ (pshComp α f) = α) ∧
      (∀ β, pshComp (ψ β) f = β) := by
  rw [sHomPrecomp_disc_iff]
  have ⟨hF1, hF2⟩ := pi0Disc_iso F
  have ⟨hF'1, hF'2⟩ := pi0Disc_iso F'
  have hnat1 : pshComp (pi0DiscToPSh F') (pi0PShMap (discSPShMap f)) = pshComp f (pi0DiscToPSh F) :=
    pshMap_ext (fun _ q => Quot.inductionOn q (fun _ => rfl))
  have hnat2 : pshComp (pi0PShMap (discSPShMap f)) (pshToPi0Disc F) = pshComp (pshToPi0Disc F') f :=
    pshMap_ext (fun _ _ => rfl)
  constructor
  · intro ⟨ψ, h1, h2⟩
    refine ⟨fun β => pshComp (ψ (pshComp β (pi0DiscToPSh F))) (pshToPi0Disc F'), fun α => ?_, fun β => ?_⟩
    · have hcomp : pshComp (pshComp α f) (pi0DiscToPSh F) =
          pshComp (pshComp α (pi0DiscToPSh F')) (pi0PShMap (discSPShMap f)) := by
        apply pshMap_ext; intro c q; refine Quot.inductionOn q (fun _ => rfl)
      dsimp only
      rw [hcomp, h1]
      apply pshMap_ext; intro c x; rfl
    · apply pshMap_ext; intro c x
      have h := congrArg (fun (k : PShMap (pi0PSh (discSPSh F)) G) => k.app c (Quot.mk _ x))
        (h2 (pshComp β (pi0DiscToPSh F)))
      exact h
  · intro ⟨ψ, h1, h2⟩
    refine ⟨fun β => pshComp (ψ (pshComp β (pshToPi0Disc F))) (pi0DiscToPSh F'), fun α => ?_, fun β => ?_⟩
    · have hcomp : pshComp (pshComp α (pi0PShMap (discSPShMap f))) (pshToPi0Disc F) =
          pshComp (pshComp α (pshToPi0Disc F')) f := by
        apply pshMap_ext; intro c x; rfl
      dsimp only
      rw [hcomp, h1]
      apply pshMap_ext; intro c q; refine Quot.inductionOn q (fun _ => rfl)
    · apply pshMap_ext; intro c q
      refine Quot.inductionOn q (fun x => ?_)
      have h := congrArg (fun (k : PShMap F G) => k.app c x) (h2 (pshComp β (pshToPi0Disc F)))
      exact h

private theorem part2a_sheaf_iff_cechLocal (site : Site) (F : PSh site.C) :
    IsSheaf site F ↔ IsCechLocal site (discSPSh F) := by
  constructor
  · intro hSh c S hS
    rw [sHomPrecomp_disc_disc_iff]
    let evalYoneda : PShMap (yoneda site.C c) F → F.obj c := fun α => α.app c (site.C.id c)
    let mkYoneda : F.obj c → PShMap (yoneda site.C c) F :=
      fun x => { app := fun _ g => F.map g x, naturality := fun g h => F.map_comp h g x }
    have hinv : ∀ m : PShMap (sievePSh S) F, ∃ x : F.obj c,
        ∀ d (g : (sievePSh S).obj d), F.map g.1 x = m.app d g :=
      fun m => (hSh c S hS m).1
    refine ⟨fun m => mkYoneda (Classical.choose (hinv m)), fun α => ?_, fun m => ?_⟩
    · apply pshMap_ext; intro d g
      have hspec := Classical.choose_spec (hinv (pshComp α (sieveIncl S)))
      have hu := (hSh c S hS (pshComp α (sieveIncl S))).2
        (Classical.choose (hinv (pshComp α (sieveIncl S)))) (evalYoneda α) (fun e k => by
          rw [hspec e k]
          have hn := α.naturality k.1 (site.C.id c)
          change α.app e k.1 = F.map k.1 (α.app c (site.C.id c))
          rw [← hn]
          exact congrArg (α.app e) (site.C.id_comp k.1).symm)
      change F.map g (Classical.choose (hinv (pshComp α (sieveIncl S)))) = α.app d g
      rw [hu]
      have hn := α.naturality g (site.C.id c)
      rw [← hn]
      exact congrArg (α.app d) (site.C.id_comp g)
    · apply pshMap_ext; intro d g
      exact Classical.choose_spec (hinv m) d g
  · intro hLoc c S hS m
    have hbij := (sHomPrecomp_disc_disc_iff (sieveIncl S) F).mp (hLoc c S hS)
    rcases hbij with ⟨ψ, h1, h2⟩
    refine ⟨⟨(ψ m).app c (site.C.id c), fun d g => ?_⟩, fun x y hxy => ?_⟩
    · have hn := (ψ m).naturality g.1 (site.C.id c)
      rw [← hn]
      have harg : (yoneda site.C c).map g.1 (site.C.id c) = g.1 := site.C.id_comp g.1
      rw [harg]
      exact congrArg (fun (k : PShMap (sievePSh S) F) => k.app d g) (h2 m)
    · let αx : PShMap (yoneda site.C c) F :=
        { app := fun _ g => F.map g x, naturality := fun g h => F.map_comp h g x }
      let αy : PShMap (yoneda site.C c) F :=
        { app := fun _ g => F.map g y, naturality := fun g h => F.map_comp h g y }
      have hcomp : pshComp αx (sieveIncl S) = pshComp αy (sieveIncl S) :=
        pshMap_ext (fun d g => hxy d g)
      have hα : αx = αy := (h1 αx).symm.trans ((congrArg ψ hcomp).trans (h1 αy))
      have hid := congrArg (fun (k : PShMap (yoneda site.C c) F) => k.app c (site.C.id c)) hα
      change F.map (site.C.id c) x = F.map (site.C.id c) y at hid
      rw [F.map_id, F.map_id] at hid
      exact hid

/-! ### Grothendieck Topology Helper Lemmas and Plus-Construction Properties -/

private def sieveInter {C : SmallCat} {c : C.Obj} (S T : Sieve C c) : Sieve C c where
  mem := fun g => S.mem g ∧ T.mem g
  downward := fun ⟨hs, ht⟩ h => ⟨S.downward hs h, T.downward ht h⟩

private theorem top_superset (site : Site) {c : site.C.Obj} {S R : Sieve site.C c}
    (hS : site.top.J c S) (hsub : ∀ {d : site.C.Obj} (g : site.C.Hom d c), S.mem g → R.mem g) :
    site.top.J c R := by
  apply site.top.transitive hS
  intro d g hg
  have hmax : sievePullback R g = maxSieve site.C d := by
    apply sieve_ext; intro e h
    exact ⟨fun _ => trivial, fun _ => hsub (site.C.comp g h) (S.downward hg h)⟩
  rw [hmax]
  exact site.top.maximal d

private theorem top_inter (site : Site) {c : site.C.Obj} {S T : Sieve site.C c}
    (hS : site.top.J c S) (hT : site.top.J c T) :
    site.top.J c (sieveInter S T) := by
  apply site.top.transitive hS
  intro d g hg
  apply top_superset site (site.top.stable hT g)
  intro e h hh
  exact ⟨S.downward hg h, hh⟩

private theorem plusRel_refl (site : Site) (F : PSh site.C) (c : site.C.Obj)
    (a : MatchingPair site F c) : PlusRel site F c a a :=
  ⟨a.sieve, a.cover, fun _ h => h, fun _ h => h, fun _ _ _ _ => rfl⟩

private theorem plusRel_symm (site : Site) (F : PSh site.C) (c : site.C.Obj)
    {a b : MatchingPair site F c} (h : PlusRel site F c a b) : PlusRel site F c b a := by
  rcases h with ⟨R, hR, hRa, hRb, hEq⟩
  exact ⟨R, hR, hRb, hRa, fun g hb ha hRg => (hEq g ha hb hRg).symm⟩

private theorem plusRel_trans (site : Site) (F : PSh site.C) (c : site.C.Obj)
    {a b d : MatchingPair site F c} (h1 : PlusRel site F c a b) (h2 : PlusRel site F c b d) :
    PlusRel site F c a d := by
  rcases h1 with ⟨R1, hR1, h1a, h1b, hEq1⟩
  rcases h2 with ⟨R2, hR2, h2b, h2d, hEq2⟩
  refine ⟨sieveInter R1 R2, top_inter site hR1 hR2,
    fun g ⟨hg1, _⟩ => h1a g hg1,
    fun g ⟨_, hg2⟩ => h2d g hg2,
    fun g ha hd ⟨hg1, hg2⟩ => ?_⟩
  have hb := h1b g hg1
  exact (hEq1 g ha hb hg1).trans (hEq2 g hb hd hg2)

private theorem plusRel_of_quot_eq {site : Site} {F : PSh site.C} {c : site.C.Obj}
    {a b : MatchingPair site F c}
    (h : Quot.mk (PlusRel site F c) a = Quot.mk (PlusRel site F c) b) :
    PlusRel site F c a b := by
  let P : (plusPSh site F).obj c → Prop :=
    Quot.lift (fun x => PlusRel site F c a x) (fun x y hxy =>
      propext ⟨fun hax => plusRel_trans site F c hax hxy,
               fun hay => plusRel_trans site F c hay (plusRel_symm site F c hxy)⟩)
  have hP : P (Quot.mk (PlusRel site F c) a) := plusRel_refl site F c a
  rw [h] at hP
  exact hP

private def plusUnit (site : Site) (F : PSh site.C) : PShMap F (plusPSh site F) where
  app := fun c x =>
    Quot.mk (PlusRel site F c)
      ⟨maxSieve site.C c, site.top.maximal c,
        { app := fun _ g => F.map g.1 x
          naturality := fun g h => F.map_comp h.1 g x }⟩
  naturality := fun {c d} g x => by
    apply Quot.sound
    refine ⟨maxSieve site.C d, site.top.maximal d, fun _ _ => trivial, fun _ _ => trivial, ?_⟩
    intro e h _ _ _
    exact (F.map_comp g h x).symm

private def IsSeparated (site : Site) (F : PSh site.C) : Prop :=
  ∀ (c : site.C.Obj) (S : Sieve site.C c), site.top.J c S →
    ∀ x y : F.obj c,
      (∀ (d : site.C.Obj) (g : (sievePSh S).obj d), F.map g.1 x = F.map g.1 y) → x = y

private theorem plusPSh_isSeparated (site : Site) (F : PSh site.C) :
    IsSeparated site (plusPSh site F) := by
  intro c S hS q1 q2 hEq
  refine Quot.inductionOn q1 (fun a => Quot.inductionOn q2 (fun b => fun h => ?_)) hEq
  apply Quot.sound
  let R : Sieve site.C c :=
    { mem := fun {d} g => ∃ (ha : a.sieve.mem g) (hb : b.sieve.mem g),
        a.family.app d ⟨g, ha⟩ = b.family.app d ⟨g, hb⟩
      downward := fun {d e} {g} ⟨ha, hb, hab⟩ k =>
        ⟨a.sieve.downward ha k, b.sieve.downward hb k, by
          have hna := a.family.naturality k ⟨g, ha⟩
          have hnb := b.family.naturality k ⟨g, hb⟩
          exact hna.trans ((congrArg (F.map k) hab).trans hnb.symm)⟩ }
  have hR : site.top.J c R := by
    apply site.top.transitive hS
    intro d g hg
    have hrel := plusRel_of_quot_eq (h d ⟨g, hg⟩)
    rcases hrel with ⟨T, hT, hTa, hTb, hTab⟩
    apply top_superset site hT
    intro e k hk
    exact ⟨hTa k hk, hTb k hk, hTab k (hTa k hk) (hTb k hk) hk⟩
  exact ⟨R, hR, fun _ ⟨ha, _, _⟩ => ha, fun _ ⟨_, hb, _⟩ => hb, fun _ _ _ ⟨_, _, hab⟩ => hab⟩

private theorem plusUnit_inj_of_separated (site : Site) {P : PSh site.C} (hP : IsSeparated site P)
    (c : site.C.Obj) {x y : P.obj c}
    (h : (plusUnit site P).app c x = (plusUnit site P).app c y) : x = y := by
  rcases plusRel_of_quot_eq h with ⟨R, hR, _, _, hEq⟩
  exact hP c R hR x y (fun d g => hEq g.1 trivial trivial g.2)

private theorem plusPSh_isSheaf_of_separated (site : Site) {P : PSh site.C}
    (hP : IsSeparated site P) : IsSheaf site (plusPSh site P) := by
  intro c S hS m
  refine ⟨?_, plusPSh_isSeparated site P c S hS⟩
  let R : Sieve site.C c :=
    { mem := fun {d} g => ∃ (hg : S.mem g) (x : P.obj d), (plusUnit site P).app d x = m.app d ⟨g, hg⟩
      downward := fun {d e} {g} ⟨hg, x, hx⟩ k =>
        ⟨S.downward hg k, P.map k x, by
          rw [(plusUnit site P).naturality k x, hx, ← m.naturality k ⟨g, hg⟩]; rfl⟩ }
  have hR : site.top.J c R := by
    apply site.top.transitive hS
    intro d g hg
    have hex : ∃ a : MatchingPair site P d, Quot.mk (PlusRel site P d) a = m.app d ⟨g, hg⟩ :=
      Quot.exists_rep (m.app d ⟨g, hg⟩)
    rcases hex with ⟨a, ha⟩
    apply top_superset site a.cover
    intro e k hk
    refine ⟨S.downward hg k, a.family.app e ⟨k, hk⟩, ?_⟩
    have hmn := m.naturality k ⟨g, hg⟩
    change m.app e ⟨site.C.comp g k, S.downward hg k⟩ = (plusPSh site P).map k (m.app d ⟨g, hg⟩) at hmn
    rw [hmn, ← ha]
    apply Quot.sound
    refine ⟨maxSieve site.C e, site.top.maximal e, fun _ _ => trivial,
      fun {w} l _ => a.sieve.downward hk l, fun {w} l _ hl _ => ?_⟩
    exact (a.family.naturality l ⟨k, hk⟩).symm
  let fam : PShMap (sievePSh R) P :=
    { app := fun d g => Classical.choose (Classical.choose_spec g.2)
      naturality := fun {d e} k g => by
        apply plusUnit_inj_of_separated site hP e
        have h1 := Classical.choose_spec (Classical.choose_spec (R.downward g.2 k))
        have h2 := Classical.choose_spec (Classical.choose_spec g.2)
        change (plusUnit site P).app e (Classical.choose (Classical.choose_spec (R.downward g.2 k))) =
          (plusUnit site P).app e (P.map k (Classical.choose (Classical.choose_spec g.2)))
        rw [h1, (plusUnit site P).naturality k, h2, ← m.naturality k ⟨g.1, Classical.choose g.2⟩]; rfl }
  refine ⟨Quot.mk (PlusRel site P c) ⟨R, hR, fam⟩, fun d g => ?_⟩
  apply plusPSh_isSeparated site P d (sievePullback R g.1) (site.top.stable hR g.1)
  intro e k
  have h1 := Classical.choose_spec (Classical.choose_spec k.2)
  have hL : (plusPSh site P).map k.1 ((plusPSh site P).map g.1 (Quot.mk (PlusRel site P c) ⟨R, hR, fam⟩)) =
      (plusUnit site P).app e (fam.app e ⟨site.C.comp g.1 k.1, k.2⟩) := by
    rw [← (plusPSh site P).map_comp g.1 k.1 (Quot.mk (PlusRel site P c) ⟨R, hR, fam⟩)]
    apply Quot.sound
    refine ⟨maxSieve site.C e, site.top.maximal e, fun {w} l _ => R.downward k.2 l,
      fun _ _ => trivial, fun {w} l hl _ _ => ?_⟩
    exact fam.naturality l ⟨site.C.comp g.1 k.1, k.2⟩
  have hR' : (plusPSh site P).map k.1 (m.app d g) = m.app e ⟨site.C.comp g.1 k.1, S.downward g.2 k.1⟩ :=
    (m.naturality k.1 g).symm
  rw [hL, hR']
  exact h1

private theorem part2b_sheafify_isSheaf (site : Site) (F : PSh site.C) :
    IsSheaf site (sheafify site F) :=
  plusPSh_isSheaf_of_separated site (plusPSh_isSeparated site F)

private def sheafifyUnit (site : Site) (F : PSh site.C) : PShMap F (sheafify site F) :=
  pshComp (plusUnit site (plusPSh site F)) (plusUnit site F)

private noncomputable def plusLift {site : Site} {F G : PSh site.C} (hG : IsSheaf site G) (α : PShMap F G) :
    PShMap (plusPSh site F) G where
  app := fun c =>
    Quot.lift (fun a => Classical.choose (hG c a.sieve a.cover (pshComp α a.family)).1) (by
      intro a b ⟨R, hR, hRa, hRb, hEq⟩
      have ha := Classical.choose_spec (hG c a.sieve a.cover (pshComp α a.family)).1
      have hb := Classical.choose_spec (hG c b.sieve b.cover (pshComp α b.family)).1
      exact (hG c R hR (pshComp α a.family |> fun _ =>
        { app := fun d g => α.app d (a.family.app d ⟨g.1, hRa g.1 g.2⟩)
          naturality := fun {d e} k g => by
            have hn := (pshComp α a.family).naturality k ⟨g.1, hRa g.1 g.2⟩
            exact hn })).2 _ _ (fun d g => by
        rw [ha d ⟨g.1, hRa g.1 g.2⟩, hb d ⟨g.1, hRb g.1 g.2⟩]
        exact congrArg (α.app d) (hEq g.1 (hRa g.1 g.2) (hRb g.1 g.2) g.2)))
  naturality := fun {c d} g q =>
    Quot.inductionOn q (fun a => by
      have ha := Classical.choose_spec (hG c a.sieve a.cover (pshComp α a.family)).1
      have hb := Classical.choose_spec (hG d (sievePullback a.sieve g) (site.top.stable a.cover g)
        (pshComp α (pullbackMatching g a).family)).1
      apply (hG d (sievePullback a.sieve g) (site.top.stable a.cover g)
        (pshComp α (pullbackMatching g a).family)).2
      intro e h
      have hL : G.map h.1 (Classical.choose (hG d (sievePullback a.sieve g) (site.top.stable a.cover g)
          (pshComp α (pullbackMatching g a).family)).1) =
          α.app e (a.family.app e ⟨site.C.comp g h.1, h.2⟩) := hb e h
      have hR : G.map (site.C.comp g h.1) (Classical.choose (hG c a.sieve a.cover (pshComp α a.family)).1) =
          α.app e (a.family.app e ⟨site.C.comp g h.1, h.2⟩) := ha e ⟨site.C.comp g h.1, h.2⟩
      exact hL.trans (hR.symm.trans (G.map_comp g h.1 _)))

private theorem plusLift_comp_unit {site : Site} {F G : PSh site.C} (hG : IsSheaf site G)
    (α : PShMap F G) : pshComp (plusLift hG α) (plusUnit site F) = α := by
  apply pshMap_ext; intro c x
  have ha := Classical.choose_spec (hG c (maxSieve site.C c) (site.top.maximal c)
    (pshComp α { app := fun _ g => F.map g.1 x, naturality := fun g h => F.map_comp h.1 g x })).1
  have hid := ha c ⟨site.C.id c, trivial⟩
  change G.map (site.C.id c) _ = α.app c (F.map (site.C.id c) x) at hid
  rw [G.map_id, F.map_id] at hid
  exact hid

private theorem plusLift_unique {site : Site} {F G : PSh site.C} (hG : IsSheaf site G)
    {β₁ β₂ : PShMap (plusPSh site F) G}
    (h : pshComp β₁ (plusUnit site F) = pshComp β₂ (plusUnit site F)) : β₁ = β₂ := by
  apply pshMap_ext; intro c q
  refine Quot.inductionOn q (fun a => ?_)
  apply (hG c a.sieve a.cover (pshComp (pshComp β₁ (plusUnit site F)) a.family)).2
  intro d g
  have h1 := β₁.naturality g.1 (Quot.mk (PlusRel site F c) a)
  have h2 := β₂.naturality g.1 (Quot.mk (PlusRel site F c) a)
  rw [← h1, ← h2]
  have hres : (plusPSh site F).map g.1 (Quot.mk (PlusRel site F c) a) =
      (plusUnit site F).app d (a.family.app d g) := by
    apply Quot.sound
    refine ⟨maxSieve site.C d, site.top.maximal d, fun {e} k _ => a.sieve.downward g.2 k,
      fun _ _ => trivial, fun {e} k _ _ _ => a.family.naturality k g⟩
  rw [hres]
  exact congrArg (fun (k : PShMap F G) => k.app d (a.family.app d g)) h

private theorem sheafify_univ {site : Site} (F : PSh site.C) {G : PSh site.C} (hG : IsSheaf site G) :
    ∃ lift : PShMap F G → PShMap (sheafify site F) G,
      (∀ α, pshComp (lift α) (sheafifyUnit site F) = α) ∧
      (∀ β, lift (pshComp β (sheafifyUnit site F)) = β) := by
  refine ⟨fun α => plusLift hG (plusLift hG α), fun α => ?_, fun β => ?_⟩
  · apply pshMap_ext; intro c x
    have h1 := congrArg (fun (k : PShMap (plusPSh site F) G) => k.app c ((plusUnit site F).app c x))
      (plusLift_comp_unit hG (plusLift hG α))
    have h2 := congrArg (fun (k : PShMap F G) => k.app c x) (plusLift_comp_unit hG α)
    exact h1.trans h2
  · apply plusLift_unique hG
    rw [plusLift_comp_unit hG]
    apply plusLift_unique hG
    rw [plusLift_comp_unit hG]
    rfl

private theorem plusMap_naturality (site : Site) {F F' : PSh site.C} (f : PShMap F F') :
    pshComp (plusMap site f) (plusUnit site F) = pshComp (plusUnit site F') f := by
  apply pshMap_ext; intro c x
  apply Quot.sound
  refine ⟨maxSieve site.C c, site.top.maximal c, fun _ _ => trivial, fun _ _ => trivial,
    fun {d} g _ _ _ => f.naturality g x⟩

private theorem sheafifyMap_naturality (site : Site) {F F' : PSh site.C} (f : PShMap F F') :
    pshComp (sheafifyMap site f) (sheafifyUnit site F) = pshComp (sheafifyUnit site F') f := by
  apply pshMap_ext; intro c x
  have h1 := congrArg (fun (k : PShMap (plusPSh site F) (sheafify site F')) => k.app c ((plusUnit site F).app c x))
    (plusMap_naturality site (plusMap site f))
  have h2 := congrArg (fun (k : PShMap F (plusPSh site F')) => (plusUnit site (plusPSh site F')).app c (k.app c x))
    (plusMap_naturality site f)
  exact h1.trans h2

private theorem plusUnit_locallyBijective (site : Site) (F : PSh site.C) :
    IsLocallyBijective site (plusUnit site F) := by
  refine ⟨fun c x y hxy => ?_, fun c q => ?_⟩
  · rcases plusRel_of_quot_eq hxy with ⟨R, hR, _, _, hEq⟩
    exact top_superset site hR (fun g hg => hEq g trivial trivial hg)
  · refine Quot.inductionOn q (fun a => ?_)
    apply top_superset site a.cover
    intro d g hg
    refine ⟨a.family.app d ⟨g, hg⟩, ?_⟩
    apply Quot.sound
    refine ⟨maxSieve site.C d, site.top.maximal d, fun _ _ => trivial,
      fun {e} h _ => a.sieve.downward hg h, fun {e} h _ _ _ => (a.family.naturality h ⟨g, hg⟩).symm⟩

private theorem locallyBijective_comp (site : Site) {F G H : PSh site.C}
    {f : PShMap F G} {g : PShMap G H}
    (hf : IsLocallyBijective site f) (hg : IsLocallyBijective site g) :
    IsLocallyBijective site (pshComp g f) := by
  refine ⟨fun c x y hxy => ?_, fun c z => ?_⟩
  · have h1 := hg.1 c (f.app c x) (f.app c y) hxy
    apply site.top.transitive h1
    intro d k hk
    have hfk : f.app d (F.map k x) = f.app d (F.map k y) := by
      rw [f.naturality k x, f.naturality k y]; exact hk
    have h2 := hf.1 d (F.map k x) (F.map k y) hfk
    apply top_superset site h2
    intro e l hl
    change F.map (site.C.comp k l) x = F.map (site.C.comp k l) y
    rw [F.map_comp, F.map_comp]; exact hl
  · have h1 := hg.2 c z
    apply site.top.transitive h1
    intro d k ⟨y, hy⟩
    have h2 := hf.2 d y
    apply top_superset site h2
    intro e l ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change g.app e (f.app e x) = H.map (site.C.comp k l) z
    rw [hx, g.naturality l y, hy, ← H.map_comp]

private theorem locallyBijective_of_comp (site : Site) {F G H : PSh site.C}
    {f : PShMap F G} {g : PShMap G H}
    (hgf : IsLocallyBijective site (pshComp g f)) (hg : IsLocallyInjective site g) :
    IsLocallyBijective site f := by
  refine ⟨fun c x y hxy => ?_, fun c y => ?_⟩
  · exact hgf.1 c x y (congrArg (g.app c) hxy)
  · have h1 := hgf.2 c (g.app c y)
    apply site.top.transitive h1
    intro d k ⟨x, hx⟩
    have hgx : g.app d (f.app d x) = g.app d (G.map k y) := by
      change g.app d (f.app d x) = H.map k (g.app c y) at hx
      rw [hx, g.naturality k y]
    have h2 := hg d (f.app d x) (G.map k y) hgx
    apply top_superset site h2
    intro e l hl
    refine ⟨F.map l x, ?_⟩
    rw [f.naturality l x, hl, ← G.map_comp]

private theorem plusMap_inj_of_locallyInj (site : Site) {F F' : PSh site.C} {f : PShMap F F'}
    (hf : IsLocallyInjective site f) (c : site.C.Obj) {q1 q2 : (plusPSh site F).obj c}
    (h : (plusMap site f).app c q1 = (plusMap site f).app c q2) : q1 = q2 := by
  refine Quot.inductionOn q1 (fun a => Quot.inductionOn q2 (fun b => fun h => ?_)) h
  rcases plusRel_of_quot_eq h with ⟨R, hR, hRa, hRb, hEq⟩
  apply Quot.sound
  let T : Sieve site.C c :=
    { mem := fun {d} g => ∃ (ha : a.sieve.mem g) (hb : b.sieve.mem g),
        a.family.app d ⟨g, ha⟩ = b.family.app d ⟨g, hb⟩
      downward := fun {d e} {g} ⟨ha, hb, hab⟩ k =>
        ⟨a.sieve.downward ha k, b.sieve.downward hb k, by
          change a.family.app e ((sievePSh a.sieve).map k ⟨g, ha⟩) = b.family.app e ((sievePSh b.sieve).map k ⟨g, hb⟩)
          rw [a.family.naturality k ⟨g, ha⟩, b.family.naturality k ⟨g, hb⟩, hab]⟩ }
  have hT : site.top.J c T := by
    apply site.top.transitive hR
    intro d g hg
    have hfg := hEq g (hRa g hg) (hRb g hg) hg
    have hloc := hf d (a.family.app d ⟨g, hRa g hg⟩) (b.family.app d ⟨g, hRb g hg⟩) hfg
    apply top_superset site hloc
    intro e k hk
    refine ⟨a.sieve.downward (hRa g hg) k, b.sieve.downward (hRb g hg) k, ?_⟩
    change a.family.app e ((sievePSh a.sieve).map k ⟨g, hRa g hg⟩) =
      b.family.app e ((sievePSh b.sieve).map k ⟨g, hRb g hg⟩)
    rw [a.family.naturality k ⟨g, hRa g hg⟩, b.family.naturality k ⟨g, hRb g hg⟩]
    exact hk
  exact ⟨T, hT, fun _ ⟨ha, _, _⟩ => ha, fun _ ⟨_, hb, _⟩ => hb, fun _ _ _ ⟨_, _, hab⟩ => hab⟩

private theorem plusMap_locallySurj_of_locallySurj (site : Site) {F F' : PSh site.C} {f : PShMap F F'}
    (hf : IsLocallySurjective site f) : IsLocallySurjective site (plusMap site f) := by
  intro c q
  refine Quot.inductionOn q (fun a => ?_)
  apply site.top.transitive a.cover
  intro d g hg
  have hloc := hf d (a.family.app d ⟨g, hg⟩)
  apply top_superset site hloc
  intro e k ⟨x, hx⟩
  refine ⟨(plusUnit site F).app e x, ?_⟩
  apply Quot.sound
  refine ⟨maxSieve site.C e, site.top.maximal e, fun _ _ => trivial,
    fun {w} l _ => a.sieve.downward (a.sieve.downward hg k) l, fun {w} l _ _ _ => ?_⟩
  have h1 := a.family.naturality k ⟨g, hg⟩
  have h2 := a.family.naturality l ⟨site.C.comp g k, a.sieve.downward hg k⟩
  change a.family.app e ⟨site.C.comp g k, a.sieve.downward hg k⟩ = _ at h1
  change a.family.app w ⟨site.C.comp (site.C.comp g k) l, _⟩ = _ at h2
  change f.app w (F.map l x) = a.family.app w ⟨site.C.comp (site.C.comp g k) l, _⟩
  rw [f.naturality l x, hx, ← h1, ← h2]

private theorem plusMap_surj_of_inj_locallySurj (site : Site) {P Q : PSh site.C}
    (hP : IsSeparated site P) {g : PShMap P Q}
    (hinj : ∀ c x y, g.app c x = g.app c y → x = y)
    (hsurj : IsLocallySurjective site g) (c : site.C.Obj) (q : (plusPSh site Q).obj c) :
    ∃ p : (plusPSh site P).obj c, (plusMap site g).app c p = q := by
  refine Quot.inductionOn q (fun a => ?_)
  let R : Sieve site.C c :=
    { mem := fun {d} k => ∃ (ha : a.sieve.mem k) (x : P.obj d), g.app d x = a.family.app d ⟨k, ha⟩
      downward := fun {d e} {k} ⟨ha, x, hx⟩ l =>
        ⟨a.sieve.downward ha l, P.map l x, by
          rw [g.naturality l x, hx, ← a.family.naturality l ⟨k, ha⟩]; rfl⟩ }
  have hR : site.top.J c R := by
    apply site.top.transitive a.cover
    intro d k hk
    have hloc := hsurj d (a.family.app d ⟨k, hk⟩)
    apply top_superset site hloc
    intro e l ⟨x, hx⟩
    refine ⟨a.sieve.downward hk l, x, ?_⟩
    rw [hx, ← a.family.naturality l ⟨k, hk⟩]; rfl
  let fam : PShMap (sievePSh R) P :=
    { app := fun d k => Classical.choose (Classical.choose_spec k.2)
      naturality := fun {d e} l k => by
        apply hinj e
        have h1 := Classical.choose_spec (Classical.choose_spec (R.downward k.2 l))
        have h2 := Classical.choose_spec (Classical.choose_spec k.2)
        change g.app e (Classical.choose (Classical.choose_spec (R.downward k.2 l))) =
          g.app e (P.map l (Classical.choose (Classical.choose_spec k.2)))
        rw [h1, g.naturality l, h2, ← a.family.naturality l ⟨k.1, Classical.choose k.2⟩]; rfl }
  have _ := hP
  refine ⟨Quot.mk (PlusRel site P c) ⟨R, hR, fam⟩, ?_⟩
  apply Quot.sound
  refine ⟨R, hR, fun _ h => h, fun _ h => Classical.choose h, fun {d} k _ ha hRk => ?_⟩
  exact Classical.choose_spec (Classical.choose_spec hRk)

private theorem part2d_locallyBijective_iff_sheafifyIso (site : Site) {F F' : PSh site.C}
    (f : PShMap F F') :
    IsLocallyBijective site f ↔ IsPShIso (sheafifyMap site f) := by
  constructor
  · intro ⟨hinj, hsurj⟩
    have h1_inj : ∀ c x y, (plusMap site f).app c x = (plusMap site f).app c y → x = y :=
      fun c _ _ h => plusMap_inj_of_locallyInj site hinj c h
    have h1_locInj : IsLocallyInjective site (plusMap site f) :=
      fun c x y h => by
        have hxy := h1_inj c x y h
        rw [hxy]
        exact top_superset site (site.top.maximal c) (fun _ _ => rfl)
    have h1_locSurj : IsLocallySurjective site (plusMap site f) :=
      plusMap_locallySurj_of_locallySurj site hsurj
    have h2_inj : ∀ c x y, (sheafifyMap site f).app c x = (sheafifyMap site f).app c y → x = y :=
      fun c _ _ h => plusMap_inj_of_locallyInj site h1_locInj c h
    have h2_surj : ∀ c y, ∃ x, (sheafifyMap site f).app c x = y :=
      plusMap_surj_of_inj_locallySurj site (plusPSh_isSeparated site F) h1_inj h1_locSurj
    let inv : PShMap (sheafify site F') (sheafify site F) :=
      { app := fun c y => Classical.choose (h2_surj c y)
        naturality := fun {c d} g y => by
          apply h2_inj d
          have h1 := Classical.choose_spec (h2_surj d ((sheafify site F').map g y))
          have h2 := Classical.choose_spec (h2_surj c y)
          rw [h1, (sheafifyMap site f).naturality g, h2] }
    refine ⟨inv, pshMap_ext (fun c x => h2_inj c _ _ (Classical.choose_spec (h2_surj c _))),
      pshMap_ext (fun c y => Classical.choose_spec (h2_surj c y))⟩
  · intro ⟨inv, hinv1, hinv2⟩
    have hU1 := locallyBijective_comp site (plusUnit_locallyBijective site F)
      (plusUnit_locallyBijective site (plusPSh site F))
    have hU2 := locallyBijective_comp site (plusUnit_locallyBijective site F')
      (plusUnit_locallyBijective site (plusPSh site F'))
    have hIsoLB : IsLocallyBijective site (sheafifyMap site f) := by
      refine ⟨fun c x y hxy => ?_, fun c z => ?_⟩
      · have heq : x = y := by
          have h1 := congrArg (fun (k : PShMap (sheafify site F) (sheafify site F)) => k.app c x) hinv1
          have h2 := congrArg (fun (k : PShMap (sheafify site F) (sheafify site F)) => k.app c y) hinv1
          change inv.app c ((sheafifyMap site f).app c x) = x at h1
          change inv.app c ((sheafifyMap site f).app c y) = y at h2
          rw [← h1, ← h2, hxy]
        rw [heq]; exact top_superset site (site.top.maximal c) (fun _ _ => rfl)
      · apply top_superset site (site.top.maximal c)
        intro d g _
        refine ⟨inv.app d ((sheafify site F').map g z), ?_⟩
        exact congrArg (fun (k : PShMap (sheafify site F') (sheafify site F')) =>
          k.app d ((sheafify site F').map g z)) hinv2
    have hcomp : IsLocallyBijective site (pshComp (sheafifyUnit site F') f) := by
      rw [← sheafifyMap_naturality site f]
      exact locallyBijective_comp site hU1 hIsoLB
    exact locallyBijective_of_comp site hcomp hU2.1

private theorem part2c_discCechEquiv_iff_locallyBijective (site : Site) {F F' : PSh site.C}
    (f : PShMap F F') :
    (∀ G : PSh site.C, IsSheaf site G →
      IsHomotopyEquiv (sHomPrecomp (discSPShMap f) (discSPSh G))) ↔
    IsLocallyBijective site f := by
  rw [part2d_locallyBijective_iff_sheafifyIso]
  constructor
  · intro hAll
    have hShF := part2b_sheafify_isSheaf site F
    have hShF' := part2b_sheafify_isSheaf site F'
    have ⟨liftF, hLF1, hLF2⟩ := sheafify_univ F hShF
    have ⟨liftF', hLF'1, hLF'2⟩ := sheafify_univ F' hShF
    have ⟨liftF'_F', hLF'F'1, hLF'F'2⟩ := sheafify_univ F' hShF'
    have hbijF := (sHomPrecomp_disc_disc_iff f (sheafify site F)).mp (hAll (sheafify site F) hShF)
    rcases hbijF with ⟨ψF, hψF1, hψF2⟩
    let inv : PShMap (sheafify site F') (sheafify site F) := liftF' (ψF (sheafifyUnit site F))
    have hinv1 : pshComp inv (sheafifyMap site f) = pshId (sheafify site F) := by
      rw [← hLF2 (pshComp inv (sheafifyMap site f)), ← hLF2 (pshId (sheafify site F))]
      apply congrArg liftF
      have hassoc : pshComp (pshComp inv (sheafifyMap site f)) (sheafifyUnit site F) =
          pshComp (pshComp inv (sheafifyUnit site F')) f := by
        apply pshMap_ext; intro c x
        exact congrArg (inv.app c) (congrArg (fun (k : PShMap F (sheafify site F')) => k.app c x) (sheafifyMap_naturality site f))
      rw [hassoc, hLF'1, hψF2]
      rfl
    have hbijF' := (sHomPrecomp_disc_disc_iff f (sheafify site F')).mp (hAll (sheafify site F') hShF')
    rcases hbijF' with ⟨ψF', hψF'1, _⟩
    have hinv2 : pshComp (sheafifyMap site f) inv = pshId (sheafify site F') := by
      rw [← hLF'F'2 (pshComp (sheafifyMap site f) inv), ← hLF'F'2 (pshId (sheafify site F'))]
      apply congrArg liftF'_F'
      have heq_f : pshComp (pshComp (pshComp (sheafifyMap site f) inv) (sheafifyUnit site F')) f =
          pshComp (pshComp (pshId (sheafify site F')) (sheafifyUnit site F')) f := by
        have hL : pshComp (pshComp (pshComp (sheafifyMap site f) inv) (sheafifyUnit site F')) f =
            pshComp (pshComp (sheafifyMap site f) (pshComp inv (sheafifyMap site f))) (sheafifyUnit site F) := by
          apply pshMap_ext; intro c x
          have hn := congrArg (fun (k : PShMap F (sheafify site F')) => k.app c x) (sheafifyMap_naturality site f)
          change (sheafifyMap site f).app c ((sheafifyUnit site F).app c x) = (sheafifyUnit site F').app c (f.app c x) at hn
          change (sheafifyMap site f).app c (inv.app c ((sheafifyUnit site F').app c (f.app c x))) =
            (sheafifyMap site f).app c (inv.app c ((sheafifyMap site f).app c ((sheafifyUnit site F).app c x)))
          rw [hn]
        rw [hL, hinv1]
        exact sheafifyMap_naturality site f
      exact (hψF'1 _).symm.trans ((congrArg ψF' heq_f).trans (hψF'1 _))
    exact ⟨inv, hinv1, hinv2⟩
  · intro ⟨inv, hinv1, hinv2⟩ G hG
    rw [sHomPrecomp_disc_disc_iff]
    have ⟨liftF, hLF1, hLF2⟩ := sheafify_univ F hG
    have ⟨liftF', hLF'1, hLF'2⟩ := sheafify_univ F' hG
    refine ⟨fun β => pshComp (pshComp (liftF β) inv) (sheafifyUnit site F'), fun α => ?_, fun β => ?_⟩
    · have hlift : liftF (pshComp α f) = pshComp (liftF' α) (sheafifyMap site f) := by
        rw [← hLF2 (pshComp (liftF' α) (sheafifyMap site f))]
        apply congrArg liftF
        apply pshMap_ext; intro c x
        have hn := congrArg (fun (k : PShMap F (sheafify site F')) => k.app c x) (sheafifyMap_naturality site f)
        change (sheafifyMap site f).app c ((sheafifyUnit site F).app c x) = (sheafifyUnit site F').app c (f.app c x) at hn
        have hα := congrArg (fun (k : PShMap F' G) => k.app c (f.app c x)) (hLF'1 α)
        change α.app c (f.app c x) = (liftF' α).app c ((sheafifyMap site f).app c ((sheafifyUnit site F).app c x))
        rw [hn]
        exact hα.symm
      dsimp only
      rw [hlift]
      apply pshMap_ext; intro c x
      have h2 := congrArg (fun (k : PShMap (sheafify site F') (sheafify site F')) =>
          k.app c ((sheafifyUnit site F').app c x)) hinv2
      change (sheafifyMap site f).app c (inv.app c ((sheafifyUnit site F').app c x)) = (sheafifyUnit site F').app c x at h2
      change (liftF' α).app c ((sheafifyMap site f).app c (inv.app c ((sheafifyUnit site F').app c x))) = α.app c x
      rw [h2]
      exact congrArg (fun (k : PShMap F' G) => k.app c x) (hLF'1 α)
    · apply pshMap_ext; intro c x
      have hn := congrArg (fun (k : PShMap F (sheafify site F')) => k.app c x) (sheafifyMap_naturality site f)
      change (sheafifyMap site f).app c ((sheafifyUnit site F).app c x) = (sheafifyUnit site F').app c (f.app c x) at hn
      change (liftF β).app c (inv.app c ((sheafifyUnit site F').app c (f.app c x))) = β.app c x
      rw [← hn]
      have h1 := congrArg (fun (k : PShMap (sheafify site F) (sheafify site F)) =>
          k.app c ((sheafifyUnit site F).app c x)) hinv1
      change inv.app c ((sheafifyMap site f).app c ((sheafifyUnit site F).app c x)) = (sheafifyUnit site F).app c x at h1
      rw [h1]
      exact congrArg (fun (k : PShMap F G) => k.app c x) (hLF1 β)

/-! ### Part 3: Čech-Local Equivalences Induce Locally Bijective π₀ and a(π₀) Isomorphism -/

private theorem part3_cechLocalEquiv_pi0 (site : Site) {X Y : sPSh site.C} (f : sPShMap X Y)
    (hf : IsCechLocalEquiv site f) :
    IsLocallyBijective site (pi0PShMap f) ∧ IsPShIso (sheafifyMap site (pi0PShMap f)) := by
  have hLB : IsLocallyBijective site (pi0PShMap f) := by
    rw [← part2c_discCechEquiv_iff_locallyBijective]
    intro G hG
    rw [sHomPrecomp_disc_disc_iff]
    exact (sHomPrecomp_disc_iff f G).mp (hf (discSPSh G) ((part2a_sheaf_iff_cechLocal site G).mp hG))
  exact ⟨hLB, (part2d_locallyBijective_iff_sheafifyIso site (pi0PShMap f)).mp hLB⟩

/-! ### Part 4: Strict Separation Theorems -/

/-! #### Part 4a: Two-Piece Open Cover Site (Non-Objectwise Čech-Local Equivalence) -/

private inductive TwoObj : Type
  | uv
  | u
  | v
  | x

private def TwoHom : TwoObj → TwoObj → Type
  | .uv, _ => Unit
  | .u, .u => Unit
  | .u, .x => Unit
  | .v, .v => Unit
  | .v, .x => Unit
  | .x, .x => Unit
  | _, _ => Empty

private def twoId : ∀ a : TwoObj, TwoHom a a
  | .uv => ()
  | .u => ()
  | .v => ()
  | .x => ()

private def twoComp : ∀ {a b c : TwoObj}, TwoHom b c → TwoHom a b → TwoHom a c
  | .uv, .uv, _, _, _ => ()
  | .uv, .u, .u, _, _ => ()
  | .uv, .u, .x, _, _ => ()
  | .uv, .v, .v, _, _ => ()
  | .uv, .v, .x, _, _ => ()
  | .uv, .x, .x, _, _ => ()
  | .u, .u, .u, _, _ => ()
  | .u, .u, .x, _, _ => ()
  | .u, .x, .x, _, _ => ()
  | .v, .v, .v, _, _ => ()
  | .v, .v, .x, _, _ => ()
  | .v, .x, .x, _, _ => ()
  | .x, .x, .x, _, _ => ()
  | .uv, .u, .uv, f, _ => Empty.elim f
  | .uv, .u, .v, f, _ => Empty.elim f
  | .uv, .v, .uv, f, _ => Empty.elim f
  | .uv, .v, .u, f, _ => Empty.elim f
  | .uv, .x, .uv, f, _ => Empty.elim f
  | .uv, .x, .u, f, _ => Empty.elim f
  | .uv, .x, .v, f, _ => Empty.elim f
  | .u, .uv, _, _, g => Empty.elim g
  | .u, .u, .uv, f, _ => Empty.elim f
  | .u, .u, .v, f, _ => Empty.elim f
  | .u, .v, _, _, g => Empty.elim g
  | .u, .x, .uv, f, _ => Empty.elim f
  | .u, .x, .u, f, _ => Empty.elim f
  | .u, .x, .v, f, _ => Empty.elim f
  | .v, .uv, _, _, g => Empty.elim g
  | .v, .u, _, _, g => Empty.elim g
  | .v, .v, .uv, f, _ => Empty.elim f
  | .v, .v, .u, f, _ => Empty.elim f
  | .v, .x, .uv, f, _ => Empty.elim f
  | .v, .x, .u, f, _ => Empty.elim f
  | .v, .x, .v, f, _ => Empty.elim f
  | .x, .uv, _, _, g => Empty.elim g
  | .x, .u, _, _, g => Empty.elim g
  | .x, .v, _, _, g => Empty.elim g
  | .x, .x, .uv, f, _ => Empty.elim f
  | .x, .x, .u, f, _ => Empty.elim f
  | .x, .x, .v, f, _ => Empty.elim f

private def twoCat : SmallCat where
  Obj := TwoObj
  Hom := TwoHom
  id := twoId
  comp := twoComp
  id_comp := fun {a b} f => by cases a <;> cases b <;> cases f <;> rfl
  comp_id := fun {a b} f => by cases a <;> cases b <;> cases f <;> rfl
  assoc := fun {a b c d} h g f => by cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl

private def twoCoverSieve : Sieve twoCat TwoObj.x where
  mem := fun {d} _ => d ≠ TwoObj.x
  downward := fun {d e} {g} hd h he => by
    subst he
    cases d <;> cases h
    exact hd rfl

private def twoSite : Site where
  C := twoCat
  top :=
    { J := fun c S =>
        match c, S with
        | .x, S => ∀ {d : TwoObj} (g : TwoHom d .x), d ≠ .x → S.mem (d := d) g
        | .uv, S => S.mem (d := .uv) (twoId .uv)
        | .u, S => S.mem (d := .u) (twoId .u)
        | .v, S => S.mem (d := .v) (twoId .v)
      maximal := fun c => by
        cases c
        · trivial
        · trivial
        · trivial
        · intro _ _ _; trivial
      stable := fun {c d} {S} hS f => by
        cases c <;> cases d <;> cases f
        · exact hS
        · exact S.downward (d := .u) (e := .uv) hS (PUnit.unit : TwoHom .uv .u)
        · exact hS
        · exact S.downward (d := .v) (e := .uv) hS (PUnit.unit : TwoHom .uv .v)
        · exact hS
        · exact hS (d := .uv) () (fun hc => nomatch hc)
        · exact hS (d := .u) () (fun hc => nomatch hc)
        · exact hS (d := .v) () (fun hc => nomatch hc)
        · intro e g he
          have hc : twoCat.comp (X := e) (Y := .x) (Z := .x) (twoCat.id .x) g = g := twoCat.id_comp g
          change S.mem (d := e) (twoCat.comp (X := e) (Y := .x) (Z := .x) (twoCat.id .x) g)
          rw [hc]
          exact hS (d := e) g he
      transitive := fun {c} {S R} hS hR => by
        cases c
        · exact hR (d := .uv) (twoId .uv) hS
        · exact hR (d := .u) (twoId .u) hS
        · exact hR (d := .v) (twoId .v) hS
        · intro d g hd
          have hRg := hR (d := d) g (hS (d := d) g hd)
          cases d <;> cases g
          · exact hRg
          · exact hRg
          · exact hRg
          · exact absurd rfl hd }

private theorem part4a_nonObjectwise_cechEquiv :
    ∃ (site : Site) (c : site.C.Obj) (S : Sieve site.C c),
      site.top.J c S ∧
      IsCechLocalEquiv site (discSPShMap (sieveIncl S)) ∧
      ¬ IsObjectwiseSHE (discSPShMap (sieveIncl S)) := by
  have hcov : twoSite.top.J TwoObj.x twoCoverSieve := fun _ hd => hd
  refine ⟨twoSite, TwoObj.x, twoCoverSieve, hcov,
    (part1_fundamental twoSite).2.1 TwoObj.x twoCoverSieve hcov, ?_⟩
  intro hObj
  rcases hObj TwoObj.x with ⟨g, _, _⟩
  exact (g.app 0 (twoId TwoObj.x)).2 rfl

/-! #### Part 4b: Point Site + B(ℤ/2ℤ) (Strictly Finer than a(π₀)-Isomorphisms) -/

private def pointCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

private def pointSite : Site where
  C := pointCat
  top :=
    { J := fun _ S => S.mem ()
      maximal := fun _ => trivial
      stable := fun hS _ => hS
      transitive := fun hS hR => hR () hS }

private def bz2SSet : SSet where
  obj := fun n => { g : Fin (n + 1) → Bool // g ⟨0, Nat.zero_lt_succ n⟩ = false }
  map := fun {m _} θ g =>
    ⟨fun i => Bool.xor (g.1 (θ.toFun i)) (g.1 (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)),
      Bool.xor_self _⟩
  map_id := fun n g => by
    apply Subtype.ext; funext i
    change Bool.xor (g.1 i) (g.1 ⟨0, Nat.zero_lt_succ n⟩) = g.1 i
    rw [g.2, Bool.xor_false]
  map_comp := fun {k m _} θ φ g => by
    apply Subtype.ext; funext i
    change Bool.xor (g.1 (θ.toFun (φ.toFun i))) (g.1 (θ.toFun (φ.toFun ⟨0, Nat.zero_lt_succ k⟩))) =
      Bool.xor (Bool.xor (g.1 (θ.toFun (φ.toFun i))) (g.1 (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)))
        (Bool.xor (g.1 (θ.toFun (φ.toFun ⟨0, Nat.zero_lt_succ k⟩))) (g.1 (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)))
    cases g.1 (θ.toFun (φ.toFun i)) <;> cases g.1 (θ.toFun (φ.toFun ⟨0, Nat.zero_lt_succ k⟩)) <;>
      cases g.1 (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) <;> rfl

private def pointSPSh (K : SSet) : sPSh pointCat where
  obj := fun _ => K
  map := fun _ => ssetId K
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private theorem pointSite_all_cechLocal (Z : sPSh pointSite.C) : IsCechLocal pointSite Z := by
  intro c S hS
  let inv : PShMap (yoneda pointSite.C c) (sievePSh S) :=
    { app := fun _ _ => ⟨(), hS⟩, naturality := fun _ _ => rfl }
  have h1 : sPShComp (discSPShMap inv) (discSPShMap (sieveIncl S)) = sPShId (discSPSh (sievePSh S)) := by
    apply sPShMap_ext; intro d n x; exact Subtype.ext rfl
  have h2 : sPShComp (discSPShMap (sieveIncl S)) (discSPShMap inv) = sPShId (discSPSh (yoneda pointSite.C c)) := by
    apply sPShMap_ext; intro d n x; rfl
  refine ⟨sHomPrecomp (discSPShMap inv) Z, ?_, ?_⟩
  · rw [← sHomPrecomp_comp, h2, sHomPrecomp_id]; exact HomotopyRel.refl _
  · rw [← sHomPrecomp_comp, h1, sHomPrecomp_id]; exact HomotopyRel.refl _

private def bz2Loop : bz2SSet.obj 1 :=
  ⟨fun i => match i.val with | 0 => false | _ + 1 => true, rfl⟩

private def bz2Deg (α : SSetMap bz2SSet bz2SSet) : Bool :=
  (α.app 1 bz2Loop).1 ⟨1, Nat.lt_succ_self 1⟩

private def face2 : SimplexHom 1 2 where
  toFun := fun i => ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self 2)⟩
  mono := fun h => h

private def face1 : SimplexHom 1 2 where
  toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ 2⟩ | _ + 1 => ⟨2, Nat.lt_succ_self 2⟩
  mono := fun {i j} hij => by
    generalize i.val = a at hij ⊢
    generalize j.val = b at hij ⊢
    match a, b with
    | 0, _ => exact Nat.zero_le _
    | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
    | _ + 1, _ + 1 => exact Nat.le_refl 2

private def face0 : SimplexHom 1 2 where
  toFun := fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
  mono := fun h => Nat.succ_le_succ h

private theorem bz2_cocycle (t : bz2SSet.obj 2) :
    Bool.xor ((bz2SSet.map face2 t).1 ⟨1, Nat.lt_succ_self 1⟩)
      ((bz2SSet.map face0 t).1 ⟨1, Nat.lt_succ_self 1⟩) =
    (bz2SSet.map face1 t).1 ⟨1, Nat.lt_succ_self 1⟩ := by
  change Bool.xor
      (Bool.xor (t.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩) (t.1 ⟨0, Nat.zero_lt_succ 2⟩))
      (Bool.xor (t.1 ⟨2, Nat.lt_succ_self 2⟩) (t.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩)) =
    Bool.xor (t.1 ⟨2, Nat.lt_succ_self 2⟩) (t.1 ⟨0, Nat.zero_lt_succ 2⟩)
  cases t.1 ⟨0, Nat.zero_lt_succ 2⟩ <;>
    cases t.1 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 1)⟩ <;>
    cases t.1 ⟨2, Nat.lt_succ_self 2⟩ <;> rfl

private theorem bz2_homotopyRel_deg {α β : SSetMap bz2SSet bz2SSet}
    (hr : HomotopyRel α β) : bz2Deg α = bz2Deg β := by
  induction hr with
  | refl _ => rfl
  | @step α' β' hs =>
    rcases hs with ⟨H, h0, h1⟩
    let s0_1 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
    let d1_0 : SimplexHom 0 1 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ }
    let d0_0 : SimplexHom 0 1 := { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ }
    let deg0 : SimplexHom 2 1 :=
      { toFun := fun i => match i.val with | 2 => ⟨1, Nat.lt_succ_self 1⟩ | _ => ⟨0, Nat.zero_lt_succ 1⟩
        mono := fun {i j} hij => by
          rcases i with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; dsimp only at hij ⊢
          match a, ha, b, hb with
          | 0, _, _, _ => exact Nat.zero_le _
          | 1, _, _, _ => exact Nat.zero_le _
          | 2, _, 2, _ => exact Nat.le_refl 1
          | 2, _, 0, _ => exact absurd hij (Nat.not_succ_le_zero 1)
          | 2, _, 1, _ => exact absurd hij (fun h => Nat.not_succ_le_zero 0 (Nat.le_of_succ_le_succ h)) }
    let deg1 : SimplexHom 2 1 :=
      { toFun := fun i => match i.val with | 0 => ⟨0, Nat.zero_lt_succ 1⟩ | _ + 1 => ⟨1, Nat.lt_succ_self 1⟩
        mono := fun {i j} hij => by
          generalize i.val = a at hij ⊢
          generalize j.val = b at hij ⊢
          match a, b with
          | 0, _ => exact Nat.zero_le _
          | _ + 1, 0 => exact absurd hij (Nat.not_succ_le_zero _)
          | _ + 1, _ + 1 => exact Nat.le_refl 1 }
    let t1 := H.app 2 (bz2SSet.map deg0 bz2Loop, deg1)
    let t2 := H.app 2 (bz2SSet.map deg1 bz2Loop, deg0)
    have hc1 := bz2_cocycle t1
    have hc2 := bz2_cocycle t2
    have hv_uniq : ∀ v1 v2 : bz2SSet.obj 0, v1 = v2 := fun v1 v2 => by
      apply Subtype.ext; funext i
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
      rw [hi, v1.2, v2.2]
    let v0 : bz2SSet.obj 0 := ⟨fun _ => false, rfl⟩
    have ht1_d2 : bz2SSet.map face2 t1 = H.app 1 (bz2SSet.map s0_1 v0, simplexId 1) := by
      refine (H.naturality face2 (bz2SSet.map deg0 bz2Loop, deg1)).symm.trans ?_
      have he1 : simplexComp deg0 face2 = simplexComp d1_0 s0_1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      have hu1 : simplexComp deg1 face2 = simplexId 1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      change H.app 1 (bz2SSet.map face2 (bz2SSet.map deg0 bz2Loop), simplexComp deg1 face2) = _
      rw [← bz2SSet.map_comp, he1, hu1, bz2SSet.map_comp, hv_uniq (bz2SSet.map d1_0 bz2Loop) v0]
    have ht1_d0 : bz2SSet.map face0 t1 = β'.app 1 bz2Loop := by
      refine (H.naturality face0 (bz2SSet.map deg0 bz2Loop, deg1)).symm.trans ?_
      have he1 : simplexComp deg0 face0 = simplexId 1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      have hu1 : simplexComp deg1 face0 =
          { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ } := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      change H.app 1 (bz2SSet.map face0 (bz2SSet.map deg0 bz2Loop), simplexComp deg1 face0) = _
      rw [← bz2SSet.map_comp, he1, hu1, bz2SSet.map_id]
      exact congrArg (fun (k : SSetMap bz2SSet bz2SSet) => k.app 1 bz2Loop) h1
    have ht2_d0 : bz2SSet.map face0 t2 = H.app 1 (bz2SSet.map s0_1 v0, simplexId 1) := by
      refine (H.naturality face0 (bz2SSet.map deg1 bz2Loop, deg0)).symm.trans ?_
      have he2 : simplexComp deg1 face0 = simplexComp d0_0 s0_1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      have hu2 : simplexComp deg0 face0 = simplexId 1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      change H.app 1 (bz2SSet.map face0 (bz2SSet.map deg1 bz2Loop), simplexComp deg0 face0) = _
      rw [← bz2SSet.map_comp, he2, hu2, bz2SSet.map_comp, hv_uniq (bz2SSet.map d0_0 bz2Loop) v0]
    have ht2_d2 : bz2SSet.map face2 t2 = α'.app 1 bz2Loop := by
      refine (H.naturality face2 (bz2SSet.map deg1 bz2Loop, deg0)).symm.trans ?_
      have he2 : simplexComp deg1 face2 = simplexId 1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      have hu2 : simplexComp deg0 face2 =
          { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      change H.app 1 (bz2SSet.map face2 (bz2SSet.map deg1 bz2Loop), simplexComp deg0 face2) = _
      rw [← bz2SSet.map_comp, he2, hu2, bz2SSet.map_id]
      exact congrArg (fun (k : SSetMap bz2SSet bz2SSet) => k.app 1 bz2Loop) h0
    have hdiag : bz2SSet.map face1 t1 = bz2SSet.map face1 t2 := by
      refine (H.naturality face1 (bz2SSet.map deg0 bz2Loop, deg1)).symm.trans
        (Eq.trans ?_ (H.naturality face1 (bz2SSet.map deg1 bz2Loop, deg0)))
      have he1 : simplexComp deg0 face1 = simplexId 1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      have he2 : simplexComp deg1 face1 = simplexId 1 := by
        apply simplexHom_ext; intro i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      change H.app 1 (bz2SSet.map face1 (bz2SSet.map deg0 bz2Loop), simplexComp deg1 face1) =
        H.app 1 (bz2SSet.map face1 (bz2SSet.map deg1 bz2Loop), simplexComp deg0 face1)
      rw [← bz2SSet.map_comp, ← bz2SSet.map_comp, he1, he2]
    rw [ht1_d2, ht1_d0] at hc1
    rw [ht2_d2, ht2_d0] at hc2
    rw [hdiag] at hc1
    have hcomb := hc1.trans hc2.symm
    change Bool.xor ((H.app 1 (bz2SSet.map s0_1 v0, simplexId 1)).1 ⟨1, Nat.lt_succ_self 1⟩) (bz2Deg β') =
      Bool.xor (bz2Deg α') ((H.app 1 (bz2SSet.map s0_1 v0, simplexId 1)).1 ⟨1, Nat.lt_succ_self 1⟩) at hcomb
    generalize (H.app 1 (bz2SSet.map s0_1 v0, simplexId 1)).1 ⟨1, Nat.lt_succ_self 1⟩ = b0 at hcomb
    generalize bz2Deg α' = ba at hcomb ⊢
    generalize bz2Deg β' = bb at hcomb ⊢
    cases b0 <;> cases ba <;> cases bb <;> first | rfl | exact nomatch hcomb
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem part4b_finer_than_pi0 :
    ∃ (site : Site) (X Y : sPSh site.C) (f : sPShMap X Y),
      IsLocallyBijective site (pi0PShMap f) ∧
      ¬ IsCechLocalEquiv site f := by
  let X := pointSPSh bz2SSet
  let Y := pointSPSh (discSSet Unit)
  let f : sPShMap X Y :=
    { app := fun _ => { app := fun _ _ => (), naturality := fun _ _ => rfl }
      naturality := fun _ => rfl }
  refine ⟨pointSite, X, Y, f, ?_, ?_⟩
  · refine ⟨fun c q1 q2 _ => ?_, fun c q => ?_⟩
    · refine Quot.inductionOn q1 (fun x1 => Quot.inductionOn q2 (fun x2 => ?_))
      have hx : x1 = x2 := by
        apply Subtype.ext; funext i
        have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
        rw [hi, x1.2, x2.2]
      rw [hx]; trivial
    · refine ⟨Quot.mk (Pi0Rel bz2SSet) ⟨fun _ => false, rfl⟩, ?_⟩
      refine Quot.inductionOn q (fun u => ?_)
      cases u; rfl
  · intro hCech
    have hZ : IsCechLocal pointSite X := pointSite_all_cechLocal X
    have hY : IsCechLocal pointSite Y := pointSite_all_cechLocal Y
    have hGlob := ((part1_fundamental pointSite).2.2.2 f hZ hY).mp hCech
    rcases hGlob with ⟨g, hgf, _⟩
    have hObj : HomotopyRel (ssetComp (g.app ()) (f.app ())) (ssetId bz2SSet) := by
      have rec_step : ∀ {a b : sPShMap X X}, GlobalHomotopyRel a b → HomotopyRel (a.app ()) (b.app ()) := by
        intro a b hr
        induction hr with
        | refl a => exact HomotopyRel.refl (a.app ())
        | step hs =>
          rcases hs with ⟨H, h0, h1⟩
          refine HomotopyRel.step ⟨H.app (), ?_, ?_⟩
          · exact congrArg (fun (w : sPShMap X X) => w.app ()) h0
          · exact congrArg (fun (w : sPShMap X X) => w.app ()) h1
        | symm _ ih => exact HomotopyRel.symm ih
        | trans _ _ ih1 ih2 => exact HomotopyRel.trans ih1 ih2
      exact rec_step hgf
    have hdeg := bz2_homotopyRel_deg hObj
    let s0_1 : SimplexHom 1 0 := { toFun := fun _ => ⟨0, Nat.zero_lt_succ 0⟩, mono := fun _ => Nat.le_refl _ }
    have hconst : (g.app ()).app 1 () = bz2SSet.map s0_1 ((g.app ()).app 0 ()) :=
      (g.app ()).naturality s0_1 ()
    have hfalse : bz2Deg (ssetComp (g.app ()) (f.app ())) = false := by
      change ((g.app ()).app 1 ()).1 ⟨1, Nat.lt_succ_self 1⟩ = false
      rw [hconst]
      exact Bool.xor_self _
    have htrue : bz2Deg (ssetId bz2SSet) = true := rfl
    have hcontra : false = true := hfalse.symm.trans (hdeg.trans htrue)
    exact nomatch hcontra

/-! ### Part 5: Čech Nerve Augmentation Equivalence -/

private def cechBlendIdx {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) {d : C.Obj} {n : Nat}
    (s : CechSimplex u d n) (i0 : I) (k : Fin (n + 1)) : Nat → I
  | 0 => i0
  | _ + 1 => s.idx k

private def cechBlendLift {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) {d : C.Obj} {n : Nat}
    (s : CechSimplex u d n) (i0 : I) (h0 : C.Hom d (U i0)) (k : Fin (n + 1)) :
    ∀ a : Nat, C.Hom d (U (cechBlendIdx u s i0 k a))
  | 0 => h0
  | _ + 1 => s.lift k

private theorem cechBlendComm {C : SmallCat} {c : C.Obj} {I : Type} {U : I → C.Obj}
    (u : ∀ i : I, C.Hom (U i) c) {d : C.Obj} {n : Nat}
    (s : CechSimplex u d n) (i0 : I) (h0 : C.Hom d (U i0)) (hc0 : C.comp (u i0) h0 = s.base)
    (k : Fin (n + 1)) :
    ∀ a : Nat, C.comp (u (cechBlendIdx u s i0 k a)) (cechBlendLift u s i0 h0 k a) = s.base
  | 0 => hc0
  | _ + 1 => s.comm k

private theorem cechAug_objectwiseSHE (site : Site) (c : site.C.Obj)
    (I : Type) (U : I → site.C.Obj) (u : ∀ i : I, site.C.Hom (U i) c) :
    IsObjectwiseSHE (cechAug u) := by
  intro d
  let chooseI : (sievePSh (sieveOfFamily u)).obj d → I := fun g => Classical.choose g.2
  let chooseH : ∀ g : (sievePSh (sieveOfFamily u)).obj d, site.C.Hom d (U (chooseI g)) :=
    fun g => Classical.choose (Classical.choose_spec g.2)
  have chooseComm : ∀ g : (sievePSh (sieveOfFamily u)).obj d,
      site.C.comp (u (chooseI g)) (chooseH g) = g.1 :=
    fun g => Classical.choose_spec (Classical.choose_spec g.2)
  let sec : SSetMap (discSSet ((sievePSh (sieveOfFamily u)).obj d)) (cechNerveObj u d) :=
    { app := fun _ g =>
        { base := g.1
          idx := fun _ => chooseI g
          lift := fun _ => chooseH g
          comm := fun _ => chooseComm g }
      naturality := fun _ _ => rfl }
  have hRight : ssetComp ((cechAug u).app d) sec = ssetId (discSSet ((sievePSh (sieveOfFamily u)).obj d)) :=
    ssetMap_ext (fun _ _ => Subtype.ext rfl)
  let H : SSetMap (ssetProd (cechNerveObj u d) (stdSimplex 1)) (cechNerveObj u d) :=
    { app := fun n p =>
        let g : (sievePSh (sieveOfFamily u)).obj d :=
          ⟨p.1.base, ⟨p.1.idx ⟨0, Nat.zero_lt_succ n⟩, p.1.lift ⟨0, Nat.zero_lt_succ n⟩,
            p.1.comm ⟨0, Nat.zero_lt_succ n⟩⟩⟩
        { base := p.1.base
          idx := fun k => cechBlendIdx u p.1 (chooseI g) k (p.2.toFun k).val
          lift := fun k => cechBlendLift u p.1 (chooseI g) (chooseH g) k (p.2.toFun k).val
          comm := fun k => cechBlendComm u p.1 (chooseI g) (chooseH g) (chooseComm g) k (p.2.toFun k).val }
      naturality := fun {m n} θ p => by
        cases p with | mk s v => rfl }
  refine ⟨sec, HomotopyRel.step ⟨H, ?_, ?_⟩, ?_⟩
  · apply ssetMap_ext; intro n s; rfl
  · apply ssetMap_ext; intro n s; rfl
  · change HomotopyRel (ssetComp ((cechAug u).app d) sec) (ssetId (discSSet ((sievePSh (sieveOfFamily u)).obj d)))
    rw [hRight]; exact HomotopyRel.refl _

private theorem part5_cechNerve (site : Site) (c : site.C.Obj)
    (I : Type) (U : I → site.C.Obj) (u : ∀ i : I, site.C.Hom (U i) c) :
    IsObjectwiseSHE (cechAug u) ∧
    ∀ (G : PSh site.C), IsSheaf site G →
      IsHomotopyEquiv (sHomPrecomp (cechAug u) (discSPSh G)) := by
  have hObj := cechAug_objectwiseSHE site c I U u
  refine ⟨hObj, fun G _ => ?_⟩
  rw [sHomPrecomp_disc_iff]
  have hPi0Bij : ∀ d : site.C.Obj,
      ∃ inv : (pi0PSh (discSPSh (sievePSh (sieveOfFamily u)))).obj d → (pi0PSh (cechNerve u)).obj d,
        (∀ x, inv ((pi0PShMap (cechAug u)).app d x) = x) ∧
        (∀ y, (pi0PShMap (cechAug u)).app d (inv y) = y) := by
    intro d
    rcases hObj d with ⟨sec, h1, h2⟩
    refine ⟨pi0Map sec, fun x => ?_, fun y => ?_⟩
    · refine Quot.inductionOn x (fun s => pi0Map_homotopyRel h1 (Quot.mk _ s))
    · refine Quot.inductionOn y (fun s => pi0Map_homotopyRel h2 (Quot.mk _ s))
  let invPSh : PShMap (pi0PSh (discSPSh (sievePSh (sieveOfFamily u)))) (pi0PSh (cechNerve u)) :=
    { app := fun d => Classical.choose (hPi0Bij d)
      naturality := fun {d e} g y => by
        have hd := Classical.choose_spec (hPi0Bij d)
        have he := Classical.choose_spec (hPi0Bij e)
        have h1 := he.1 ((pi0PSh (cechNerve u)).map g (Classical.choose (hPi0Bij d) y))
        rw [← h1]
        apply congrArg (Classical.choose (hPi0Bij e))
        rw [(pi0PShMap (cechAug u)).naturality g, hd.2 y] }
  refine ⟨fun β => pshComp β invPSh, fun α => ?_, fun β => ?_⟩
  · apply pshMap_ext; intro d y
    exact congrArg (α.app d) ((Classical.choose_spec (hPi0Bij d)).2 y)
  · apply pshMap_ext; intro d x
    exact congrArg (β.app d) ((Classical.choose_spec (hPi0Bij d)).1 x)

end OMA.S_mo_152341_Proof

theorem OMA.solution : type_of% @OMA.S_mo_152341.main :=
  ⟨OMA.S_mo_152341_Proof.part1_fundamental,
   fun site =>
     ⟨OMA.S_mo_152341_Proof.part2a_sheaf_iff_cechLocal site,
      OMA.S_mo_152341_Proof.part2b_sheafify_isSheaf site,
      OMA.S_mo_152341_Proof.part2c_discCechEquiv_iff_locallyBijective site,
      OMA.S_mo_152341_Proof.part2d_locallyBijective_iff_sheafifyIso site⟩,
   OMA.S_mo_152341_Proof.part3_cechLocalEquiv_pi0,
   ⟨OMA.S_mo_152341_Proof.part4a_nonObjectwise_cechEquiv,
    OMA.S_mo_152341_Proof.part4b_finer_than_pi0⟩,
   OMA.S_mo_152341_Proof.part5_cechNerve⟩
