import OMAStatements.S_mo_83507
import Mathlib
-- Credit: @pankajarm

namespace OMA.P83507
open OMA.S_mo_83507

section Res
variable {E : CellularExtensionEnv}

theorem gc {A B C : E.Obj} (a : E.Hom A B) (b : E.Hom B C) (n : Nat) (x : (E.glob A).cell n) :
    (E.globHom (E.comp a b)).onCell n x = (E.globHom b).onCell n ((E.globHom a).onCell n x) := by
  rw [E.globHom_comp]; rfl

theorem par_map {G H : GlobSet} (h : GlobHom G H) : ∀ (n : Nat) (u v : G.cell n),
    Parallel G u v → Parallel H (h.onCell n u) (h.onCell n v)
  | 0, _, _, _ => trivial
  | _ + 1, _, _, hp => ⟨by rw [h.map_src, h.map_src, hp.1], by rw [h.map_tgt, h.map_tgt, hp.2]⟩

theorem colim_ext {Z : Nat → E.Obj} {inc : ∀ n : Nat, E.Hom (Z n) (Z (n + 1))} {W : E.Obj}
    (u v : E.Hom (E.seqColim Z inc).colimObj W)
    (h : ∀ n, E.comp ((E.seqColim Z inc).colimIn n) u = E.comp ((E.seqColim Z inc).colimIn n) v) :
    u = v := by
  have hc : ∀ n, E.comp (inc n) (E.comp ((E.seqColim Z inc).colimIn (n + 1)) v) =
      E.comp ((E.seqColim Z inc).colimIn n) v := fun n => by
    rw [← E.comp_assoc, (E.seqColim Z inc).colimComm]
  exact ((E.seqColim Z inc).desc_uniq W _ hc u h).trans
    ((E.seqColim Z inc).desc_uniq W _ hc v (fun _ => rfl)).symm

theorem realize_comm {X : E.Obj} {P Q : RelPolygraph E X} (γ : RelPolyHom P Q) (n : Nat) :
    E.comp ((E.seqColim P.obj P.inc).colimIn n) γ.realizeHom =
      E.comp (γ.stageHom n) ((E.seqColim Q.obj Q.inc).colimIn n) :=
  (E.seqColim P.obj P.inc).desc_comp _ _ _ n

theorem realize_stage {X Y : E.Obj} {P Q : RelPolygraph E X} (γ : RelPolyHom P Q)
    (q : E.Hom Q.realize Y) (r : E.Hom P.realize Y) (h : E.comp γ.realizeHom q = r) (n : Nat) :
    E.comp (γ.stageHom n) (E.comp ((E.seqColim Q.obj Q.inc).colimIn n) q) =
      E.comp ((E.seqColim P.obj P.inc).colimIn n) r := by
  rw [← h]
  erw [← E.comp_assoc, ← E.comp_assoc, realize_comm]
  rfl

theorem realize_of_stage {X Y : E.Obj} {P Q : RelPolygraph E X} (γ : RelPolyHom P Q)
    (q : E.Hom Q.realize Y) (r : E.Hom P.realize Y)
    (h : ∀ n, E.comp (γ.stageHom n) (E.comp ((E.seqColim Q.obj Q.inc).colimIn n) q) =
      E.comp ((E.seqColim P.obj P.inc).colimIn n) r) :
    E.comp γ.realizeHom q = r := by
  apply colim_ext
  intro n
  erw [← E.comp_assoc, realize_comm, E.comp_assoc, h]

theorem RelPolyHom.ext' {X : E.Obj} {P Q : RelPolygraph E X} (α β : RelPolyHom P Q)
    (h0 : α.mapGen0 = β.mapGen0) (h1 : α.mapGen = β.mapGen) (h2 : α.stageHom = β.stageHom) :
    α = β := by
  cases α; cases β
  cases h0; cases h1; cases h2
  rfl

variable {Y : E.Obj}

structure TGen (Z : E.Obj) (p : E.Hom Z Y) (n : Nat) where
  u : (E.glob Z).cell n
  v : (E.glob Z).cell n
  par : Parallel (E.glob Z) u v
  y : (E.glob Y).cell (n + 1)
  hs : (E.glob Y).src y = (E.globHom p).onCell n u
  ht : (E.glob Y).tgt y = (E.globHom p).onCell n v

theorem TGen.ext' {Z : E.Obj} {p : E.Hom Z Y} {n : Nat} {a b : TGen Z p n}
    (hu : a.u = b.u) (hv : a.v = b.v) (hy : a.y = b.y) : a = b := by
  cases a; cases b
  cases hu; cases hv; cases hy
  rfl

structure Stg (E : CellularExtensionEnv) (Y : E.Obj) where
  Z : E.Obj
  p : E.Hom Z Y

def stepS (n : Nat) (s : Stg E Y) : Stg E Y where
  Z := E.extSuccObj s.Z n (TGen s.Z s.p n) (fun a => a.u) (fun a => a.v) (fun a => a.par)
  p := (E.extSuccData s.Z n (TGen s.Z s.p n) (fun a => a.u) (fun a => a.v) (fun a => a.par)).extend
    Y s.p (fun a => a.y) (fun a => a.hs) (fun a => a.ht)

variable {X : E.Obj}

def stg (f : E.Hom X Y) : Nat → Stg E Y
  | 0 => ⟨E.ext0Obj X ((E.glob Y).cell 0), (E.ext0Data X ((E.glob Y).cell 0)).extend Y f id⟩
  | n + 1 => stepS n (stg f n)

def resP (f : E.Hom X Y) : RelPolygraph E X where
  gen0 := (E.glob Y).cell 0
  obj n := (stg f n).Z
  inc n := E.extSuccInc (stg f n).Z n (TGen (stg f n).Z (stg f n).p n) (fun a => a.u)
    (fun a => a.v) (fun a => a.par)
  gen n := TGen (stg f n).Z (stg f n).p n
  srcGen _ a := a.u
  tgtGen _ a := a.v
  parGen _ a := a.par
  ext0 := E.ext0Data X _
  extSucc n := E.extSuccData _ _ _ _ _ _

def resProj (f : E.Hom X Y) : E.Hom (resP f).realize Y :=
  (E.seqColim (resP f).obj (resP f).inc).desc Y (fun n => (stg f n).p)
    (fun n => ((resP f).extSucc n).extend_inc Y (stg f n).p _ _ _)

theorem pn (f : E.Hom X Y) (n : Nat) :
    E.comp ((E.seqColim (resP f).obj (resP f).inc).colimIn n) (resProj f) = (stg f n).p :=
  (E.seqColim (resP f).obj (resP f).inc).desc_comp _ _ _ n

def res (f : E.Hom X Y) : RelPolyFactorization f where
  poly := resP f
  proj := resProj f
  factors := by
    show E.comp (E.comp (resP f).ext0.incl _) _ = f
    erw [E.comp_assoc, pn]
    exact (E.ext0Data X _).extend_incl Y f id

theorem res_triv (f : E.Hom X Y) : IsTrivialFibration (E.globHom (resProj f)) := by
  constructor
  · intro y
    refine ⟨(E.globHom ((E.seqColim (resP f).obj (resP f).inc).colimIn 0)).onCell 0
      ((resP f).ext0.genMap y), ?_⟩
    erw [← gc, pn]
    exact (E.ext0Data X _).extend_gen Y f id y
  · intro n u v hpar y hsy hty
    have hfree := (resP f).extSucc
    obtain ⟨u', hu'⟩ := E.colim_cell_surj (resP f).obj (resP f).inc (resP f).gen (resP f).srcGen
      (resP f).tgtGen (resP f).parGen hfree n n le_rfl u
    obtain ⟨v', hv'⟩ := E.colim_cell_surj (resP f).obj (resP f).inc (resP f).gen (resP f).srcGen
      (resP f).tgtGen (resP f).parGen hfree n n le_rfl v
    have par' : Parallel (E.glob ((resP f).obj n)) u' v' := by
      cases n with
      | zero => trivial
      | succ k =>
        obtain ⟨h1, h2⟩ := hpar
        constructor
        · apply E.colim_cell_inj (resP f).obj (resP f).inc (resP f).gen (resP f).srcGen
            (resP f).tgtGen (resP f).parGen hfree k (k + 1) (Nat.le_succ k)
          erw [← GlobHom.map_src, ← GlobHom.map_src, hu', hv', h1] <;> rfl
        · apply E.colim_cell_inj (resP f).obj (resP f).inc (resP f).gen (resP f).srcGen
            (resP f).tgtGen (resP f).parGen hfree k (k + 1) (Nat.le_succ k)
          erw [← GlobHom.map_tgt, ← GlobHom.map_tgt, hu', hv', h2] <;> rfl
    have hs' : (E.glob Y).src y = (E.globHom (stg f n).p).onCell n u' := by
      erw [hsy, ← hu', ← gc, pn] <;> rfl
    have ht' : (E.glob Y).tgt y = (E.globHom (stg f n).p).onCell n v' := by
      erw [hty, ← hv', ← gc, pn] <;> rfl
    let a : TGen (stg f n).Z (stg f n).p n := ⟨u', v', par', y, hs', ht'⟩
    refine ⟨(E.globHom ((E.seqColim (resP f).obj (resP f).inc).colimIn (n + 1))).onCell (n + 1)
      (((resP f).extSucc n).genMap a), ?_, ?_, ?_⟩
    · erw [GlobHom.map_src, ((resP f).extSucc n).genMap_src, ← gc,
        (E.seqColim (resP f).obj (resP f).inc).colimComm]
      exact hu'
    · erw [GlobHom.map_tgt, ((resP f).extSucc n).genMap_tgt, ← gc,
        (E.seqColim (resP f).obj (resP f).inc).colimComm]
      exact hv'
    · erw [← gc, pn]
      exact ((resP f).extSucc n).extend_gen Y (stg f n).p _ _ _ a

end Res
end OMA.P83507
namespace OMA.P83507
open OMA.S_mo_83507

section Term
variable {E : CellularExtensionEnv} {X Y : E.Obj} (f : E.Hom X Y) (F : RelPolyFactorization f)

def phn (n : Nat) : E.Hom (F.poly.obj n) Y :=
  E.comp ((E.seqColim F.poly.obj F.poly.inc).colimIn n) F.proj

theorem phn_inc (n : Nat) : E.comp (F.poly.inc n) (phn f F (n + 1)) = phn f F n := by
  unfold phn
  erw [← E.comp_assoc, (E.seqColim F.poly.obj F.poly.inc).colimComm]

theorem phn_0 : E.comp F.poly.ext0.incl (phn f F 0) = f := by
  unfold phn
  erw [← E.comp_assoc]
  exact F.factors

theorem hsph (n : Nat) (a : F.poly.gen n) :
    (E.glob Y).src ((E.globHom (phn f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a)) =
      (E.globHom (phn f F n)).onCell n (F.poly.srcGen n a) := by
  erw [GlobHom.map_src, (F.poly.extSucc n).genMap_src, ← gc, phn_inc]

theorem htph (n : Nat) (a : F.poly.gen n) :
    (E.glob Y).tgt ((E.globHom (phn f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a)) =
      (E.globHom (phn f F n)).onCell n (F.poly.tgtGen n a) := by
  erw [GlobHom.map_tgt, (F.poly.extSucc n).genMap_tgt, ← gc, phn_inc]

def mg (n : Nat) (h : E.Hom (F.poly.obj n) ((resP f).obj n))
    (hh : E.comp h (stg f n).p = phn f F n) (a : F.poly.gen n) :
    TGen (stg f n).Z (stg f n).p n where
  u := (E.globHom h).onCell n (F.poly.srcGen n a)
  v := (E.globHom h).onCell n (F.poly.tgtGen n a)
  par := par_map _ n _ _ (F.poly.parGen n a)
  y := (E.globHom (phn f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a)
  hs := by erw [hsph, ← hh, gc] <;> rfl
  ht := by erw [htph, ← hh, gc] <;> rfl

def mg0 (a : F.poly.gen0) : (E.glob Y).cell 0 :=
  (E.globHom (phn f F 0)).onCell 0 (F.poly.ext0.genMap a)

def base0 : E.Hom (F.poly.obj 0) ((resP f).obj 0) :=
  F.poly.ext0.extend _ (resP f).ext0.incl (fun a => (resP f).ext0.genMap (mg0 f F a))

theorem base0_inv : E.comp (base0 f F) (stg f 0).p = phn f F 0 := by
  have e1 := F.poly.ext0.extend_uniq Y f (mg0 f F) (E.comp (base0 f F) (stg f 0).p) (by
    erw [← E.comp_assoc]
    erw [F.poly.ext0.extend_incl]
    exact (E.ext0Data X _).extend_incl Y f id) (fun a => by
    erw [gc]
    erw [F.poly.ext0.extend_gen]
    exact (E.ext0Data X _).extend_gen Y f id _)
  have e2 := F.poly.ext0.extend_uniq Y f (mg0 f F) (phn f F 0) (phn_0 f F) (fun a => rfl)
  exact e1.trans e2.symm

def stepH (n : Nat) (h : E.Hom (F.poly.obj n) ((resP f).obj n))
    (hh : E.comp h (stg f n).p = phn f F n) : E.Hom (F.poly.obj (n + 1)) ((resP f).obj (n + 1)) :=
  (F.poly.extSucc n).extend _ (E.comp h ((resP f).inc n))
    (fun a => ((resP f).extSucc n).genMap (mg f F n h hh a))
    (fun a => by
      erw [((resP f).extSucc n).genMap_src, gc]
      rfl)
    (fun a => by
      erw [((resP f).extSucc n).genMap_tgt, gc]
      rfl)

theorem stepH_inv (n : Nat) (h : E.Hom (F.poly.obj n) ((resP f).obj n))
    (hh : E.comp h (stg f n).p = phn f F n) :
    E.comp (stepH f F n h hh) (stg f (n + 1)).p = phn f F (n + 1) := by
  have e1 := (F.poly.extSucc n).extend_uniq Y (phn f F n)
    (fun a => (E.globHom (phn f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a))
    (hsph f F n) (htph f F n) (E.comp (stepH f F n h hh) (stg f (n + 1)).p) (by
      erw [← E.comp_assoc]
      erw [(F.poly.extSucc n).extend_inc, E.comp_assoc, ((resP f).extSucc n).extend_inc]
      exact hh) (fun a => by
      erw [gc]
      erw [(F.poly.extSucc n).extend_gen, ((resP f).extSucc n).extend_gen]
      rfl)
  have e2 := (F.poly.extSucc n).extend_uniq Y (phn f F n)
    (fun a => (E.globHom (phn f F (n + 1))).onCell (n + 1) ((F.poly.extSucc n).genMap a))
    (hsph f F n) (htph f F n) (phn f F (n + 1)) (phn_inc f F n) (fun a => rfl)
  exact e1.trans e2.symm

def tm : (n : Nat) → {h : E.Hom (F.poly.obj n) ((resP f).obj n) // E.comp h (stg f n).p = phn f F n}
  | 0 => ⟨base0 f F, base0_inv f F⟩
  | n + 1 => ⟨stepH f F n (tm n).1 (tm n).2, stepH_inv f F n (tm n).1 (tm n).2⟩

def termHom : RelPolyHom F.poly (resP f) where
  mapGen0 := mg0 f F
  mapGen n a := mg f F n (tm f F n).1 (tm f F n).2 a
  stageHom n := (tm f F n).1
  stage0_incl := F.poly.ext0.extend_incl _ _ _
  stage0_gen a := F.poly.ext0.extend_gen _ _ _ a
  stage_comm n := (F.poly.extSucc n).extend_inc _ _ _ _ _
  stage_src _ _ := rfl
  stage_tgt _ _ := rfl
  stage_gen n a := (F.poly.extSucc n).extend_gen _ _ _ _ _ a

theorem termHom_proj : E.comp (termHom f F).realizeHom (resProj f) = F.proj := by
  apply realize_of_stage
  intro n
  erw [pn]
  exact (tm f F n).2

theorem termHom_uniq (β : RelPolyHom F.poly (resP f))
    (hβ : E.comp β.realizeHom (resProj f) = F.proj) : β = termHom f F := by
  have B : ∀ n, E.comp (β.stageHom n) (stg f n).p = phn f F n := fun n => by
    have := realize_stage β (resProj f) F.proj hβ n
    erw [pn] at this
    exact this
  have hm0 : β.mapGen0 = mg0 f F := by
    funext a
    have h1 := (E.ext0Data X ((E.glob Y).cell 0)).extend_gen Y f id (β.mapGen0 a)
    erw [← β.stage0_gen, ← gc, B 0] at h1
    exact h1.symm
  have key : ∀ n, β.stageHom n = (tm f F n).1 ∧
      (∀ a, β.mapGen n a = mg f F n (tm f F n).1 (tm f F n).2 a) := by
    intro n
    have hst : ∀ n, β.stageHom n = (tm f F n).1 →
        ∀ a, β.mapGen n a = mg f F n (tm f F n).1 (tm f F n).2 a := by
      intro n ih a
      apply TGen.ext'
      · exact (β.stage_src n a).trans (by erw [ih]; rfl)
      · exact (β.stage_tgt n a).trans (by erw [ih]; rfl)
      · have h1 := ((resP f).extSucc n).extend_gen Y (stg f n).p (fun b => b.y) (fun b => b.hs)
          (fun b => b.ht) (β.mapGen n a)
        erw [← β.stage_gen, ← gc, B (n + 1)] at h1
        exact h1.symm
    induction n with
    | zero =>
      refine ⟨?_, hst 0 ?_⟩ <;>
      · apply F.poly.ext0.extend_uniq _ _ _ _ β.stage0_incl
        intro a
        erw [β.stage0_gen, hm0]
    | succ n ih =>
      have e : β.stageHom (n + 1) = (tm f F (n + 1)).1 := by
        apply (F.poly.extSucc n).extend_uniq
        · erw [β.stage_comm, ih.1]
        · intro a
          erw [β.stage_gen, ih.2 a]
      exact ⟨e, hst (n + 1) e⟩
  apply RelPolyHom.ext'
  · exact hm0
  · funext n a
    exact (key n).2 a
  · funext n
    exact (key n).1

end Term
end OMA.P83507
namespace OMA.P83507
open OMA.S_mo_83507

section Fun
variable {E : CellularExtensionEnv} {X : E.Obj}

def facOf {Y Y' : E.Obj} (f : E.Hom X Y) (g : E.Hom Y Y') (f' : E.Hom X Y')
    (hg : E.comp f g = f') : RelPolyFactorization f' where
  poly := resP f
  proj := E.comp (resProj f) g
  factors := by
    erw [← E.comp_assoc, (res f).factors]
    exact hg

theorem relPolyId_proj {Y : E.Obj} (P : RelPolygraph E X) (q : E.Hom P.realize Y) :
    E.comp (relPolyId P).realizeHom q = q := by
  apply realize_of_stage
  intro n
  exact E.id_comp _

theorem map_id {Y : E.Obj} (f : E.Hom X Y) :
    termHom f (facOf f (E.id Y) f (E.comp_id f)) = relPolyId (resP f) := by
  refine (termHom_uniq f (facOf f (E.id Y) f (E.comp_id f)) (relPolyId (resP f)) ?_).symm
  erw [relPolyId_proj]
  exact (E.comp_id _).symm

theorem map_comp {Y₁ Y₂ Y₃ : E.Obj} {f₁ : E.Hom X Y₁} {f₂ : E.Hom X Y₂} {f₃ : E.Hom X Y₃}
    (g₁ : E.Hom Y₁ Y₂) (g₂ : E.Hom Y₂ Y₃)
    (h₁ : E.comp f₁ g₁ = f₂) (h₂ : E.comp f₂ g₂ = f₃) (h : E.comp f₁ (E.comp g₁ g₂) = f₃) :
    termHom f₃ (facOf f₁ (E.comp g₁ g₂) f₃ h) =
      relPolyComp (termHom f₂ (facOf f₁ g₁ f₂ h₁)) (termHom f₃ (facOf f₂ g₂ f₃ h₂)) := by
  refine (termHom_uniq f₃ (facOf f₁ (E.comp g₁ g₂) f₃ h) _ ?_).symm
  apply realize_of_stage
  intro n
  have ha := realize_stage _ _ _ (termHom_proj f₂ (facOf f₁ g₁ f₂ h₁)) n
  have hb := realize_stage _ _ _ (termHom_proj f₃ (facOf f₂ g₂ f₃ h₂)) n
  show E.comp (E.comp _ _) _ = _
  erw [E.comp_assoc, hb, ← E.comp_assoc _ (resProj f₂) g₂, ← E.comp_assoc, ha, E.comp_assoc,
    E.comp_assoc]
  rfl

end Fun

def gTriv : GlobSet where
  cell := fun _ => PUnit
  src := fun _ => PUnit.unit
  tgt := fun _ => PUnit.unit
  src_src := fun _ => rfl
  tgt_src := fun _ => rfl

def gHomTriv : GlobHom gTriv gTriv where
  onCell := fun _ x => x
  map_src := fun _ => rfl
  map_tgt := fun _ => rfl

def Etriv : CellularExtensionEnv where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl
  glob := fun _ => gTriv
  globHom := fun _ => gHomTriv
  globHom_id := fun _ => rfl
  globHom_comp := fun _ _ => rfl
  ext0Obj := fun _ _ => PUnit.unit
  ext0Data := fun _ _ =>
    { incl := PUnit.unit
      genMap := fun _ => PUnit.unit
      extend := fun _ _ _ => PUnit.unit
      extend_incl := fun _ _ _ => rfl
      extend_gen := fun _ _ _ _ => rfl
      extend_uniq := fun _ _ _ _ _ _ => rfl }
  extSuccObj := fun _ _ _ _ _ _ => PUnit.unit
  extSuccInc := fun _ _ _ _ _ _ => PUnit.unit
  extSuccData := fun _ _ _ _ _ _ =>
    { genMap := fun _ => PUnit.unit
      genMap_src := fun _ => rfl
      genMap_tgt := fun _ => rfl
      extend := fun _ _ _ _ _ => PUnit.unit
      extend_inc := fun _ _ _ _ _ => rfl
      extend_gen := fun _ _ _ _ _ _ => rfl
      extend_uniq := fun _ _ _ _ _ _ _ _ => rfl }
  seqColim := fun _ _ =>
    { colimObj := PUnit.unit
      colimIn := fun _ => PUnit.unit
      colimComm := fun _ => rfl
      desc := fun _ _ _ => PUnit.unit
      desc_comp := fun _ _ _ _ => rfl
      desc_uniq := fun _ _ _ _ _ => rfl }
  colim_cell_surj := fun _ _ _ _ _ _ _ _ _ _ _ => ⟨PUnit.unit, rfl⟩
  colim_cell_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl

end OMA.P83507

theorem OMA.solution : type_of% @OMA.S_mo_83507.main :=
  ⟨fun _E _X => ⟨fun f => OMA.P83507.res f, fun f => OMA.P83507.res_triv f,
    fun f F => ⟨OMA.P83507.termHom f F, OMA.P83507.termHom_proj f F,
      fun β hβ => OMA.P83507.termHom_uniq f F β hβ⟩,
    ⟨fun {_ _} {f f'} g hg => OMA.P83507.termHom f' (OMA.P83507.facOf f g f' hg),
      fun {_ _} {f f'} g hg => OMA.P83507.termHom_proj f' (OMA.P83507.facOf f g f' hg),
      fun f => OMA.P83507.map_id f,
      fun g₁ g₂ h₁ h₂ => OMA.P83507.map_comp g₁ g₂ h₁ h₂ _⟩⟩,
   ⟨OMA.P83507.Etriv, PUnit.unit, fun _ => ⟨PUnit.unit⟩⟩⟩
