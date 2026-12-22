import OMAStatements.S_mo_500118
import Mathlib

open OMA.S_mo_500118

namespace OMA.P_mo_500118

universe u

lemma bcglob (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    IsGlobular (beckChevalleyCell E sq) := by
  unfold IsGlobular beckChevalleyCell
  constructor
  · rw [E.srcV_hcompCell, E.srcV_vcompCell, (E.companion sq.g).srcV_eta,
      (E.conjoint sq.q).srcV_eps, E.vid_vcomp]
  · rw [E.tgtV_hcompCell, E.tgtV_vcompCell, (E.conjoint sq.f).tgtV_eta,
      (E.companion sq.p).tgtV_eps, E.vid_vcomp]

lemma bcfact (E : FramedBicategory.{u}) (sq : VerticalSquare E.toDoubleCat) :
    E.vcompCell (bcCounitCell E sq) (beckChevalleyCell E sq) = bcBoundaryCell E sq := by
  unfold bcCounitCell beckChevalleyCell bcBoundaryCell
  rw [E.interchange _ _ _ _ _ _ (by
    rw [E.tgtV_vcompCell, E.srcV_vcompCell, (E.companion sq.g).tgtV_eps,
        (E.conjoint sq.f).srcV_eps]
    congr 1
    rw [E.tgtV_vcompCell, E.srcV_vcompCell, (E.companion sq.g).tgtV_eta,
      (E.conjoint sq.q).tgtV_eps, (E.conjoint sq.f).srcV_eta,
      (E.companion sq.p).srcV_eps, sq.comm])]
  simp only [← E.vcompCell_assoc, (E.companion sq.g).vcomp_eps_eta,
    (E.conjoint sq.f).vcomp_eps_eta]

lemma glid (D : DoubleCat.{u}) {A B : D.Obj} (M : D.HHom A B) : IsGlobular (D.cid M) :=
  ⟨D.srcV_cid M,D.tgtV_cid M⟩

lemma glcomp (D : DoubleCat.{u}) {A B : D.Obj} {K M N : D.HHom A B}
    {a : D.Cell M N} {b : D.Cell K M} (ha : IsGlobular a) (hb : IsGlobular b) :
    IsGlobular (D.vcompCell a b) := by
  constructor <;> simp only [D.srcV_vcompCell,D.tgtV_vcompCell,ha.1,ha.2,hb.1,hb.2,D.vid_vcomp]

lemma glmap {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B)
    {A C : E.Obj} {M N : E.HHom A C} {a : E.Cell M N} (ha : IsGlobular a) :
    IsGlobular (F.cmap a) := by
  constructor <;> simp only [F.srcV_cmap,F.tgtV_cmap,ha.1,ha.2,F.vmap_vid]

lemma cancelCart {E B : DoubleCat.{u}} {F : StrictDoubleFunctor E B}
    {A C : E.Obj} {M N K : E.HHom A C} {a : E.Cell M N}
    (ha : IsGlobularFibrationCartesian F a) {x y : E.Cell K M}
    (hx : IsGlobular x) (hy : IsGlobular y) (hmap : F.cmap x = F.cmap y)
    (hcomp : E.vcompCell a x = E.vcompCell a y) : x = y := by
  apply (ha.2 (E.vcompCell a y) (F.cmap y) (glcomp E ha.1 hy) (glmap F hy)
    (F.cmap_vcompCell a y).symm).unique
  · exact ⟨hx,hmap,hcomp⟩
  · exact ⟨hy,rfl,rfl⟩

lemma transport_vcomp (D : DoubleCat.{u}) {A B C D₁ E F : D.Obj}
    {M M' : D.HHom A B} {N N' : D.HHom C D₁} {K K' : D.HHom E F}
    (hm : M = M') (hn : N = N') (hk : K = K')
    (a : D.Cell N K) (b : D.Cell M N) :
    castCell D hm hk (D.vcompCell a b) =
      D.vcompCell (castCell D hn hk a) (castCell D hm hn b) := by
  subst M'; subst N'; subst K'; rfl

lemma transport_hcomp (D : DoubleCat.{u}) {A B C A' B' C' : D.Obj}
    {M L : D.HHom A B} {M' L' : D.HHom A' B'} {N R : D.HHom B C} {N' R' : D.HHom B' C'}
    (hm : M = L) (hn : N = R) (hm' : M' = L') (hn' : N' = R')
    (a : D.Cell M M') (b : D.Cell N N') (h : D.tgtV a = D.srcV b)
    (h' : D.tgtV (castCell D hm hm' a) = D.srcV (castCell D hn hn' b)) :
    castCell D (congrArg₂ D.hcomp hm hn) (congrArg₂ D.hcomp hm' hn') (D.hcompCell a b h) =
      D.hcompCell (castCell D hm hm' a) (castCell D hn hn' b) h' := by
  subst L; subst R; subst L'; subst R'; rfl

lemma transport_trans (D : DoubleCat.{u}) {A B A' B' : D.Obj}
    {M N K : D.HHom A B} {M' N' K' : D.HHom A' B'}
    (h : M = N) (i : N = K) (h' : M' = N') (i' : N' = K') (a : D.Cell M M') :
    castCell D (h.trans i) (h'.trans i') a = castCell D i i' (castCell D h h' a) := by
  subst N; subst K; subst N'; subst K'; rfl

lemma bcmap (E B : FramedBicategory.{u}) (F : StrictDoubleFunctor E.toDoubleCat B.toDoubleCat)
    (hF : PreservesFraming F) (sq : VerticalSquare E.toDoubleCat) :
    castCell B.toDoubleCat
      ((F.hmap_hcomp _ _).trans (congrArg₂ B.hcomp (hF.conj_obj sq.q) (hF.comp_obj sq.p)))
      ((F.hmap_hcomp _ _).trans (congrArg₂ B.hcomp (hF.comp_obj sq.g) (hF.conj_obj sq.f)))
      (F.cmap (beckChevalleyCell E sq)) = beckChevalleyCell B (mapSquare F sq) := by
  let l := E.vcompCell (E.companion sq.g).eta (E.conjoint sq.q).eps
  let r := E.vcompCell (E.conjoint sq.f).eta (E.companion sq.p).eps
  have h : E.tgtV l = E.srcV r := by
    dsimp [l,r]
    rw [E.tgtV_vcompCell,E.srcV_vcompCell,(E.companion sq.g).tgtV_eta,
      (E.conjoint sq.q).tgtV_eps,(E.conjoint sq.f).srcV_eta,
      (E.companion sq.p).srcV_eps,sq.comm]
  have h' : B.tgtV (F.cmap l) = B.srcV (F.cmap r) := by
    rw [F.tgtV_cmap,F.srcV_cmap,h]
  let hl := hF.conj_obj sq.q
  let hr := hF.comp_obj sq.p
  let hl' := hF.comp_obj sq.g
  let hr' := hF.conj_obj sq.f
  have el : castCell B.toDoubleCat hl hl' (F.cmap l) =
      B.vcompCell (B.companion (F.vmap sq.g)).eta (B.conjoint (F.vmap sq.q)).eps := by
    dsimp [l,hl,hl']
    rw [F.cmap_vcompCell,transport_vcomp B.toDoubleCat _ (F.hmap_hunit _) _,hF.comp_eta,hF.conj_eps]
  have er : castCell B.toDoubleCat hr hr' (F.cmap r) =
      B.vcompCell (B.conjoint (F.vmap sq.f)).eta (B.companion (F.vmap sq.p)).eps := by
    dsimp [r,hr,hr']
    rw [F.cmap_vcompCell,transport_vcomp B.toDoubleCat _ (F.hmap_hunit _) _,hF.conj_eta,hF.comp_eps]
  have h'' : B.tgtV (castCell B.toDoubleCat hl hl' (F.cmap l)) =
      B.srcV (castCell B.toDoubleCat hr hr' (F.cmap r)) := by
    rw [el,er,B.tgtV_vcompCell,B.srcV_vcompCell,(B.companion _).tgtV_eta,
      (B.conjoint _).tgtV_eps,(B.conjoint _).srcV_eta,(B.companion _).srcV_eps,
      ← F.vmap_vcomp,← F.vmap_vcomp,sq.comm]
  change castCell B.toDoubleCat _ _ (F.cmap (E.hcompCell l r h)) = _
  rw [transport_trans B.toDoubleCat (F.hmap_hcomp _ _) (congrArg₂ B.hcomp hl hr)
    (F.hmap_hcomp _ _) (congrArg₂ B.hcomp hl' hr'),
    F.cmap_hcompCell l r h h',
    transport_hcomp B.toDoubleCat hl hr hl' hr' _ _ h' h'']
  unfold beckChevalleyCell
  congr 1 <;> assumption

lemma isoCart {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B)
    {A C : E.Obj} {M N : E.HHom A C} {a : E.Cell M N} (ha : IsGlobularIso a) :
    IsGlobularFibrationCartesian F a := by
  obtain ⟨hga,b,hgb,hba,hab⟩ := ha
  refine ⟨hga, ?_⟩
  intro K γ δB hg hd he
  refine ⟨E.vcompCell b γ, ⟨glcomp E hgb hg, ?_, ?_⟩, ?_⟩
  · rw [F.cmap_vcompCell, ← he, ← B.vcompCell_assoc, ← F.cmap_vcompCell, hba,
      F.cmap_cid,B.cid_vcompCell]
  · rw [← E.vcompCell_assoc,hab,E.cid_vcompCell]
  · intro y hy
    rw [← hy.2.2, ← E.vcompCell_assoc,hba,E.cid_vcompCell]

lemma cast_gl (D : DoubleCat.{u}) {A B : D.Obj} {M M' N N' : D.HHom A B}
    (h : M = M') (k : N = N') (a : D.Cell M N) :
    IsGlobular (castCell D h k a) ↔ IsGlobular a := by subst M'; subst N'; rfl

lemma cast_eq (D : DoubleCat.{u}) {A B : D.Obj} {M M' N N' : D.HHom A B}
    (h : M = M') (k : N = N') (a : D.Cell M N) (b : D.Cell M' N') :
    castCell D h k a = b ↔ a = castCell D h.symm k.symm b := by subst M'; subst N'; rfl

lemma cast_laws (D : DoubleCat.{u}) {A C : D.Obj} {L M N : D.HHom A C}
    (h : M = L) (a : D.Cell L N) (b : D.Cell M N) (hb : castCell D h rfl b = a) :
    let i := castCell D rfl h.symm (D.cid L)
    let j := castCell D h.symm rfl (D.cid L)
    D.vcompCell b i = a ∧ D.vcompCell a j = b ∧
    D.vcompCell i j = D.cid M ∧ D.vcompCell j i = D.cid L := by
  subst M
  change b = a at hb
  subst b
  exact ⟨D.vcompCell_cid _,D.vcompCell_cid _,D.cid_vcompCell _,D.cid_vcompCell _⟩

lemma lift_comp {E B : DoubleCat.{u}} (F : StrictDoubleFunctor E B)
    (hf : IsGlobularCellFibration F) {A C : E.Obj} {L N : E.HHom A C} (a : E.Cell L N)
    (ga : IsGlobular a) {S T : B.HHom (F.obj A) (F.obj C)}
    (hs : F.hmap L = S) (ht : F.hmap N = T) (b : B.Cell S T)
    (hb : castCell B hs ht (F.cmap a) = b) :
    ∃ (M : E.HHom A C) (hm : F.hmap M = S) (α : E.Cell M N),
      IsGlobularFibrationCartesian F α ∧ castCell B hm ht (F.cmap α) = b ∧
      (∃! κ : E.Cell L M, IsGlobular κ ∧ castCell B hs hm (F.cmap κ) = B.cid S ∧ E.vcompCell α κ = a) ∧
      (∀ κ : E.Cell L M, IsGlobular κ → castCell B hs hm (F.cmap κ) = B.cid S →
        E.vcompCell α κ = a → (IsGlobularFibrationCartesian F a ↔ IsGlobularIso κ)) ∧
      (IsGlobularIso a → IsGlobularFibrationCartesian F a) := by
  subst S; subst T; subst b
  obtain ⟨M,hm,α,hα,hmap⟩ := hf (F.cmap a) (glmap F ga)
  let i := castCell B rfl hm.symm (B.cid (F.hmap L))
  let j := castCell B hm.symm rfl (B.cid (F.hmap L))
  have gi : IsGlobular i := (cast_gl B _ _ _).2 (glid B _)
  have gj : IsGlobular j := (cast_gl B _ _ _).2 (glid B _)
  obtain ⟨hi,hj,hij,hji⟩ := cast_laws B hm (F.cmap a) (F.cmap α) hmap
  obtain ⟨κ,hκ,uk⟩ := hα.2 a i ga gi hi
  have hkmap := (cast_eq B rfl hm _ _).2 hκ.2.1
  refine ⟨M,hm,α,hα,hmap,⟨κ,⟨hκ.1,hkmap,hκ.2.2⟩,?_⟩,?_,isoCart F⟩
  · intro x hx
    exact uk x ⟨hx.1,(cast_eq B rfl hm _ _).1 hx.2.1,hx.2.2⟩
  · intro k gk mk ek
    have mk' := (cast_eq B rfl hm _ _).1 mk
    constructor
    · intro ha
      obtain ⟨l,⟨gl,ml,el⟩,_⟩ := ha.2 α j hα.1 gj hj
      refine ⟨gk,l,gl,?_,?_⟩
      · apply cancelCart ha (glcomp E gl gk) (glid E _)
        · rw [F.cmap_vcompCell,ml,mk',hji,F.cmap_cid]
        · rw [← E.vcompCell_assoc,el,ek,E.vcompCell_cid]
      · apply cancelCart hα (glcomp E gk gl) (glid E _)
        · rw [F.cmap_vcompCell,mk',ml,hij,F.cmap_cid]
        · rw [← E.vcompCell_assoc,ek,el,E.vcompCell_cid]
    · intro hk
      obtain ⟨_,l,gl,lk,kl⟩ := hk
      refine ⟨ga,?_⟩
      intro K γ δ hg gd eq
      have eq' : B.vcompCell (F.cmap α) (B.vcompCell (F.cmap k) δ) = F.cmap γ := by
        rw [← B.vcompCell_assoc,← F.cmap_vcompCell,ek,eq]
      obtain ⟨x,⟨gx,mx,ex⟩,ux⟩ := hα.2 γ _ hg (glcomp B (glmap F gk) gd) eq'
      refine ⟨E.vcompCell l x,⟨glcomp E gl gx,?_,?_⟩,?_⟩
      · rw [F.cmap_vcompCell,mx,← B.vcompCell_assoc,← F.cmap_vcompCell,lk,F.cmap_cid,B.cid_vcompCell]
      · rw [← ek, E.vcompCell_assoc, ← E.vcompCell_assoc k l, kl,E.cid_vcompCell,ex]
      · intro y hy
        have e : E.vcompCell k y = x := ux _ ⟨glcomp E gk hy.1,by rw [F.cmap_vcompCell,hy.2.1],
          by rw [← E.vcompCell_assoc,ek,hy.2.2]⟩
        rw [← e,← E.vcompCell_assoc,lk,E.cid_vcompCell]

lemma zcart {A B A' B' : Z2SquareDC.Obj} {M : Z2SquareDC.HHom A B}
    {N : Z2SquareDC.HHom A' B'} (a : Z2SquareDC.Cell M N) : IsCartesianCell Z2SquareDC a := by
  intro X Y K g u v hu hv
  change Bool at M N K u v
  rcases a with ⟨⟨a,b⟩,ha⟩
  rcases g with ⟨⟨c,d⟩,hg⟩
  change xor b M = xor N a at ha
  change xor d K = xor N c at hg
  change c = xor a u at hu
  change d = xor b v at hv
  subst c; subst d
  have he : xor v K = xor M u := by
    cases a <;> cases b <;> cases M <;> cases N <;> cases K <;> cases u <;> cases v <;>
      first | rfl | contradiction
  refine ⟨⟨(u,v),he⟩,⟨rfl,rfl,Subtype.ext rfl⟩,?_⟩
  intro y hy
  apply Subtype.ext
  exact Prod.ext hy.1 hy.2.1

def zcomp {A B : Z2SquareDC.Obj} (f : Z2SquareDC.VHom A B) : Companion Z2SquareDC f where
  obj := f
  eta := ⟨(false,f),by cases f <;> rfl⟩
  eps := ⟨(f,false),by cases f <;> rfl⟩
  srcV_eta := rfl
  tgtV_eta := rfl
  srcV_eps := rfl
  tgtV_eps := rfl
  vcomp_eps_eta := by apply Subtype.ext; cases f <;> rfl
  eps_cartesian := zcart _

def zconj {A B : Z2SquareDC.Obj} (f : Z2SquareDC.VHom A B) : Conjoint Z2SquareDC f where
  obj := f
  eta := ⟨(f,false),by cases f <;> rfl⟩
  eps := ⟨(false,f),by cases f <;> rfl⟩
  srcV_eta := rfl
  tgtV_eta := rfl
  srcV_eps := rfl
  tgtV_eps := rfl
  vcomp_eps_eta := by apply Subtype.ext; cases f <;> rfl
  eps_cartesian := zcart _

lemma bcart {A B A' B' : BoolCellDC.Obj} {M : BoolCellDC.HHom A B}
    {N : BoolCellDC.HHom A' B'} (a : BoolCellDC.Cell M N) : IsCartesianCell BoolCellDC a := by
  intro X Y K g u v hu hv
  refine ⟨xor a g,⟨by cases u; rfl,by cases v; rfl,?_⟩,?_⟩
  · cases a <;> cases g <;> rfl
  · intro y hy
    have h := hy.2.2
    change xor a y = g at h
    subst g
    cases a <;> cases y <;> rfl

def bcomp {A B : BoolCellDC.Obj} (f : BoolCellDC.VHom A B) : Companion BoolCellDC f :=
  ⟨(),false,false,rfl,by cases f; rfl,by cases f; rfl,rfl,rfl,bcart _⟩

def bconj {A B : BoolCellDC.Obj} (f : BoolCellDC.VHom A B) : Conjoint BoolCellDC f :=
  ⟨(),false,false,by cases f; rfl,rfl,rfl,by cases f; rfl,rfl,bcart _⟩

end OMA.P_mo_500118

open OMA.P_mo_500118

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_500118.main := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro E sq
    refine ⟨bcglob E sq,bcfact E sq,?_⟩
    intro α hα h
    have hc' : IsCartesianCell E.toDoubleCat (bcCounitCell E sq) := by
      unfold bcCounitCell
      exact E.hcomp_cartesian _ _ _ (E.companion sq.g).eps_cartesian (E.conjoint sq.f).eps_cartesian
    exact (hc' (bcBoundaryCell E sq) (E.vid sq.B) (E.vid sq.A)
      (by rw [← bcfact E sq,E.srcV_vcompCell,(bcglob E sq).1])
      (by rw [← bcfact E sq,E.tgtV_vcompCell,(bcglob E sq).2])).unique
      ⟨hα.1,hα.2,h⟩ ⟨(bcglob E sq).1,(bcglob E sq).2,bcfact E sq⟩
  · intro E B F sq
    refine ⟨glmap F (bcglob E sq),?_,?_⟩
    · rw [← F.cmap_vcompCell,bcfact]
    · rw [← F.vmap_vcomp,← F.vmap_vcomp,sq.comm]
  · intro E B F sq hf α h e
    exact hf α _ h (bcglob E sq) e
  · exact bcmap
  · intro E B F hF hf sq
    exact lift_comp F hf _ (bcglob E sq) _ _ _ (bcmap E B F hF sq)
  · refine ⟨@zcomp,@zconj,(fun α β h _ _ => zcart _),?_⟩
    let sq : VerticalSquare Z2SquareDC := ⟨(),(),(),(),false,true,true,false,rfl⟩
    refine ⟨sq,?_,by change false ≠ true; decide,?_⟩
    · intro X a b h
      change xor true a = xor false b at h
      refine ⟨a,⟨by cases a <;> rfl,?_⟩,?_⟩
      · cases a <;> cases b <;> first | rfl | contradiction
      · intro y hy
        cases y <;> exact hy.1
    · refine ⟨bcglob _ _, ⟨(false,false),rfl⟩,⟨rfl,rfl⟩,?_,?_⟩ <;> apply Subtype.ext <;> rfl
  · refine ⟨@bcomp,@bconj,(fun α β h _ _ => bcart _),?_,?_⟩
    · intro A C MB N β hβ
      have h : boolCellToTerm.hmap N = MB := by cases MB; rfl
      refine ⟨N,h,false,⟨⟨rfl,rfl⟩,?_⟩,?_⟩
      · intro K γ δB hg hd he
        refine ⟨γ,⟨hg,by cases δB; rfl,by cases γ <;> rfl⟩,?_⟩
        intro y hy
        have h := hy.2.2
        change xor false y = γ at h
        cases y <;> exact h
      · cases MB; cases β; rfl
    · exact ⟨⟨(),(),(),(),(),(),(),(),rfl⟩,true,⟨rfl,rfl⟩,by change true ≠ false; decide,rfl⟩
