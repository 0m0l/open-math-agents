import OMAStatements.S_mo_479716
import Mathlib
-- Credit: @pankajarm

namespace X249W2A
open OMA.S_mo_479716

theorem simpMap_ext {X Y : SimpSet} (f g : SimpMap X Y) (h : ∀ n x, f.map n x = g.map n x) :
    f = g := by
  cases f; cases g
  simp only [SimpMap.mk.injEq]
  funext n x
  exact h n x

theorem semiSimpMap_ext {A B : SemiSimpSet} (f g : SemiSimpMap A B)
    (h : ∀ n x, f.map n x = g.map n x) : f = g := by
  cases f; cases g
  simp only [SemiSimpMap.mk.injEq]
  funext n x
  exact h n x

/-! Part 1: free degeneracies via a quotient. -/

abbrev Pre (A : SemiSimpSet) (n : Nat) : Type := Σ m : Nat, MonoMap n m × A.obj m

inductive FRel (A : SemiSimpSet) (n : Nat) : Pre A n → Pre A n → Prop
  | mk {m m' : Nat} (i : MonoInj m' m) (f : MonoMap n m') (x : A.obj m) :
      FRel A n ⟨m, monoComp i.toMono f, x⟩ ⟨m', f, A.actInj i x⟩

def preAct (A : SemiSimpSet) {k n : Nat} (α : MonoMap k n) (s : Pre A n) : Pre A k :=
  ⟨s.1, monoComp s.2.1 α, s.2.2⟩

def FD (A : SemiSimpSet) : SimpSet where
  obj n := Quot (FRel A n)
  act α := Quot.map (preAct A α) (by
    intro a b h
    cases h with
    | mk i f x => exact FRel.mk i (monoComp f α) x)
  act_id n x := by
    induction x using Quot.ind
    rfl
  act_comp g f x := by
    induction x using Quot.ind
    rfl

def FDunit (A : SemiSimpSet) : SemiSimpMap A (forgetDeg (FD A)) where
  map n x := Quot.mk _ ⟨n, monoId n, x⟩
  natural f x := (Quot.sound (FRel.mk f (monoId _) x)).symm

def FDlift (A : SemiSimpSet) (Y : SimpSet) (g : SemiSimpMap A (forgetDeg Y)) : SimpMap (FD A) Y where
  map n := Quot.lift (fun s : Pre A n => Y.act s.2.1 (g.map s.1 s.2.2)) (by
    intro a b h
    cases h with
    | mk i f x =>
      exact (Y.act_comp i.toMono f _).trans (congrArg (Y.act f) (g.natural i x).symm))
  natural α x := by
    induction x using Quot.ind
    exact Y.act_comp _ _ _

theorem FD_free (A : SemiSimpSet) : IsFreeDegReplacement A (FD A) (FDunit A) := by
  intro Y
  refine ⟨fun f => semiSimpComp (forgetDegMap f) (FDunit A), FDlift A Y, fun _ => rfl, ?_, ?_⟩
  · intro f
    apply simpMap_ext
    intro n x
    induction x using Quot.ind with
    | mk s =>
      obtain ⟨m, f', x⟩ := s
      exact (f.natural f' (Quot.mk _ ⟨m, monoId m, x⟩)).symm
  · intro g
    apply semiSimpMap_ext
    intro n x
    exact Y.act_id n _

theorem part1a : ∀ A : SemiSimpSet, ∃ (FA : SimpSet) (unitA : SemiSimpMap A (forgetDeg FA)),
    IsFreeDegReplacement A FA unitA := fun A => ⟨FD A, FDunit A, FD_free A⟩

theorem part1b : ∀ X : SimpSet, ∃ (FX : SimpSet) (unitX : SemiSimpMap (forgetDeg X) (forgetDeg FX))
      (counitX : SimpMap FX X),
      IsFreeDegReplacement (forgetDeg X) FX unitX ∧
      (∀ n x, (semiSimpComp (forgetDegMap counitX) unitX).map n x = x) ∧
      (∀ (Y : SimpSet) (f1 f2 : SimpMap X Y),
        forgetDegMap f1 = forgetDegMap f2 → f1 = f2) ∧
      (∀ (Y : SimpSet) (g : SemiSimpMap (forgetDeg X) (forgetDeg Y)),
        (∃ f : SimpMap X Y, forgetDegMap f = g) ↔
        ∃ h : SimpMap FX Y, semiSimpComp (forgetDegMap h) unitX = g ∧
          ∃ f : SimpMap X Y, simpComp f counitX = h) := by
  intro X
  let cu : SimpMap (FD (forgetDeg X)) X :=
    FDlift (forgetDeg X) X ⟨fun _ x => x, fun _ _ => rfl⟩
  have hcu : ∀ n x, cu.map n ((FDunit (forgetDeg X)).map n x) = x := fun n x => X.act_id n x
  refine ⟨FD (forgetDeg X), FDunit (forgetDeg X), cu, FD_free _, hcu, ?_, ?_⟩
  · intro Y f1 f2 h
    apply simpMap_ext
    intro n x
    have := congrArg (fun F => F.map n x) h
    exact this
  · intro Y g
    constructor
    · rintro ⟨f, rfl⟩
      refine ⟨simpComp f cu, ?_, f, rfl⟩
      apply semiSimpMap_ext
      intro n x
      show f.map n (cu.map n _) = f.map n x
      rw [hcu]
    · rintro ⟨h, hg, f, rfl⟩
      refine ⟨f, ?_⟩
      rw [← hg]
      apply semiSimpMap_ext
      intro n x
      show f.map n x = f.map n (cu.map n _)
      rw [hcu]

/-! Part 4 witnesses. -/

def C1 : SmallCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp g f := g && f
  id_comp _ := rfl
  comp_id f := Bool.and_true f
  comp_assoc h g f := (Bool.and_assoc h g f).symm

def Emap (n : Nat) (σ : NerveSimplex C1 n) : NerveSimplex C1 n where
  vtx := σ.vtx
  edge i j _ := decide (i = j)
  edge_id i := by simp; rfl
  edge_comp i j k hij hjk := by
    show (decide (j = k) && decide (i = j)) = decide (i = k)
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff]
    omega

def E1 : SemiSimpMap (forgetDeg (nerve C1)) (forgetDeg (nerve C1)) where
  map := Emap
  natural f σ := by
    show Emap _ ((nerve C1).act f.toMono σ) = (nerve C1).act f.toMono (Emap _ σ)
    simp only [Emap, nerve]
    congr 1
    funext i j h
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
    constructor
    · rintro rfl; rfl
    · intro hij
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · have := f.strictMono _ _ hl; rw [hij] at this; exact lt_irrefl _ this
      · have := f.strictMono _ _ hl; rw [hij] at this; exact lt_irrefl _ this

def vtx0 : NerveSimplex C1 0 where
  vtx _ := ()
  edge _ _ _ := true
  edge_id _ := rfl
  edge_comp _ _ _ _ _ := rfl

theorem part4b : ∃ (C1 : SmallCat) (E : SemiSimpMap (forgetDeg (nerve C1)) (forgetDeg (nerve C1))),
      ¬ IsWeaklyUnitalNerveMap C1 C1 E ∧
      ¬ ∃ G : SimpMap (nerve C1) (nerve C1), forgetDegMap G = E := by
  refine ⟨C1, E1, ?_, ?_⟩
  · intro h
    obtain ⟨g, h1, _⟩ := h vtx0
    have key : ∀ b : Bool, (b && false) ≠ true := by decide
    exact key g h1
  · rintro ⟨G, hG⟩
    have h1 := congrArg (fun F => F.map 1 (degenEdge (nerve C1) vtx0)) hG
    have h2 : G.map 1 (degenEdge (nerve C1) vtx0) = (nerve C1).act codegen0 (G.map 0 vtx0) :=
      G.natural codegen0 vtx0
    have h3 := congrArg (fun σ : NerveSimplex C1 1 =>
      (σ.edge ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) : Bool)) (h2.symm.trans h1)
    have h4 : ((nerve C1).act codegen0 (G.map 0 vtx0)).edge ⟨0, by omega⟩ ⟨1, by omega⟩
        (Nat.zero_le 1) = C1.id _ := (G.map 0 vtx0).edge_id _
    rw [h4] at h3
    have h5 : (true : Bool) = false := h3
    exact Bool.noConfusion h5

def C0 : GpdCat where
  Obj := Unit
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  Hom2 _ _ := Unit
  id2 _ := ()
  vcomp _ _ := ()
  inv2 _ := ()
  vcomp_id _ := rfl
  id_vcomp _ := rfl
  vcomp_assoc _ _ _ := rfl
  vcomp_inv _ := rfl
  inv_vcomp _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_id_left _ := rfl
  hcomp_id_right _ := rfl
  hcomp_assoc _ _ _ := rfl

def D0 : GpdCat where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp g f := g && f
  id_comp _ := rfl
  comp_id f := Bool.and_true f
  comp_assoc h g f := (Bool.and_assoc h g f).symm
  Hom2 _ _ := Unit
  id2 _ := ()
  vcomp _ _ := ()
  inv2 _ := ()
  vcomp_id _ := rfl
  id_vcomp _ := rfl
  vcomp_assoc _ _ _ := rfl
  vcomp_inv _ := rfl
  inv_vcomp _ := rfl
  hcomp _ _ := ()
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_id_left _ := rfl
  hcomp_id_right _ := rfl
  hcomp_assoc _ _ _ := rfl

def PF (b : Bool) : Pseudofunctor C0 D0 where
  obj _ := ()
  map _ := b
  map2 _ := ()
  map2_id _ := rfl
  map2_vcomp _ _ := rfl
  unitIso _ := ()
  compIso _ _ := ()
  compIso_nat _ _ := rfl
  compIso_assoc _ _ _ := rfl
  unit_left _ := rfl
  unit_right _ := rfl

def PFiso : GpdNatIso (PF true) (PF false) where
  comp1 _ := true
  inv1 _ := true
  left_inv _ := rfl
  right_inv _ := rfl
  nat2 _ := ()
  nat2_mod _ := rfl
  nat2_id _ := rfl
  nat2_comp _ _ := rfl

theorem part4a : ∃ (C0 D0 : GpdCat) (P : Pseudofunctor C0 D0),
      ¬ IsStrictlyUnital P ∧
      ∃ Q : Pseudofunctor C0 D0, IsStrictlyUnital Q ∧ Nonempty (GpdNatIso Q P) := by
  refine ⟨C0, D0, PF false, ?_, PF true, ?_, ⟨PFiso⟩⟩
  · intro h
    obtain ⟨h1, _⟩ := h ()
    exact Bool.false_ne_true h1
  · intro x
    exact ⟨rfl, rfl⟩

/-! Part 3: strictification. -/

section P3
variable {C D : GpdCat}

theorem ch_merge {x y : D.Obj} {f1 f2 g1 g2 h1 h2 : D.Hom x y} (ha : f1 = f2) (hb : g1 = g2)
    (hc : h1 = h2) (β : D.Hom2 g1 h1) (α : D.Hom2 f1 g1) :
    D.vcomp (castHom2 D hb hc β) (castHom2 D ha hb α) = castHom2 D ha hc (D.vcomp β α) := by
  subst ha; subst hb; subst hc; rfl

theorem ch_split {x y : D.Obj} {f1 f2 g1 g2 h1 h2 : D.Hom x y} (ha : f1 = f2) (hb : g1 = g2)
    (hc : h1 = h2) (β : D.Hom2 g1 h1) (α : D.Hom2 f1 g1) :
    castHom2 D ha hc (D.vcomp β α) = D.vcomp (castHom2 D hb hc β) (castHom2 D ha hb α) :=
  (ch_merge ha hb hc β α).symm

theorem ch_ch {x y : D.Obj} {f1 f2 f3 g1 g2 g3 : D.Hom x y} (h1 : f1 = f2) (h2 : f2 = f3)
    (k1 : g1 = g2) (k2 : g2 = g3) (α : D.Hom2 f1 g1) :
    castHom2 D h2 k2 (castHom2 D h1 k1 α) = castHom2 D (h1.trans h2) (k1.trans k2) α := by
  subst h1; subst h2; subst k1; subst k2; rfl

theorem chm_self {x y : D.Obj} {f g : D.Hom x y} (h1 : f = f) (h2 : g = g) (α : D.Hom2 f g) :
    castHom2 D h1 h2 α = α := rfl

theorem ch_congr {x y : D.Obj} {f1 f2 g1 g2 : D.Hom x y} (hf : f1 = f2) (hg : g1 = g2)
    (α β : D.Hom2 f1 g1) (h : α = β) : castHom2 D hf hg α = castHom2 D hf hg β := by rw [h]

theorem hcomp_castL {x y z : D.Obj} {g1 g2 g1' g2' : D.Hom y z} {f1 f2 : D.Hom x y}
    (h1 : g1 = g1') (h2 : g2 = g2') (β : D.Hom2 g1 g2) (α : D.Hom2 f1 f2) :
    D.hcomp (castHom2 D h1 h2 β) α =
      castHom2 D (by rw [h1] : D.comp g1 f1 = D.comp g1' f1) (by rw [h2]) (D.hcomp β α) := by
  subst h1; subst h2; rfl

theorem hcomp_castR {x y z : D.Obj} {g1 g2 : D.Hom y z} {f1 f2 f1' f2' : D.Hom x y}
    (h1 : f1 = f1') (h2 : f2 = f2') (β : D.Hom2 g1 g2) (α : D.Hom2 f1 f2) :
    D.hcomp β (castHom2 D h1 h2 α) =
      castHom2 D (by rw [h1] : D.comp g1 f1 = D.comp g1 f1') (by rw [h2]) (D.hcomp β α) := by
  subst h1; subst h2; rfl

theorem ndrec_ch {x y : D.Obj} {a a' b b' : D.Hom x y} (ha : a = a') (hb : b = b')
    (α : D.Hom2 a b) :
    Eq.ndrec (motive := fun v => D.Hom2 a' v) (Eq.ndrec (motive := fun u => D.Hom2 u b) α ha) hb =
      castHom2 D ha hb α := by
  subst ha; subst hb; rfl

theorem hcl0 {x y : D.Obj} {f1 f2 : D.Hom x y} (α : D.Hom2 f1 f2) :
    castHom2 D (D.id_comp f1) (D.id_comp f2) (D.hcomp (D.id2 (D.id y)) α) = α := by
  have h := D.hcomp_id_left α
  rwa [ndrec_ch] at h

theorem hcr0 {x y : D.Obj} {f1 f2 : D.Hom x y} (α : D.Hom2 f1 f2) :
    castHom2 D (D.comp_id f1) (D.comp_id f2) (D.hcomp α (D.id2 (D.id x))) = α := by
  have h := D.hcomp_id_right α
  rwa [ndrec_ch] at h

theorem hca0 {w x y z : D.Obj} {h1 h2 : D.Hom y z} {g1 g2 : D.Hom x y} {f1 f2 : D.Hom w x}
    (γ : D.Hom2 h1 h2) (β : D.Hom2 g1 g2) (α : D.Hom2 f1 f2) :
    castHom2 D (D.comp_assoc h1 g1 f1) (D.comp_assoc h2 g2 f2) (D.hcomp γ (D.hcomp β α)) =
      D.hcomp (D.hcomp γ β) α := by
  have h := D.hcomp_assoc γ β α
  rwa [ndrec_ch] at h

theorem hcl {x y : D.Obj} {f1 f2 : D.Hom x y} (α : D.Hom2 f1 f2) :
    D.hcomp (D.id2 (D.id y)) α = castHom2 D (D.id_comp f1).symm (D.id_comp f2).symm α := by
  conv_rhs => rw [← hcl0 α]
  rw [ch_ch]; rfl

theorem hcr {x y : D.Obj} {f1 f2 : D.Hom x y} (α : D.Hom2 f1 f2) :
    D.hcomp α (D.id2 (D.id x)) = castHom2 D (D.comp_id f1).symm (D.comp_id f2).symm α := by
  conv_rhs => rw [← hcr0 α]
  rw [ch_ch]; rfl

theorem cancel1 {x y : D.Obj} {f g h : D.Hom x y} (a : D.Hom2 f g) (b : D.Hom2 h f) :
    D.vcomp (D.inv2 a) (D.vcomp a b) = b := by
  rw [D.vcomp_assoc, D.vcomp_inv, D.id_vcomp]

theorem cancel2 {x y : D.Obj} {f g h : D.Hom x y} (a : D.Hom2 f g) (b : D.Hom2 h g) :
    D.vcomp a (D.vcomp (D.inv2 a) b) = b := by
  rw [D.vcomp_assoc, D.inv_vcomp, D.id_vcomp]

theorem ic' {x y z : D.Obj} {g1 g2 g3 : D.Hom y z} {f1 f2 f3 : D.Hom x y} {k : D.Hom x z}
    (β2 : D.Hom2 g2 g3) (β1 : D.Hom2 g1 g2) (α2 : D.Hom2 f2 f3) (α1 : D.Hom2 f1 f2)
    (t : D.Hom2 k (D.comp g1 f1)) :
    D.vcomp (D.hcomp β2 α2) (D.vcomp (D.hcomp β1 α1) t) =
      D.vcomp (D.hcomp (D.vcomp β2 β1) (D.vcomp α2 α1)) t := by
  rw [D.vcomp_assoc, D.interchange]

theorem ic_vcomp_id {x y z : D.Obj} {g1 : D.Hom y z} {f1 f2 f3 : D.Hom x y}
    (α2 : D.Hom2 f2 f3) (α1 : D.Hom2 f1 f2) :
    D.hcomp (D.id2 g1) (D.vcomp α2 α1) = D.vcomp (D.hcomp (D.id2 g1) α2) (D.hcomp (D.id2 g1) α1) := by
  rw [D.interchange, D.id_vcomp]

variable (P : Pseudofunctor C D)
  (F : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (P.obj x) (P.obj y))
  (φ : ∀ {x y : C.Obj} (f : C.Hom x y), D.Hom2 (F f) (P.map f))

theorem phi_cast {x y : C.Obj} {f1 f2 : C.Hom x y} (e : f1 = f2) :
    castHom2 D (congrArg P.map e) (congrArg F e) (D.inv2 (φ f1)) = D.inv2 (φ f2) := by
  subst e; rfl

abbrev TP : Pseudofunctor C D where
  obj := P.obj
  map := F
  map2 {_ _ f g} α := D.vcomp (D.inv2 (φ g)) (D.vcomp (P.map2 α) (φ f))
  map2_id f := by
    simp only [P.map2_id, D.id_vcomp, D.vcomp_inv]
  map2_vcomp β α := by
    simp only [P.map2_vcomp, ← D.vcomp_assoc, cancel2]
  unitIso x := D.vcomp (D.inv2 (φ (C.id x))) (P.unitIso x)
  compIso g f := D.vcomp (D.inv2 (φ (C.comp g f))) (D.vcomp (P.compIso g f) (D.hcomp (φ g) (φ f)))
  compIso_nat {_ _ _ g1 g2 f1 f2} β α := by
    simp only [← D.vcomp_assoc, cancel2, D.interchange]
    rw [D.vcomp_assoc (P.map2 (C.hcomp β α)), P.compIso_nat]
    simp only [← D.vcomp_assoc, D.interchange]
  compIso_assoc h g f := by
    simp only [← D.vcomp_assoc, cancel2, D.interchange, D.vcomp_id]
    rw [show D.hcomp (φ h) (D.vcomp (P.compIso g f) (D.hcomp (φ g) (φ f))) =
        D.vcomp (D.hcomp (D.id2 _) (P.compIso g f)) (D.hcomp (φ h) (D.hcomp (φ g) (φ f))) by
      rw [D.interchange, D.id_vcomp]]
    rw [show D.hcomp (D.vcomp (P.compIso h g) (D.hcomp (φ h) (φ g))) (φ f) =
        D.vcomp (D.hcomp (P.compIso h g) (D.id2 _)) (D.hcomp (D.hcomp (φ h) (φ g)) (φ f)) by
      rw [D.interchange, D.id_vcomp]]
    rw [D.vcomp_assoc (P.compIso (C.comp h g) f), D.vcomp_assoc (P.compIso h (C.comp g f)),
      ch_split _ (congrArg P.map (C.comp_assoc h g f)),
      ch_split _ (D.comp_assoc (P.map h) (P.map g) (P.map f)),
      phi_cast P F φ (C.comp_assoc h g f), P.compIso_assoc, hca0]
  unit_left {x y} f := by
    simp only [← D.vcomp_assoc, cancel2, D.interchange, D.vcomp_id]
    rw [show D.hcomp (P.unitIso y) (φ f) =
        D.vcomp (D.hcomp (P.unitIso y) (D.id2 _)) (D.hcomp (D.id2 _) (φ f)) by
      rw [D.interchange, D.vcomp_id, D.id_vcomp]]
    rw [D.vcomp_assoc (P.compIso (C.id y) f),
      ch_split _ (congrArg P.map (C.id_comp f)),
      ch_split _ (D.id_comp (P.map f)),
      phi_cast P F φ (C.id_comp f), P.unit_left, hcl0, D.id_vcomp, D.vcomp_inv]
  unit_right {x y} f := by
    simp only [← D.vcomp_assoc, cancel2, D.interchange, D.vcomp_id]
    rw [show D.hcomp (φ f) (P.unitIso x) =
        D.vcomp (D.hcomp (D.id2 _) (P.unitIso x)) (D.hcomp (φ f) (D.id2 _)) by
      rw [D.interchange, D.vcomp_id, D.id_vcomp]]
    rw [D.vcomp_assoc (P.compIso f (C.id x)),
      ch_split _ (congrArg P.map (C.comp_id f)),
      ch_split _ (D.comp_id (P.map f)),
      phi_cast P F φ (C.comp_id f), P.unit_right, hcr0, D.id_vcomp, D.vcomp_inv]

def TPiso : GpdNatIso (TP P F φ) P where
  comp1 x := D.id (P.obj x)
  inv1 x := D.id (P.obj x)
  left_inv _ := D.id_comp _
  right_inv _ := D.id_comp _
  nat2 f := castHom2 D (D.comp_id (P.map f)).symm (D.id_comp (F f)).symm (D.inv2 (φ f))
  nat2_mod α := by
    dsimp only [TP]
    rw [hcl, hcr, ch_merge, ch_merge]
    apply ch_congr
    simp only [TP, ← D.vcomp_assoc, D.inv_vcomp, D.vcomp_id]
  nat2_id x := by
    dsimp only [TP]
    rw [hcl, hcr, ch_merge, ch_merge]
    apply ch_congr
    simp only [TP, D.vcomp_id]
  nat2_comp g f := by
    dsimp only [TP]
    rw [hcl, hcr, hcomp_castL, hcomp_castR, ch_ch, ch_ch, ch_merge, ch_merge, ch_merge]
    apply ch_congr
    simp only [TP, ← D.vcomp_assoc, D.interchange, ic', D.inv_vcomp, D.vcomp_id, D.id_vcomp,
      D.hcomp_id]

def FP (dO : ∀ x y : C.Obj, Decidable (x = y))
    (dI : ∀ (x : C.Obj) (f : C.Hom x x), Decidable (f = C.id x))
    (P : Pseudofunctor C D) {x y : C.Obj} (f : C.Hom x y) :
    Σ F : D.Hom (P.obj x) (P.obj y), D.Hom2 F (P.map f) :=
  @dite _ (x = y) (dO x y) (fun h => by
      subst h
      exact @dite _ (f = C.id x) (dI x f) (fun h2 => ⟨D.id _, h2 ▸ P.unitIso x⟩)
        (fun _ => ⟨P.map f, D.id2 _⟩))
    (fun _ => ⟨P.map f, D.id2 _⟩)

theorem FP_id (dO : ∀ x y : C.Obj, Decidable (x = y))
    (dI : ∀ (x : C.Obj) (f : C.Hom x x), Decidable (f = C.id x))
    (P : Pseudofunctor C D) (x : C.Obj) :
    FP dO dI P (C.id x) = ⟨D.id _, P.unitIso x⟩ := by
  unfold FP
  rw [dif_pos rfl]
  show @dite _ (C.id x = C.id x) (dI x (C.id x)) _ _ = _
  rw [dif_pos rfl]

theorem part3 : ∀ (C D : GpdCat),
      (∀ x y : C.Obj, Decidable (x = y)) →
      (∀ (x : C.Obj) (f : C.Hom x x), Decidable (f = C.id x)) →
      ∀ P : Pseudofunctor C D,
        ∃ Q : Pseudofunctor C D, IsStrictlyUnital Q ∧ Nonempty (GpdNatIso Q P) := by
  intro C D dO dI P
  refine ⟨TP P (fun f => (FP dO dI P f).1) (fun f => (FP dO dI P f).2), ?_, ⟨TPiso _ _ _⟩⟩
  intro x
  have key : ∀ s : Σ F : D.Hom (P.obj x) (P.obj x), D.Hom2 F (P.map (C.id x)),
      s = ⟨D.id _, P.unitIso x⟩ → ∃ h : s.1 = D.id (P.obj x),
        castHom2 D rfl h (D.vcomp (D.inv2 s.2) (P.unitIso x)) = D.id2 (D.id (P.obj x)) := by
    rintro s rfl
    exact ⟨rfl, D.vcomp_inv _⟩
  exact key _ (FP_id dO dI P x)

end P3

/-! Part 2: nerves. -/

abbrev Arr (D : SmallCat) : Type := Σ a : D.Obj, Σ b : D.Obj, D.Hom a b

def Ed {D : SmallCat} {m : Nat} (τ : NerveSimplex D m) (u v : Fin (m + 1)) (h : u.val ≤ v.val) :
    Arr D := ⟨τ.vtx u, τ.vtx v, τ.edge u v h⟩

theorem nerve_ext {D : SmallCat} {m : Nat} (τ τ' : NerveSimplex D m)
    (h : ∀ u v huv, Ed τ u v huv = Ed τ' u v huv) : τ = τ' := by
  obtain ⟨v1, e1, _, _⟩ := τ
  obtain ⟨v2, e2, _, _⟩ := τ'
  have hv : v1 = v2 := funext fun u => congrArg Sigma.fst (h u u (le_refl _))
  subst hv
  have he : e1 = e2 := by
    funext u v huv
    have := h u v huv
    simp only [Ed, Sigma.mk.inj_iff, heq_eq_eq, true_and] at this
    exact this
  subst he; rfl

theorem Ed_diag {D : SmallCat} {m : Nat} (τ : NerveSimplex D m) (a b : Fin (m + 1)) (hab : a = b)
    (h : a.val ≤ b.val) : Ed τ a b h = ⟨τ.vtx a, τ.vtx a, D.id _⟩ := by
  subst hab
  simp only [Ed, τ.edge_id]

theorem act_congr {C : SmallCat} {m n : Nat} (α β : MonoMap m n) (h : ∀ i, α.toFun i = β.toFun i)
    (σ : NerveSimplex C n) : (nerve C).act α σ = (nerve C).act β σ := by
  obtain ⟨f, _⟩ := α
  obtain ⟨g, _⟩ := β
  have : f = g := funext h
  subst this; rfl

def ι1 {n : Nat} (u v : Fin (n + 1)) (h : u.val < v.val) : MonoInj 1 n where
  toMono :=
    { toFun := fun i => if i.val = 0 then u else v
      mono := by
        intro i j hij
        split_ifs <;> omega }
  strictMono := by
    intro i j hij
    show (if i.val = 0 then u else v).val < (if j.val = 0 then u else v).val
    split_ifs <;> omega

def ι0 {n : Nat} (u : Fin (n + 1)) : MonoInj 0 n where
  toMono := ⟨fun _ => u, fun _ _ _ => le_refl _⟩
  strictMono := by intro i j hij; omega

theorem Ed_F {C D : SmallCat} (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D)))
    {n : Nat} (σ : NerveSimplex C n) (u v : Fin (n + 1)) (h : u.val < v.val) :
    Ed (F.map n σ) u v (le_of_lt h) =
      Ed (F.map 1 ((nerve C).act (ι1 u v h).toMono σ)) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) := by
  rw [show F.map 1 ((nerve C).act (ι1 u v h).toMono σ) = (nerve D).act (ι1 u v h).toMono (F.map n σ)
    from F.natural _ σ]
  rfl

theorem vtx_F {C D : SmallCat} (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D)))
    {n : Nat} (σ : NerveSimplex C n) (u : Fin (n + 1)) :
    (F.map n σ).vtx u = (F.map 0 ((nerve C).act (ι0 u).toMono σ)).vtx ⟨0, by omega⟩ := by
  rw [show F.map 0 ((nerve C).act (ι0 u).toMono σ) = (nerve D).act (ι0 u).toMono (F.map n σ)
    from F.natural _ σ]
  rfl

theorem idem_id (D : SmallCat) (a : D.Obj) (e g : D.Hom a a) (hc : D.comp e e = e)
    (hg : D.comp g e = D.id a) : e = D.id a := by
  calc e = D.comp (D.comp g e) e := by rw [hg, D.id_comp]
    _ = D.comp g (D.comp e e) := by rw [D.comp_assoc]
    _ = D.id a := by rw [hc, hg]

theorem idem_arr (D : SmallCat) (a0 a1 a2 : D.Obj) (e01 : D.Hom a0 a1) (e12 : D.Hom a1 a2)
    (e02 : D.Hom a0 a2) (hc : D.comp e12 e01 = e02) (A : Arr D)
    (h1 : (⟨a0, a1, e01⟩ : Arr D) = A) (h2 : (⟨a1, a2, e12⟩ : Arr D) = A)
    (h3 : (⟨a0, a2, e02⟩ : Arr D) = A) (hiso : IsCatIso D A.2.2) :
    A = ⟨a0, a0, D.id a0⟩ := by
  subst h1
  obtain ⟨rfl, h2'⟩ := Sigma.mk.inj h2
  obtain ⟨rfl, h2''⟩ := Sigma.mk.inj (eq_of_heq h2')
  obtain rfl := eq_of_heq h2''
  obtain ⟨_, h3'⟩ := Sigma.mk.inj h3
  obtain ⟨_, h3''⟩ := Sigma.mk.inj (eq_of_heq h3')
  obtain rfl := eq_of_heq h3''
  obtain ⟨g, hg1, _⟩ := hiso
  have := idem_id D _ _ g hc hg1
  rw [this]

def c2 : MonoMap 2 0 := ⟨fun _ => ⟨0, by omega⟩, fun _ _ _ => le_refl _⟩

theorem vertex_id {C : SmallCat} (x : NerveSimplex C 0) (α : MonoMap 0 0) :
    (nerve C).act α x = x := by
  rw [act_congr α (monoId 0) (fun i => Fin.ext (by
    have := (α.toFun i).isLt; have := i.isLt; show (α.toFun i).val = i.val; omega))]
  exact (nerve C).act_id 0 x

theorem wu {C D : SmallCat} (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D)))
    (x : NerveSimplex C 0)
    (hiso : IsCatIso D ((F.map 1 (degenEdge (nerve C) x)).edge ⟨0, by omega⟩ ⟨1, by omega⟩
      (Nat.zero_le 1))) :
    Ed (F.map 1 (degenEdge (nerve C) x)) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) =
      ⟨(F.map 0 x).vtx ⟨0, by omega⟩, (F.map 0 x).vtx ⟨0, by omega⟩, D.id _⟩ := by
  let ss : NerveSimplex C 2 := (nerve C).act c2 x
  let τ := F.map 2 ss
  have hface : ∀ j : Fin 3, (nerve D).act (cofaceInj (n := 1) j).toMono τ =
      F.map 1 (degenEdge (nerve C) x) := fun j => (F.natural (cofaceInj j) ss).symm
  have h1 : Ed τ ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) =
      Ed (F.map 1 (degenEdge (nerve C) x)) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) :=
    congrArg (fun s => Ed s ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (hface ⟨2, by omega⟩)
  have h2 : Ed τ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) =
      Ed (F.map 1 (degenEdge (nerve C) x)) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) :=
    congrArg (fun s => Ed s ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (hface ⟨0, by omega⟩)
  have h3 : Ed τ ⟨0, by omega⟩ ⟨2, by omega⟩ (by simp) =
      Ed (F.map 1 (degenEdge (nerve C) x)) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) :=
    congrArg (fun s => Ed s ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) (hface ⟨1, by omega⟩)
  have key := idem_arr D _ _ _ _ _ _ (τ.edge_comp ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    (by simp) (by simp)) _ h1 h2 h3 hiso
  have hv : τ.vtx ⟨0, by omega⟩ = (F.map 0 x).vtx ⟨0, by omega⟩ :=
    (vtx_F F ss ⟨0, by omega⟩).trans (congrArg (fun s => (F.map 0 s).vtx ⟨0, by omega⟩)
      (vertex_id x (monoComp c2 (ι0 (n := 2) ⟨0, by omega⟩).toMono)))
  rw [key, hv]

theorem ext_nat {C D : SmallCat} (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D)))
    (hF : IsWeaklyUnitalNerveMap C D F) {m n : Nat} (α : MonoMap m n) (σ : NerveSimplex C n) :
    F.map m ((nerve C).act α σ) = (nerve D).act α (F.map n σ) := by
  apply nerve_ext
  intro u v huv
  have hvtx : ∀ w : Fin (m + 1),
      (F.map m ((nerve C).act α σ)).vtx w = (F.map n σ).vtx (α.toFun w) := fun w =>
    (vtx_F F ((nerve C).act α σ) w).trans (vtx_F F σ (α.toFun w)).symm
  rcases Nat.lt_or_eq_of_le huv with hlt | heq
  · rcases Nat.lt_or_eq_of_le (α.mono u v huv) with hlt2 | heq2
    · calc Ed (F.map m ((nerve C).act α σ)) u v huv
          = Ed (F.map 1 ((nerve C).act (ι1 u v hlt).toMono ((nerve C).act α σ)))
              ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) := Ed_F F _ u v hlt
        _ = Ed (F.map 1 ((nerve C).act (ι1 (α.toFun u) (α.toFun v) hlt2).toMono σ))
              ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) :=
            congrArg (fun s => Ed (F.map 1 s) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1))
              (act_congr (monoComp α (ι1 u v hlt).toMono) (ι1 (α.toFun u) (α.toFun v) hlt2).toMono
                (fun i => by
                  show α.toFun (if i.val = 0 then u else v) =
                    (if i.val = 0 then α.toFun u else α.toFun v)
                  split_ifs <;> rfl) σ)
        _ = Ed (F.map n σ) (α.toFun u) (α.toFun v) (le_of_lt hlt2) := (Ed_F F σ _ _ hlt2).symm
        _ = Ed ((nerve D).act α (F.map n σ)) u v huv := rfl
    · have hd : (nerve C).act (monoComp α (ι1 u v hlt).toMono) σ =
          (nerve C).act (monoComp (ι0 (α.toFun u)).toMono codegen0) σ := by
        apply act_congr
        intro i
        show α.toFun (if i.val = 0 then u else v) = α.toFun u
        split_ifs
        · rfl
        · exact (Fin.ext heq2).symm
      calc Ed (F.map m ((nerve C).act α σ)) u v huv
          = Ed (F.map 1 ((nerve C).act (ι1 u v hlt).toMono ((nerve C).act α σ)))
              ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) := Ed_F F _ u v hlt
        _ = Ed (F.map 1 (degenEdge (nerve C) ((nerve C).act (ι0 (α.toFun u)).toMono σ)))
              ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1) :=
            congrArg (fun s => Ed (F.map 1 s) ⟨0, by omega⟩ ⟨1, by omega⟩ (Nat.zero_le 1)) hd
        _ = ⟨(F.map 0 ((nerve C).act (ι0 (α.toFun u)).toMono σ)).vtx ⟨0, by omega⟩,
              (F.map 0 ((nerve C).act (ι0 (α.toFun u)).toMono σ)).vtx ⟨0, by omega⟩, D.id _⟩ :=
            wu F _ (hF _)
        _ = ⟨(F.map n σ).vtx (α.toFun u), (F.map n σ).vtx (α.toFun u), D.id _⟩ :=
            congrArg (fun c => (⟨c, c, D.id c⟩ : Arr D)) (vtx_F F σ (α.toFun u)).symm
        _ = Ed (F.map n σ) (α.toFun u) (α.toFun v) (α.mono u v huv) :=
            (Ed_diag _ _ _ (Fin.ext heq2) _).symm
        _ = Ed ((nerve D).act α (F.map n σ)) u v huv := rfl
  · have huv' : u = v := Fin.ext heq
    subst huv'
    calc Ed (F.map m ((nerve C).act α σ)) u u huv
        = ⟨(F.map m ((nerve C).act α σ)).vtx u, (F.map m ((nerve C).act α σ)).vtx u, D.id _⟩ :=
          Ed_diag _ _ _ rfl _
      _ = ⟨(F.map n σ).vtx (α.toFun u), (F.map n σ).vtx (α.toFun u), D.id _⟩ :=
          congrArg (fun c => (⟨c, c, D.id c⟩ : Arr D)) (hvtx u)
      _ = Ed ((nerve D).act α (F.map n σ)) u u huv := (Ed_diag _ _ _ rfl _).symm

theorem part2b : ∀ (C D : SmallCat) (F : SemiSimpMap (forgetDeg (nerve C)) (forgetDeg (nerve D))),
      IsWeaklyUnitalNerveMap C D F →
      ∃ G : SimpMap (nerve C) (nerve D),
        forgetDegMap G = F ∧
        ∀ G' : SimpMap (nerve C) (nerve D), forgetDegMap G' = F → G' = G := by
  intro C D F hF
  refine ⟨⟨F.map, fun α σ => ext_nat F hF α σ⟩, rfl, fun G' hG' => ?_⟩
  apply simpMap_ext
  intro n x
  exact congrArg (fun H => H.map n x) hG'

/-! Part 2a: unique inner horn fillers. -/

theorem coface_val {m : Nat} (j : Fin (m + 2)) (x : Fin (m + 1)) :
    ((cofaceInj j).toMono.toFun x).val = if x.val < j.val then x.val else x.val + 1 := by
  simp only [cofaceInj]; split_ifs <;> rfl

def pre {m : Nat} (j a : Fin (m + 2)) : Fin (m + 1) :=
  ⟨if a.val < j.val then a.val else a.val - 1, by split_ifs <;> omega⟩

theorem pre_val {m : Nat} (j a : Fin (m + 2)) :
    (pre j a).val = if a.val < j.val then a.val else a.val - 1 := rfl

theorem pre_mono {m : Nat} (j a b : Fin (m + 2)) (h : a.val ≤ b.val) :
    (pre j a).val ≤ (pre j b).val := by
  rw [pre_val, pre_val]; split_ifs <;> omega

theorem Ed_congr {D : SmallCat} {m : Nat} (τ : NerveSimplex D m) {a1 a2 b1 b2 : Fin (m + 1)}
    (ha : a1 = a2) (hb : b1 = b2) (h1 : a1.val ≤ b1.val) (h2 : a2.val ≤ b2.val) :
    Ed τ a1 b1 h1 = Ed τ a2 b2 h2 := by
  subst ha; subst hb; rfl

open Classical in
noncomputable def acomp {D : SmallCat} (g f : Arr D) : Arr D :=
  if h : f.2.1 = g.1 then ⟨f.1, g.2.1, D.comp g.2.2 (h ▸ f.2.2)⟩ else f

theorem acomp_mk {D : SmallCat} (a b c : D.Obj) (f : D.Hom a b) (g : D.Hom b c) :
    acomp (⟨b, c, g⟩ : Arr D) ⟨a, b, f⟩ = ⟨a, c, D.comp g f⟩ := by
  unfold acomp; rw [dif_pos rfl]

theorem Ed_comp {D : SmallCat} {m : Nat} (τ : NerveSimplex D m) (a b c : Fin (m + 1))
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    Ed τ a c (Nat.le_trans hab hbc) = acomp (Ed τ b c hbc) (Ed τ a b hab) := by
  simp only [Ed]
  rw [acomp_mk, τ.edge_comp]

theorem acomp_assoc {D : SmallCat} (A B E : Arr D) (h1 : A.2.1 = B.1) (h2 : B.2.1 = E.1) :
    acomp E (acomp B A) = acomp (acomp E B) A := by
  obtain ⟨a, b, f⟩ := A
  obtain ⟨b', c, g⟩ := B
  obtain ⟨c', d, e⟩ := E
  simp only at h1 h2
  subst h1; subst h2
  rw [acomp_mk, acomp_mk, acomp_mk, acomp_mk, D.comp_assoc]

theorem acomp_idL {D : SmallCat} (A : Arr D) (s : D.Obj) (h : A.2.1 = s) :
    acomp ⟨s, s, D.id s⟩ A = A := by
  obtain ⟨a, b, f⟩ := A
  simp only at h
  subst h
  rw [acomp_mk, D.id_comp]

theorem acomp_idR {D : SmallCat} (A : Arr D) (s : D.Obj) (h : A.1 = s) :
    acomp A ⟨s, s, D.id s⟩ = A := by
  obtain ⟨a, b, f⟩ := A
  simp only at h
  subst h
  rw [acomp_mk, D.comp_id]

theorem acomp_fst {D : SmallCat} (A B : Arr D) (h : A.2.1 = B.1) : (acomp B A).1 = A.1 := by
  obtain ⟨a, b, f⟩ := A
  obtain ⟨b', c, g⟩ := B
  simp only at h
  subst h
  rw [acomp_mk]

theorem acomp_snd {D : SmallCat} (A B : Arr D) (h : A.2.1 = B.1) : (acomp B A).2.1 = B.2.1 := by
  obtain ⟨a, b, f⟩ := A
  obtain ⟨b', c, g⟩ := B
  simp only at h
  subst h
  rw [acomp_mk]

def arrHom {D : SmallCat} (A : Arr D) (s t : D.Obj) (h1 : A.1 = s) (h2 : A.2.1 = t) : D.Hom s t :=
  h2 ▸ h1 ▸ A.2.2

theorem arrHom_mk {D : SmallCat} (A : Arr D) (s t : D.Obj) (h1 : A.1 = s) (h2 : A.2.1 = t) :
    (⟨s, t, arrHom A s t h1 h2⟩ : Arr D) = A := by
  obtain ⟨a, b, f⟩ := A
  simp only at h1 h2
  subst h1; subst h2; rfl

theorem arrHom_congr {D : SmallCat} (A A' : Arr D) (s t : D.Obj) (h1 : A.1 = s) (h2 : A.2.1 = t)
    (h1' : A'.1 = s) (h2' : A'.2.1 = t) (h : A = A') : arrHom A s t h1 h2 = arrHom A' s t h1' h2' := by
  subst h; rfl

theorem arrHom_id {D : SmallCat} (A : Arr D) (s : D.Obj) (h1 : A.1 = s) (h2 : A.2.1 = s)
    (h : A = ⟨s, s, D.id s⟩) : arrHom A s s h1 h2 = D.id s := by
  subst h; rfl

theorem arrHom_comp {D : SmallCat} (A B : Arr D) (s t u : D.Obj) (h1 : A.1 = s) (h2 : A.2.1 = t)
    (h3 : B.1 = t) (h4 : B.2.1 = u) (h5 : (acomp B A).1 = s) (h6 : (acomp B A).2.1 = u) :
    D.comp (arrHom B t u h3 h4) (arrHom A s t h1 h2) = arrHom (acomp B A) s u h5 h6 := by
  obtain ⟨a, b, f⟩ := A
  obtain ⟨b', c, g⟩ := B
  simp only at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4
  revert h5 h6
  rw [acomp_mk]
  intro h5 h6
  rfl

def HC {C : SmallCat} {n : Nat} {k : Fin (n + 3)}
    (horn : (j : Fin (n + 3)) → j ≠ k → NerveSimplex C (n + 1)) : Prop :=
  ∀ (i j : Fin (n + 3)) (hi : i ≠ k) (hj : j ≠ k) (hij : i.val < j.val),
    (nerve C).act (cofaceInj ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩).toMono
        (horn j hj) =
      (nerve C).act (cofaceInj ⟨j.val - 1, by omega⟩).toMono (horn i hi)

structure HD (C : SmallCat) (n : Nat) where
  k : Fin (n + 3)
  hk1 : 0 < k.val
  hk2 : k.val < n + 2
  horn : (j : Fin (n + 3)) → j ≠ k → NerveSimplex C (n + 1)
  hc : HC horn

section HDsec
variable {C : SmallCat} {n : Nat} (H : HD C n)

def G (j : Fin (n + 3)) (hj : j ≠ H.k) (a b : Fin (n + 3)) (h : a.val ≤ b.val) : Arr C :=
  Ed (H.horn j hj) (pre j a) (pre j b) (pre_mono j a b h)

theorem Gc_lt (i j : Fin (n + 3)) (hi : i ≠ H.k) (hj : j ≠ H.k) (hij : i.val < j.val)
    (a b : Fin (n + 3)) (h : a.val ≤ b.val) (hai : a.val ≠ i.val) (hbi : b.val ≠ i.val)
    (haj : a.val ≠ j.val) (hbj : b.val ≠ j.val) : G H j hj a b h = G H i hi a b h := by
  let f : Fin (n + 3) → Fin (n + 1) := fun c =>
    ⟨if c.val < i.val then c.val else if c.val < j.val then c.val - 1 else c.val - 2, by
      have := c.isLt; have := j.isLt; split_ifs <;> omega⟩
  have hf : ∀ c : Fin (n + 3), (f c).val = if c.val < i.val then c.val else
      if c.val < j.val then c.val - 1 else c.val - 2 := fun _ => rfl
  have hle : (f a).val ≤ (f b).val := by rw [hf, hf]; split_ifs <;> omega
  have hcc := congrArg (fun s => Ed s (f a) (f b) hle) (H.hc i j hi hj hij)
  calc G H j hj a b h
      = Ed (H.horn j hj)
          ((cofaceInj ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩).toMono.toFun (f a))
          ((cofaceInj ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩).toMono.toFun (f b))
          ((cofaceInj _).toMono.mono _ _ hle) := by
        apply Ed_congr
        · apply Fin.ext; rw [coface_val, pre_val, hf]; simp only; split_ifs <;> omega
        · apply Fin.ext; rw [coface_val, pre_val, hf]; simp only; split_ifs <;> omega
    _ = Ed (H.horn i hi)
          ((cofaceInj (⟨j.val - 1, by omega⟩ : Fin (n + 2))).toMono.toFun (f a))
          ((cofaceInj (⟨j.val - 1, by omega⟩ : Fin (n + 2))).toMono.toFun (f b))
          ((cofaceInj _).toMono.mono _ _ hle) := hcc
    _ = G H i hi a b h := by
        apply Ed_congr
        · apply Fin.ext; rw [coface_val, pre_val, hf]; simp only; split_ifs <;> omega
        · apply Fin.ext; rw [coface_val, pre_val, hf]; simp only; split_ifs <;> omega

theorem Gc (i j : Fin (n + 3)) (hi : i ≠ H.k) (hj : j ≠ H.k)
    (a b : Fin (n + 3)) (h : a.val ≤ b.val) (hai : a.val ≠ i.val) (hbi : b.val ≠ i.val)
    (haj : a.val ≠ j.val) (hbj : b.val ≠ j.val) : G H j hj a b h = G H i hi a b h := by
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hij
  · exact Gc_lt H i j hi hj hij a b h hai hbi haj hbj
  · have : i = j := Fin.ext hij
    subst this; rfl
  · exact (Gc_lt H j i hj hi hij a b h haj hbj hai hbi).symm

def jv (a : Fin (n + 3)) : Fin (n + 3) := if a.val = 0 then ⟨n + 2, by omega⟩ else ⟨0, by omega⟩

theorem jv_val (a : Fin (n + 3)) : (jv a).val = if a.val = 0 then n + 2 else 0 := by
  unfold jv; split_ifs <;> rfl

theorem jv_k (a : Fin (n + 3)) : jv a ≠ H.k := by
  intro h
  have h1 := congrArg Fin.val h
  rw [jv_val] at h1
  have := H.hk1; have := H.hk2
  split_ifs at h1 <;> omega

theorem jv_ne (a : Fin (n + 3)) : a.val ≠ (jv a).val := by
  rw [jv_val]; split_ifs <;> omega

def xv (a : Fin (n + 3)) : C.Obj := (G H (jv a) (jv_k H a) a a (le_refl _)).1

theorem xv_eq (j : Fin (n + 3)) (hj : j ≠ H.k) (a : Fin (n + 3)) (haj : a.val ≠ j.val) :
    (G H j hj a a (le_refl _)).1 = xv H a :=
  congrArg Sigma.fst (Gc H (jv a) j (jv_k H a) hj a a _ (jv_ne a) (jv_ne a) haj haj)

def jsp (i : Nat) : Fin (n + 3) :=
  if i = 0 then (if h : H.k.val = 2 then ⟨3, by have := H.hk2; omega⟩ else ⟨2, by omega⟩)
  else ⟨0, by omega⟩

theorem jsp_val (i : Nat) : (jsp H i).val = if i = 0 then (if H.k.val = 2 then 3 else 2) else 0 := by
  unfold jsp; split_ifs <;> rfl

theorem jsp_k (i : Nat) : jsp H i ≠ H.k := by
  intro h
  have h1 := congrArg Fin.val h
  rw [jsp_val] at h1
  have := H.hk1
  split_ifs at h1 <;> omega

theorem jsp_ne (i : Nat) : i ≠ (jsp H i).val ∧ i + 1 ≠ (jsp H i).val := by
  rw [jsp_val]; split_ifs <;> omega

def sp (i : Nat) (hi : i < n + 2) : Arr C :=
  G H (jsp H i) (jsp_k H i) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp)

def xN (a : Nat) : C.Obj := xv H ⟨min a (n + 2), by omega⟩

theorem xN_fin (a : Fin (n + 3)) : xN H a.val = xv H a := by
  unfold xN
  congr 1
  apply Fin.ext
  have := a.isLt
  simp only
  omega

def idA (a : Nat) : Arr C := ⟨xN H a, xN H a, C.id _⟩

def spN (b : Nat) : Arr C := if h : b < n + 2 then sp H b h else idA H 0

theorem spN_eq (b : Nat) (h : b < n + 2) : spN H b = sp H b h := dif_pos h

theorem sp_fst (b : Nat) (h : b < n + 2) : (sp H b h).1 = xN H b :=
  (xv_eq H _ (jsp_k H b) ⟨b, by omega⟩ (jsp_ne H b).1).trans (xN_fin H ⟨b, by omega⟩).symm

theorem sp_snd (b : Nat) (h : b < n + 2) : (sp H b h).2.1 = xN H (b + 1) :=
  (xv_eq H _ (jsp_k H b) ⟨b + 1, by omega⟩ (jsp_ne H b).2).trans (xN_fin H ⟨b + 1, by omega⟩).symm

noncomputable def ch (a : Nat) : Nat → Arr C
  | 0 => idA H a
  | b + 1 => if b + 1 ≤ a then idA H a else acomp (spN H b) (ch a b)

theorem ch_self (a : Nat) : ch H a a = idA H a := by
  cases a with
  | zero => rfl
  | succ a => simp only [ch]; rw [if_pos (le_refl _)]

theorem ch_succ (a b : Nat) (hab : a ≤ b) : ch H a (b + 1) = acomp (spN H b) (ch H a b) := by
  simp only [ch]; rw [if_neg (by omega)]

theorem ch_ends (a b : Nat) (hab : a ≤ b) (hb : b ≤ n + 2) :
    (ch H a b).1 = xN H a ∧ (ch H a b).2.1 = xN H b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact ⟨rfl, rfl⟩
  | succ b ih =>
    by_cases h : a ≤ b
    · obtain ⟨ih1, ih2⟩ := ih h (by omega)
      rw [ch_succ H a b h, spN_eq H b (by omega)]
      have hc : (ch H a b).2.1 = (sp H b (by omega)).1 := by rw [ih2, sp_fst]
      exact ⟨(acomp_fst _ _ hc).trans ih1, (acomp_snd _ _ hc).trans (sp_snd H b _)⟩
    · obtain rfl : a = b + 1 := by omega
      rw [ch_self]
      exact ⟨rfl, rfl⟩

theorem ch_trans (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ n + 2) :
    ch H a c = acomp (ch H b c) (ch H a b) := by
  induction c with
  | zero =>
    obtain rfl : b = 0 := by omega
    obtain rfl : a = 0 := by omega
    rw [ch_self]
    exact (acomp_idL _ _ rfl).symm
  | succ c ih =>
    by_cases h : b ≤ c
    · rw [ch_succ H a c (by omega), ch_succ H b c h, ih h (by omega), spN_eq H c (by omega)]
      apply acomp_assoc
      · rw [(ch_ends H a b hab (by omega)).2, (ch_ends H b c h (by omega)).1]
      · rw [(ch_ends H b c h (by omega)).2, sp_fst]
    · obtain rfl : b = c + 1 := by omega
      rw [ch_self]
      exact (acomp_idL _ _ (ch_ends H a (c + 1) hab hc).2).symm

noncomputable def tau : NerveSimplex C (n + 2) where
  vtx a := xN H a.val
  edge a b h := arrHom (ch H a.val b.val) _ _ (ch_ends H _ _ h (by omega)).1
    (ch_ends H _ _ h (by omega)).2
  edge_id a := arrHom_id _ _ _ _ (ch_self H a.val)
  edge_comp a b c hab hbc := by
    have e := ch_trans H a.val b.val c.val hab hbc (by omega)
    rw [arrHom_congr _ _ _ _ _ _ (by rw [← e]; exact (ch_ends H _ _ (by omega) (by omega)).1)
      (by rw [← e]; exact (ch_ends H _ _ (by omega) (by omega)).2) e]
    exact arrHom_comp _ _ _ _ _ _ _ _ _ _ _

theorem Ed_tau (a b : Fin (n + 3)) (h : a.val ≤ b.val) : Ed (tau H) a b h = ch H a.val b.val :=
  arrHom_mk _ _ _ _ _

theorem step (j' : Fin (n + 3)) (hj' : j' ≠ H.k) (a w b : Fin (n + 3)) (haw : a.val ≤ w.val)
    (hwb : w.val ≤ b.val) (h1 : ch H a.val w.val = G H j' hj' a w haw)
    (h2 : ch H w.val b.val = G H j' hj' w b hwb) :
    ch H a.val b.val = G H j' hj' a b (Nat.le_trans haw hwb) := by
  rw [ch_trans H a.val w.val b.val haw hwb (by omega), h1, h2]
  exact (Ed_comp _ _ _ _ (pre_mono j' a w haw) (pre_mono j' w b hwb)).symm

theorem claim : ∀ d : Nat, ∀ (j : Fin (n + 3)) (hj : j ≠ H.k) (a b : Fin (n + 3)),
    b.val - a.val = d → ∀ h : a.val ≤ b.val, a.val ≠ j.val → b.val ≠ j.val →
      ch H a.val b.val = G H j hj a b h := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro j hj a b hd h haj hbj
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hlt) with hlt2 | heq2
    · -- b ≥ a + 2
      by_cases hja : j.val = a.val + 1
      · by_cases hb3 : a.val + 3 ≤ b.val
        · let w : Fin (n + 3) := ⟨a.val + 2, by omega⟩
          exact step H j hj a w b (by simp [w]) (by simp [w]; omega)
            (ih (w.val - a.val) (by simp [w]; omega) j hj a w rfl _ haj (by simp [w]; omega))
            (ih (b.val - w.val) (by simp [w]; omega) j hj w b rfl _ (by simp [w]; omega) hbj)
        · obtain ⟨j2, hj2k, hj2a, hj2b, hj2c⟩ : ∃ j2 : Fin (n + 3), j2 ≠ H.k ∧ j2.val ≠ a.val ∧
              j2.val ≠ a.val + 1 ∧ j2.val ≠ a.val + 2 := by
            have := H.hk1; have := H.hk2
            have hjk : j.val ≠ H.k.val := fun e => hj (Fin.ext e)
            by_cases ha1 : 1 ≤ a.val
            · exact ⟨⟨0, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega,
                by simp; omega, by simp, by simp⟩
            · by_cases hk3 : H.k.val = 3
              · exact ⟨⟨4, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega,
                  by simp; omega, by simp; omega, by simp; omega⟩
              · exact ⟨⟨3, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega,
                  by simp; omega, by simp; omega, by simp; omega⟩
          let w : Fin (n + 3) := ⟨a.val + 1, by omega⟩
          have e1 := step H j2 hj2k a w b (by simp [w]) (by simp [w]; omega)
            (ih (w.val - a.val) (by simp [w]; omega) j2 hj2k a w rfl _ (Ne.symm hj2a)
              (by simp [w]; omega))
            (ih (b.val - w.val) (by simp [w]; omega) j2 hj2k w b rfl _ (by simp [w]; omega)
              (by omega))
          rw [e1]
          exact Gc H j j2 hj hj2k a b _ haj hbj (Ne.symm hj2a) (by omega)
      · let w : Fin (n + 3) := ⟨a.val + 1, by omega⟩
        exact step H j hj a w b (by simp [w]) (by simp [w]; omega)
          (ih (w.val - a.val) (by simp [w]; omega) j hj a w rfl _ haj (by simp [w]; omega))
          (ih (b.val - w.val) (by simp [w]; omega) j hj w b rfl _ (by simp [w]; omega) hbj)
    · -- b = a + 1
      have hb1 : b.val = a.val + 1 := heq2.symm
      have ha2 : a.val < n + 2 := by omega
      rw [hb1, ch_succ H a.val a.val (le_refl _), ch_self, spN_eq H a.val ha2]
      rw [show idA H a.val = ⟨xN H a.val, xN H a.val, C.id _⟩ from rfl,
        acomp_idR _ _ (sp_fst H a.val _)]
      have hsp : sp H a.val ha2 = G H (jsp H a.val) (jsp_k H a.val) a b h := by
        unfold sp G
        apply Ed_congr
        · rfl
        · congr 1; exact Fin.ext hb1.symm
      rw [hsp]
      exact Gc H j (jsp H a.val) hj (jsp_k H a.val) a b h haj hbj (jsp_ne H a.val).1
        (by rw [hb1]; exact (jsp_ne H a.val).2)
  · obtain rfl : b = a := Fin.ext heq.symm
    rw [ch_self]
    unfold idA G
    rw [Ed_diag _ _ _ rfl]
    have hv : xN H b.val = (H.horn j hj).vtx (pre j b) :=
      (xN_fin H b).trans (xv_eq H j hj b haj).symm
    rw [hv]

theorem pre_coface (j : Fin (n + 3)) (x : Fin (n + 2)) :
    pre j ((cofaceInj j).toMono.toFun x) = x := by
  apply Fin.ext
  rw [pre_val, coface_val]
  split_ifs <;> omega

theorem coface_pre (j a : Fin (n + 3)) (h : a.val ≠ j.val) :
    (cofaceInj j).toMono.toFun (pre j a) = a := by
  apply Fin.ext
  rw [coface_val, pre_val]
  split_ifs <;> omega

theorem coface_ne (j : Fin (n + 3)) (x : Fin (n + 2)) :
    ((cofaceInj j).toMono.toFun x).val ≠ j.val := by
  rw [coface_val]; split_ifs <;> omega

theorem tau_faces (j : Fin (n + 3)) (hj : j ≠ H.k) :
    (nerve C).act (cofaceInj j).toMono (tau H) = H.horn j hj := by
  apply nerve_ext
  intro a b h
  show Ed (tau H) ((cofaceInj j).toMono.toFun a) ((cofaceInj j).toMono.toFun b)
    ((cofaceInj j).toMono.mono a b h) = _
  rw [Ed_tau, claim H _ j hj _ _ rfl ((cofaceInj j).toMono.mono a b h) (coface_ne j a) (coface_ne j b)]
  exact Ed_congr _ (pre_coface j a) (pre_coface j b) _ _

theorem uniq_claim (τ' : NerveSimplex C (n + 2))
    (hτ : ∀ (j : Fin (n + 3)) (hj : j ≠ H.k), (nerve C).act (cofaceInj j).toMono τ' = H.horn j hj) :
    ∀ d : Nat, ∀ a b : Fin (n + 3), b.val - a.val = d → ∀ h : a.val ≤ b.val,
      Ed τ' a b h = ch H a.val b.val := by
  intro d
  induction d with
  | zero =>
    intro a b hd h
    obtain rfl : b = a := Fin.ext (by omega)
    rw [Ed_diag _ _ _ rfl, ch_self]
    unfold idA
    have hv : τ'.vtx b = xN H b.val := by
      rw [xN_fin, ← xv_eq H (jv b) (jv_k H b) b (jv_ne b)]
      show τ'.vtx b = (H.horn (jv b) (jv_k H b)).vtx (pre (jv b) b)
      rw [← hτ (jv b) (jv_k H b)]
      show τ'.vtx b = τ'.vtx ((cofaceInj (jv b)).toMono.toFun (pre (jv b) b))
      rw [coface_pre _ _ (jv_ne b)]
    rw [hv]
  | succ d ih =>
    intro a b hd h
    let c : Fin (n + 3) := ⟨b.val - 1, by omega⟩
    have hac : a.val ≤ c.val := by simp [c]; omega
    have hcb : c.val ≤ b.val := by simp [c]
    rw [Ed_comp τ' a c b hac hcb, ih a c (by simp [c]; omega) hac]
    obtain ⟨hb1, hb2⟩ : c.val + 1 = b.val ∧ c.val < n + 2 := by simp [c]; omega
    have hsp : Ed τ' c b hcb = sp H c.val hb2 := by
      have e1 := jsp_ne H c.val
      calc Ed τ' c b hcb
          = Ed τ' ((cofaceInj (jsp H c.val)).toMono.toFun (pre (jsp H c.val) c))
              ((cofaceInj (jsp H c.val)).toMono.toFun (pre (jsp H c.val) b)) (by
                rw [coface_pre _ _ e1.1, coface_pre _ _ (by rw [← hb1]; exact e1.2)]; exact hcb) :=
            Ed_congr _ (coface_pre _ _ e1.1).symm (coface_pre _ _ (by rw [← hb1]; exact e1.2)).symm _ _
        _ = Ed ((nerve C).act (cofaceInj (jsp H c.val)).toMono τ') (pre (jsp H c.val) c)
              (pre (jsp H c.val) b) (pre_mono _ _ _ hcb) := rfl
        _ = Ed (H.horn (jsp H c.val) (jsp_k H c.val)) (pre (jsp H c.val) c)
              (pre (jsp H c.val) b) (pre_mono _ _ _ hcb) := by rw [hτ]
        _ = sp H c.val hb2 := by
            unfold sp G
            apply Ed_congr
            · rfl
            · congr 1; exact Fin.ext hb1.symm
    rw [hsp, ← spN_eq H c.val hb2]
    have : b.val = c.val + 1 := hb1.symm
    rw [this, ch_succ H a.val c.val hac]

end HDsec

theorem part2a : ∀ C : SmallCat, HasUniqueInnerHornFillers (nerve C) := by
  intro C n k hk1 hk2 horn hc
  let H : HD C n := ⟨k, hk1, hk2, horn, hc⟩
  refine ⟨tau H, fun j hj => tau_faces H j hj, fun τ' hτ' => ?_⟩
  apply nerve_ext
  intro a b h
  rw [Ed_tau]
  exact uniq_claim H τ' hτ' _ a b rfl h

end X249W2A

open X249W2A in
theorem OMA.solution : type_of% @OMA.S_mo_479716.main :=
  ⟨part1a, part1b, part2a, part2b, part3, part4a, part4b⟩
