import OMAStatements.S_mo_320756
import Mathlib

namespace OMA.Mo320756Aux
open CategoryTheory CategoryTheory.Limits

def Tf : Type ⥤ Type where
  obj X := Bool × X
  map f := TypeCat.ofHom (Prod.map id f)

def T : Monad Type where
  toFunctor := Tf
  η := { app := fun X => TypeCat.ofHom fun x => (false, x) }
  μ := { app := fun X => TypeCat.ofHom fun (p : Bool × Bool × X) => (xor p.1 p.2.1, p.2.2) }
  left_unit := by intro X; ext ⟨a, x⟩ <;> simp [Tf]
  right_unit := by intro X; ext ⟨a, x⟩ <;> simp [Tf]
  assoc := by intro X; ext ⟨a, b, c, x⟩ <;> simp [Tf, Bool.xor_assoc]

lemma kcomp {X Y Z : Kleisli T} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.of) :
    (f ≫ g).of x = (xor (f.of x).1 (g.of (f.of x).2).1, (g.of (f.of x).2).2) := rfl

def termAlg : T.Algebra where
  A := PUnit
  a := TypeCat.ofHom fun _ => PUnit.unit

def termAlgIsTerminal : IsTerminal termAlg :=
  IsTerminal.ofUniqueHom (fun Y => { f := TypeCat.ofHom fun _ => PUnit.unit })
    (fun Y m => by ext; rfl)

theorem notEquiv : IsEmpty (Kleisli T ≌ T.Algebra) := by
  constructor
  intro e
  let Z := e.inverse.obj termAlg
  have hZ : IsTerminal Z := termAlgIsTerminal.isTerminalObj e.inverse
  let P : Kleisli T := Kleisli.mk T PUnit
  let h0 : P ⟶ Z := hZ.from P
  let z : Z.of := (h0.of PUnit.unit).2
  let a : P ⟶ Z := ⟨TypeCat.ofHom fun _ => (false, z)⟩
  let b : P ⟶ Z := ⟨TypeCat.ofHom fun _ => (true, z)⟩
  have := congrArg (fun k : P ⟶ Z => (k.of PUnit.unit).1) (hZ.hom_ext a b)
  simp [a, b] at this

def eqObj {X Y : Kleisli T} (f g : X ⟶ Y) : Kleisli T :=
  Kleisli.mk T {x : X.of // f.of x = g.of x}

def eqι {X Y : Kleisli T} (f g : X ⟶ Y) : eqObj f g ⟶ X :=
  ⟨TypeCat.ofHom fun e => (false, e.1)⟩

lemma eqι_cond {X Y : Kleisli T} (f g : X ⟶ Y) : eqι f g ≫ f = eqι f g ≫ g := by
  apply Kleisli.hom_ext
  ext ⟨x, hx⟩
  exact (kcomp (eqι f g) f ⟨x, hx⟩).trans
    ((congrArg (fun p : Bool × Y.of => (xor false p.1, p.2)) hx).trans (kcomp (eqι f g) g ⟨x, hx⟩).symm)

def eqFork {X Y : Kleisli T} (f g : X ⟶ Y) : Fork f g := Fork.ofι (eqι f g) (eqι_cond f g)

lemma xc {a b c : Bool} (h : xor a b = xor a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp_all

def eqLimit {X Y : Kleisli T} (f g : X ⟶ Y) : IsLimit (eqFork f g) :=
  Fork.IsLimit.mk' _ fun s => by
    refine ⟨⟨TypeCat.ofHom fun w => ((s.ι.of w).1, ⟨(s.ι.of w).2, ?_⟩)⟩, ?_, ?_⟩
    · have h := congrArg (fun k => k.of w) s.condition
      simp only [kcomp] at h
      have h1 := xc (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      exact Prod.ext_iff.mpr ⟨h1, h2⟩
    · apply Kleisli.hom_ext
      ext w
      refine (kcomp _ _ w).trans ?_
      show (xor (s.ι.of w).1 false, (s.ι.of w).2) = s.ι.of w
      simp only [Bool.xor_false]; rfl
    · intro m hm
      apply Kleisli.hom_ext
      ext w
      have := (kcomp _ _ w).symm.trans (congrArg (fun k => k.of w) hm)
      change (xor (m.of w).1 false, (m.of w).2.1) = s.ι.of w at this
      apply Prod.ext_iff.mpr
      constructor
      · have h3 := congrArg Prod.fst this
        simp only [Bool.xor_false] at h3
        exact h3
      · apply Subtype.ext
        exact congrArg Prod.snd this

end OMA.Mo320756Aux

open CategoryTheory CategoryTheory.Limits OMA.Mo320756Aux in
theorem OMA.solution : type_of% @OMA.S_mo_320756.main := by
  refine ⟨Type, inferInstance, OMA.Mo320756Aux.T, ?_, notEquiv⟩
  exact @hasEqualizers_of_hasLimit_parallelPair _ _ (fun {X Y f g} => ⟨⟨⟨eqFork f g, eqLimit f g⟩⟩⟩)
