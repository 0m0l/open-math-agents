import Mathlib.Logic.Equiv.Defs

/-!
# Birkhoff's HSP Theorem in Categories Other Than Set
Source: https://mathoverflow.net/questions/386981/birkhoffs-hsp-theorem-in-categories-other-than-mathbfset
We formalize `L`-algebras, categorical term semantics, the `(Mod, Th)` Galois connection,
categorical HSP closure, and equational logic in an arbitrary category `C` with finite products,
and establish:
1. Universal `(Mod, Th)` Galois connection and HSP soundness (`H`, `S`, `P`) in any `C`.
2. Failure of naive HSP in `C = Top`: indiscrete spaces are closed under all continuous
   surjections (`H`), all subspaces (`S_reg`), and all arbitrary products (`P_all`), yet are not
   equationally definable (`≠ Mod topCat emptySig E`).
3. Bonus question: `Th C L K` is always closed under all five rules of equational logic; in
   `C = Top`, equational theories coincide identically with those in `Set`; in general `C`
   (witnessed by `unitFinProdCat`), equational-logic closure does not suffice.
-/

namespace OMA.S_mo_386981

universe u
/-- A category with finite products (small hom-sets, objects in `Type u`). -/
structure FinProdCat where
  Obj : Type u
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  term : Obj
  toTerm : ∀ X : Obj, Hom X term
  toTerm_unique : ∀ {X : Obj} (f : Hom X term), f = toTerm X
  prod : Obj → Obj → Obj
  fst : ∀ X Y : Obj, Hom (prod X Y) X
  snd : ∀ X Y : Obj, Hom (prod X Y) Y
  pair : ∀ {Z X Y : Obj}, Hom Z X → Hom Z Y → Hom Z (prod X Y)
  fst_pair : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), comp (fst X Y) (pair f g) = f
  snd_pair : ∀ {Z X Y : Obj} (f : Hom Z X) (g : Hom Z Y), comp (snd X Y) (pair f g) = g
  pair_unique : ∀ {Z X Y : Obj} {f : Hom Z X} {g : Hom Z Y} (h : Hom Z (prod X Y)),
    comp (fst X Y) h = f → comp (snd X Y) h = g → h = pair f g
def FinProdCat.pow (C : FinProdCat.{u}) (A : C.Obj) : Nat → C.Obj
  | 0 => C.term
  | n + 1 => C.prod A (C.pow A n)
def FinProdCat.proj (C : FinProdCat.{u}) (A : C.Obj) : ∀ n : Nat, Fin n → C.Hom (C.pow A n) A
  | 0, i => Fin.elim0 i
  | n + 1, ⟨0, _⟩ => C.fst A (C.pow A n)
  | n + 1, ⟨k + 1, hk⟩ => C.comp (C.proj A n ⟨k, Nat.lt_of_succ_lt_succ hk⟩) (C.snd A (C.pow A n))
def FinProdCat.tuple (C : FinProdCat.{u}) {X : C.Obj} (A : C.Obj) :
    ∀ n : Nat, (Fin n → C.Hom X A) → C.Hom X (C.pow A n)
  | 0, _ => C.toTerm X
  | n + 1, fs => C.pair (fs ⟨0, Nat.zero_lt_succ n⟩) (C.tuple A n (fun i => fs i.succ))
def FinProdCat.powMap (C : FinProdCat.{u}) {A B : C.Obj} (h : C.Hom A B) (n : Nat) :
    C.Hom (C.pow A n) (C.pow B n) :=
  C.tuple B n (fun i => C.comp h (C.proj A n i))
structure Signature where
  Sym : Type 0
  arity : Sym → Nat
inductive Term (L : Signature) (k : Nat) : Type 0 where
  | var : Fin k → Term L k
  | op : (f : L.Sym) → (Fin (L.arity f) → Term L k) → Term L k
def Term.subst {L : Signature} {n m : Nat} (σ : Fin n → Term L m) : Term L n → Term L m
  | .var i => σ i
  | .op f args => .op f (fun i => Term.subst σ (args i))
structure Identity (L : Signature) where
  n : Nat
  lhs : Term L n
  rhs : Term L n
structure Alg (C : FinProdCat.{u}) (L : Signature) where
  carrier : C.Obj
  interp : ∀ f : L.Sym, C.Hom (C.pow carrier (L.arity f)) carrier
structure AlgHom {C : FinProdCat.{u}} {L : Signature} (A B : Alg C L) where
  toHom : C.Hom A.carrier B.carrier
  comm : ∀ f : L.Sym, C.comp toHom (A.interp f) = C.comp (B.interp f) (C.powMap toHom (L.arity f))
def evalTerm {C : FinProdCat.{u}} {L : Signature} (A : Alg C L) (n : Nat) :
    Term L n → C.Hom (C.pow A.carrier n) A.carrier
  | .var i => C.proj A.carrier n i
  | .op f args => C.comp (A.interp f) (C.tuple A.carrier (L.arity f) (fun i => evalTerm A n (args i)))
def Satisfies {C : FinProdCat.{u}} {L : Signature} (A : Alg C L) (e : Identity L) : Prop := evalTerm A e.n e.lhs = evalTerm A e.n e.rhs
def Mod (C : FinProdCat.{u}) (L : Signature) (E : Identity L → Prop) : Alg C L → Prop := fun A => ∀ e, E e → Satisfies A e
def Th (C : FinProdCat.{u}) (L : Signature) (K : Alg C L → Prop) : Identity L → Prop := fun e => ∀ A, K A → Satisfies A e
def IsEpi (C : FinProdCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop := ∀ {Z : C.Obj} (g₁ g₂ : C.Hom Y Z), C.comp g₁ f = C.comp g₂ f → g₁ = g₂
def IsPowEpi (C : FinProdCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop := ∀ n : Nat, IsEpi C (C.powMap f n)
def IsMono (C : FinProdCat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop := ∀ {Z : C.Obj} (g₁ g₂ : C.Hom Z X), C.comp f g₁ = C.comp f g₂ → g₁ = g₂
def termAlg (C : FinProdCat.{u}) (L : Signature) : Alg C L := { carrier := C.term, interp := fun _ => C.toTerm _ }
def prodAlg {C : FinProdCat.{u}} {L : Signature} (A B : Alg C L) : Alg C L where
  carrier := C.prod A.carrier B.carrier
  interp f := C.pair (C.comp (A.interp f) (C.powMap (C.fst A.carrier B.carrier) (L.arity f)))
    (C.comp (B.interp f) (C.powMap (C.snd A.carrier B.carrier) (L.arity f)))
def IsHSPClosed (C : FinProdCat.{u}) (L : Signature) (K : Alg C L → Prop) : Prop :=
  (∀ {A B : Alg C L} (h : AlgHom A B), IsPowEpi C h.toHom → K A → K B) ∧
  (∀ {A B : Alg C L} (m : AlgHom A B), IsMono C m.toHom → K B → K A) ∧
  (K (termAlg C L) ∧ ∀ {A B : Alg C L}, K A → K B → K (prodAlg A B))
def EqClosed {L : Signature} (E : Identity L → Prop) : Prop :=
  (∀ (n : Nat) (t : Term L n), E ⟨n, t, t⟩) ∧
  (∀ (n : Nat) (s t : Term L n), E ⟨n, s, t⟩ → E ⟨n, t, s⟩) ∧
  (∀ (n : Nat) (s t u : Term L n), E ⟨n, s, t⟩ → E ⟨n, t, u⟩ → E ⟨n, s, u⟩) ∧
  (∀ (n : Nat) (f : L.Sym) (args₁ args₂ : Fin (L.arity f) → Term L n),
    (∀ i, E ⟨n, args₁ i, args₂ i⟩) → E ⟨n, .op f args₁, .op f args₂⟩) ∧
  (∀ (n m : Nat) (s t : Term L n) (σ : Fin n → Term L m),
    E ⟨n, s, t⟩ → E ⟨m, Term.subst σ s, Term.subst σ t⟩)
def emptySig : Signature := { Sym := PEmpty, arity := PEmpty.elim }
def setCat : FinProdCat.{1} where
  Obj := Type 0; Hom X Y := X → Y; id _ x := x; comp g f x := g (f x)
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
  term := PUnit; toTerm _ _ := PUnit.unit; toTerm_unique f := by funext x; cases f x; rfl
  prod X Y := X × Y; fst _ _ p := p.1; snd _ _ p := p.2; pair f g z := (f z, g z)
  fst_pair _ _ := rfl; snd_pair _ _ := rfl
  pair_unique h h1 h2 := by
    funext z; exact Prod.ext (congrFun h1 z) (congrFun h2 z)
structure TopSpace where
  Carrier : Type 0
  IsOpen : (Carrier → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ U V, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ S : (Carrier → Prop) → Prop,
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)
structure ContMap (X Y : TopSpace) where
  toFun : X.Carrier → Y.Carrier
  continuous : ∀ V, Y.IsOpen V → X.IsOpen (fun x => V (toFun x))
def topUnit : TopSpace where
  Carrier := PUnit; IsOpen _ := True
  isOpen_univ := trivial; isOpen_inter _ _ _ _ := trivial; isOpen_sUnion _ _ := trivial
def topProd (X Y : TopSpace) : TopSpace where
  Carrier := X.Carrier × Y.Carrier
  IsOpen W := ∀ p, W p → ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ U p.1 ∧ V p.2 ∧ ∀ q, U q.1 → V q.2 → W q
  isOpen_univ _ _ := ⟨fun _ => True, fun _ => True, X.isOpen_univ, Y.isOpen_univ, trivial, trivial, fun _ _ _ => trivial⟩
  isOpen_inter _ _ h₁ h₂ p hp := by
    rcases h₁ p hp.1 with ⟨U₁, V₁, hU₁, hV₁, hp₁, hq₁, hsub₁⟩
    rcases h₂ p hp.2 with ⟨U₂, V₂, hU₂, hV₂, hp₂, hq₂, hsub₂⟩
    exact ⟨fun x => U₁ x ∧ U₂ x, fun y => V₁ y ∧ V₂ y, X.isOpen_inter U₁ U₂ hU₁ hU₂, Y.isOpen_inter V₁ V₂ hV₁ hV₂,
      ⟨hp₁, hp₂⟩, ⟨hq₁, hq₂⟩, fun q hqU hqV => ⟨hsub₁ q hqU.1 hqV.1, hsub₂ q hqU.2 hqV.2⟩⟩
  isOpen_sUnion _ hS p hp := by
    rcases hp with ⟨W, hSW, hWp⟩
    rcases hS W hSW p hWp with ⟨U, V, hU, hV, hpU, hpV, hsub⟩
    exact ⟨U, V, hU, hV, hpU, hpV, fun q hqU hqV => ⟨W, hSW, hsub q hqU hqV⟩⟩
def topCat : FinProdCat.{1} where
  Obj := TopSpace
  Hom := ContMap
  id _ := { toFun := fun x => x, continuous := fun _ h => h }
  comp g f := { toFun := fun x => g.toFun (f.toFun x), continuous := fun V hV => f.continuous _ (g.continuous V hV) }
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl
  term := topUnit
  toTerm X :=
    { toFun := fun _ => PUnit.unit
      continuous := fun V _ => by
        let S : (X.Carrier → Prop) → Prop := fun U => U = (fun _ => True) ∧ V PUnit.unit
        have hopen : X.IsOpen (fun x => ∃ U, S U ∧ U x) := X.isOpen_sUnion S (fun _ hU => hU.1.symm ▸ X.isOpen_univ)
        have heq : (fun x => ∃ U, S U ∧ U x) = (fun _ => V PUnit.unit) := by
          funext _; apply propext; exact ⟨fun ⟨_, hS, _⟩ => hS.2, fun hV => ⟨fun _ => True, ⟨rfl, hV⟩, trivial⟩⟩
        exact heq ▸ hopen }
  toTerm_unique f := by cases f with | mk tf _ => congr 1
  prod := topProd
  fst X Y := { toFun := fun p => p.1, continuous := fun U hU p hp => ⟨U, fun _ => True, hU, Y.isOpen_univ, hp, trivial, fun _ hq _ => hq⟩ }
  snd X Y := { toFun := fun p => p.2, continuous := fun V hV p hp => ⟨fun _ => True, V, X.isOpen_univ, hV, trivial, hp, fun _ _ hq => hq⟩ }
  pair := fun {Z X Y} f g =>
    { toFun := fun z => (f.toFun z, g.toFun z)
      continuous := fun W hW => by
        let S : (Z.Carrier → Prop) → Prop := fun A =>
          ∃ U V, X.IsOpen U ∧ Y.IsOpen V ∧ (∀ q, U q.1 → V q.2 → W q) ∧ A = (fun z => U (f.toFun z) ∧ V (g.toFun z))
        have hopen : Z.IsOpen (fun z => ∃ A, S A ∧ A z) :=
          Z.isOpen_sUnion S (fun _ ⟨U, V, hU, hV, _, hAeq⟩ => hAeq.symm ▸ Z.isOpen_inter _ _ (f.continuous U hU) (g.continuous V hV))
        have heq : (fun z => ∃ A, S A ∧ A z) = (fun z => W (f.toFun z, g.toFun z)) := by
          funext z; apply propext
          exact ⟨fun ⟨_, ⟨U, V, _, _, hsub, hAeq⟩, hAz⟩ => let ⟨hUz, hVz⟩ := hAeq ▸ hAz; hsub (f.toFun z, g.toFun z) hUz hVz,
            fun hWz => let ⟨U, V, hU, hV, hUz, hVz, hsub⟩ := hW (f.toFun z, g.toFun z) hWz
              ⟨fun w => U (f.toFun w) ∧ V (g.toFun w), ⟨U, V, hU, hV, hsub, rfl⟩, hUz, hVz⟩⟩
        exact heq ▸ hopen }
  fst_pair _ _ := rfl; snd_pair _ _ := rfl
  pair_unique h h1 h2 := by
    cases h with | mk hf _ =>
      congr 1; funext z; exact Prod.ext (congrArg (fun k => k.toFun z) h1) (congrArg (fun k => k.toFun z) h2)
def topSubspace (X : TopSpace) (P : X.Carrier → Prop) : TopSpace where
  Carrier := { x : X.Carrier // P x }
  IsOpen W := ∃ U, X.IsOpen U ∧ ∀ x, W x ↔ U x.1
  isOpen_univ := ⟨fun _ => True, X.isOpen_univ, fun _ => ⟨fun _ => trivial, fun _ => trivial⟩⟩
  isOpen_inter _ _ h₁ h₂ := let ⟨U₁, hU₁, hiff₁⟩ := h₁; let ⟨U₂, hU₂, hiff₂⟩ := h₂
    ⟨fun x => U₁ x ∧ U₂ x, X.isOpen_inter U₁ U₂ hU₁ hU₂,
      fun x => ⟨fun h => ⟨(hiff₁ x).1 h.1, (hiff₂ x).1 h.2⟩, fun h => ⟨(hiff₁ x).2 h.1, (hiff₂ x).2 h.2⟩⟩⟩
  isOpen_sUnion S hS := ⟨fun x => ∃ U, (X.IsOpen U ∧ ∃ W, S W ∧ ∀ y, W y ↔ U y.1) ∧ U x,
    X.isOpen_sUnion _ (fun _ h => h.1),
    fun y => ⟨fun ⟨W, hSW, hWy⟩ => let ⟨U, hU, hiff⟩ := hS W hSW; ⟨U, ⟨hU, W, hSW, hiff⟩, (hiff y).1 hWy⟩,
      fun ⟨_, ⟨_, W, hSW, hiff⟩, hUy⟩ => ⟨W, hSW, (hiff y).2 hUy⟩⟩⟩
def topPi (I : Type 0) (F : I → TopSpace) : TopSpace where
  Carrier := ∀ i : I, (F i).Carrier
  IsOpen W := ∀ f, W f → ∃ B : List (Σ i : I, (F i).Carrier → Prop),
    (∀ p, p ∈ B → (F p.1).IsOpen p.2) ∧ (∀ p, p ∈ B → p.2 (f p.1)) ∧ (∀ g, (∀ p, p ∈ B → p.2 (g p.1)) → W g)
  isOpen_univ _ _ := ⟨[], fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim, fun _ _ => trivial⟩
  isOpen_inter _ _ h₁ h₂ f hf :=
    let ⟨B₁, hBo₁, hBf₁, hsub₁⟩ := h₁ f hf.1; let ⟨B₂, hBo₂, hBf₂, hsub₂⟩ := h₂ f hf.2
    ⟨B₁ ++ B₂,
      fun p hp => match List.mem_append.1 hp with | Or.inl h => hBo₁ p h | Or.inr h => hBo₂ p h,
      fun p hp => match List.mem_append.1 hp with | Or.inl h => hBf₁ p h | Or.inr h => hBf₂ p h,
      fun g hg => ⟨hsub₁ g (fun p hp => hg p (List.mem_append_left B₂ hp)),
        hsub₂ g (fun p hp => hg p (List.mem_append_right B₁ hp))⟩⟩
  isOpen_sUnion _ hS f hf := let ⟨W, hSW, hWf⟩ := hf; let ⟨B, hBo, hBf, hsub⟩ := hS W hSW f hWf
    ⟨B, hBo, hBf, fun g hg => ⟨W, hSW, hsub g hg⟩⟩
def unitFinProdCat : FinProdCat.{0} where
  Obj := PUnit; Hom _ _ := PUnit; id _ := PUnit.unit; comp _ _ := PUnit.unit
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl; term := PUnit.unit; toTerm _ := PUnit.unit
  toTerm_unique _ := rfl; prod _ _ := PUnit.unit; fst _ _ := PUnit.unit; snd _ _ := PUnit.unit
  pair _ _ := PUnit.unit; fst_pair _ _ := rfl; snd_pair _ _ := rfl; pair_unique _ _ _ := rfl
def IsIndiscrete (X : TopSpace) : Prop := ∀ U, X.IsOpen U → ∀ x y, U x → U y
def indiscreteAlgs : Alg topCat emptySig → Prop := fun A => IsIndiscrete A.carrier
def reflIdentities (L : Signature) : Identity L → Prop := fun e => e.lhs = e.rhs

theorem main :
    (∀ (C : FinProdCat.{u}) (L : Signature) (K : Alg C L → Prop) (E : Identity L → Prop),
      ((∀ A, K A → Mod C L E A) ↔ (∀ e, E e → Th C L K e)) ∧
      IsHSPClosed C L (Mod C L E)) ∧
    ((∀ (X Y : TopSpace) (f : ContMap X Y), (∀ y, ∃ x, f.toFun x = y) → IsIndiscrete X → IsIndiscrete Y) ∧
     (∀ (X : TopSpace) (P : X.Carrier → Prop), IsIndiscrete X → IsIndiscrete (topSubspace X P)) ∧
     (∀ (I : Type 0) (F : I → TopSpace), (∀ i, IsIndiscrete (F i)) → IsIndiscrete (topPi I F)) ∧
     ¬ ∃ E : Identity emptySig → Prop, ∀ A, indiscreteAlgs A ↔ Mod topCat emptySig E A) ∧
    (∀ (C : FinProdCat.{u}) (L : Signature) (K : Alg C L → Prop), EqClosed (Th C L K)) ∧
    (∀ (L : Signature) (E : Identity L → Prop),
      (∃ K : Alg topCat L → Prop, ∀ e, E e ↔ Th topCat L K e) ↔
      (∃ K' : Alg setCat L → Prop, ∀ e, E e ↔ Th setCat L K' e)) ∧
    (EqClosed (reflIdentities emptySig) ∧
     ¬ ∃ K : Alg unitFinProdCat emptySig → Prop,
        ∀ e, reflIdentities emptySig e ↔ Th unitFinProdCat emptySig K e) := by
  sorry

end OMA.S_mo_386981
