import Mathlib.Logic.Equiv.Defs

/-!
MO-497635: On the definition of open embeddings of stratified topological spaces.
https://mathoverflow.net/questions/497635
-/

namespace OMA.S_mo_497635

structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (F : (X → Prop) → Prop), (∀ U, F U → IsOpen U) →
    IsOpen (fun x => ∃ U, F U ∧ U x)

def Continuous {X Y : Type} (τX : TopSpace X) (τY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ U, τY.IsOpen U → τX.IsOpen (fun x => U (f x))

def OpenMap {X Y : Type} (τX : TopSpace X) (τY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ U, τX.IsOpen U → τY.IsOpen (fun y => ∃ x, U x ∧ f x = y)

def IsOpenEmbedding {X Y : Type} (τX : TopSpace X) (τY : TopSpace Y) (f : X → Y) : Prop :=
  (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) ∧ Continuous τX τY f ∧ OpenMap τX τY f

def subspaceTop {X : Type} (τ : TopSpace X) (S : X → Prop) : TopSpace {x : X // S x} where
  IsOpen W := ∃ U, τ.IsOpen U ∧ ∀ x : {x // S x}, W x ↔ U x.1
  isOpen_univ := ⟨fun _ => True, τ.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := fun ⟨U, hU, hWU⟩ ⟨V, hV, hWV⟩ =>
    ⟨fun x => U x ∧ V x, τ.isOpen_inter hU hV, fun x => ⟨fun h => ⟨(hWU x).1 h.1, (hWV x).1 h.2⟩,
      fun h => ⟨(hWU x).2 h.1, (hWV x).2 h.2⟩⟩⟩
  isOpen_sUnion := fun F hF => by
    refine ⟨fun x => ∃ U, (∃ W, F W ∧ τ.IsOpen U ∧ ∀ z : {z // S z}, W z ↔ U z.1) ∧ U x, ?_, ?_⟩
    · exact τ.isOpen_sUnion _ (fun _ ⟨_, _, hU, _⟩ => hU)
    · intro x
      constructor
      · intro ⟨W, hFW, hWx⟩
        let ⟨U, hU, hWU⟩ := hF W hFW
        exact ⟨U, ⟨W, hFW, hU, hWU⟩, (hWU x).1 hWx⟩
      · intro ⟨U, ⟨W, hFW, _, hWU⟩, hUx⟩
        exact ⟨W, hFW, (hWU x).2 hUx⟩

structure Poset (P : Type) where
  le : P → P → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b

def alexandroffTop {P : Type} (po : Poset P) : TopSpace P where
  IsOpen U := ∀ a b, U a → po.le a b → U b
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun hU hV a b hab hle => ⟨hU a b hab.1 hle, hV a b hab.2 hle⟩
  isOpen_sUnion := fun _ hF a b ⟨U, hFU, hUa⟩ hle => ⟨U, hFU, hF U hFU a b hUa hle⟩

def subPoset {P : Type} (po : Poset P) (S : P → Prop) : Poset {a : P // S a} where
  le a b := po.le a.1 b.1
  le_refl a := po.le_refl a.1
  le_trans h1 h2 := po.le_trans h1 h2
  le_antisymm h1 h2 := Subtype.ext (po.le_antisymm h1 h2)

structure StratSpace where
  X : Type
  P : Type
  top : TopSpace X
  poset : Poset P
  str : X → P
  cont : Continuous top (alexandroffTop poset) str

structure StratMor (S T : StratSpace) where
  mapX : S.X → T.X
  mapP : S.P → T.P
  contX : Continuous S.top T.top mapX
  contP : Continuous (alexandroffTop S.poset) (alexandroffTop T.poset) mapP
  comm : ∀ x, T.str (mapX x) = mapP (S.str x)

def IsOpenEmbV4 {S T : StratSpace} (f : StratMor S T) : Prop :=
  IsOpenEmbedding S.top T.top f.mapX ∧
    IsOpenEmbedding (alexandroffTop S.poset) (alexandroffTop T.poset) f.mapP

def IsOpenEmbV5 {S T : StratSpace} (f : StratMor S T) : Prop :=
  IsOpenEmbedding S.top T.top f.mapX ∧
    ∀ a : S.P, IsOpenEmbedding
      (subspaceTop S.top (fun x => S.str x = a))
      (subspaceTop T.top (fun y => T.str y = f.mapP a))
      (fun x => ⟨f.mapX x.1, by rw [f.comm, x.2]⟩)

def IsOpenEmbFH {S T : StratSpace} (f : StratMor S T) : Prop :=
  IsOpenEmbedding S.top T.top f.mapX

def openRestrict (T : StratSpace) (U : T.X → Prop) : StratSpace where
  X := {y : T.X // U y}
  P := {q : T.P // ∃ y, U y ∧ T.str y = q}
  top := subspaceTop T.top U
  poset := subPoset T.poset (fun q => ∃ y, U y ∧ T.str y = q)
  str x := ⟨T.str x.1, ⟨x.1, x.2, rfl⟩⟩
  cont := fun W hW => by
    let V : T.P → Prop := fun q => ∃ p : {q : T.P // ∃ y, U y ∧ T.str y = q}, W p ∧ T.poset.le p.1 q
    have hVopen : (alexandroffTop T.poset).IsOpen V := fun a b ⟨p, hWp, hpa⟩ hab =>
      ⟨p, hWp, T.poset.le_trans hpa hab⟩
    refine ⟨fun y => V (T.str y), T.cont V hVopen, fun x => ?_⟩
    constructor
    · intro hx
      exact ⟨⟨T.str x.1, ⟨x.1, x.2, rfl⟩⟩, hx, T.poset.le_refl _⟩
    · intro ⟨p, hWp, hpx⟩
      exact hW p ⟨T.str x.1, ⟨x.1, x.2, rfl⟩⟩ hWp hpx

def openRestrictIncl (T : StratSpace) (U : T.X → Prop) : StratMor (openRestrict T U) T where
  mapX x := x.1
  mapP p := p.1
  contX := fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩
  contP := fun _ hW a b hWa hab => hW a.1 b.1 hWa hab
  comm _ := rfl

def poset01 : Poset Bool where
  le a b := a = false ∨ b = true
  le_refl a := by cases a <;> simp
  le_trans := by intro a b c h1 h2; cases a <;> cases b <;> cases c <;> simp_all
  le_antisymm := by intro a b h1 h2; cases a <;> cases b <;> simp_all

def discreteBool : TopSpace Bool where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ := trivial
  isOpen_sUnion _ _ := trivial

def unitPoset : Poset Unit where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ := trivial
  le_antisymm _ _ := rfl

def unitTop : TopSpace Unit where
  IsOpen _ := True
  isOpen_univ := trivial
  isOpen_inter _ _ := trivial
  isOpen_sUnion _ _ := trivial

def stratDisc01 : StratSpace := ⟨Bool, Bool, discreteBool, poset01, id, fun _ _ => trivial⟩
def stratPt0 : StratSpace := ⟨Unit, Unit, unitTop, unitPoset, id, fun _ _ => trivial⟩
def stratSierp01 : StratSpace := ⟨Bool, Bool, alexandroffTop poset01, poset01, id, fun _ h => h⟩
def stratSierpPt : StratSpace :=
  ⟨Bool, Unit, alexandroffTop poset01, unitPoset, fun _ => (),
    fun _ _ _ _ hUa _ => hUa⟩

def morV5NotV4 : StratMor stratPt0 stratDisc01 :=
  ⟨fun _ => false, fun _ => false, fun _ _ => trivial, fun _ _ _ _ h _ => h, fun _ => rfl⟩

def morFHNotV5 : StratMor stratSierp01 stratSierpPt :=
  ⟨id, fun _ => (), fun _ h => h, fun _ _ _ _ h _ => h, fun _ => rfl⟩

theorem main :
    (∀ {S T : StratSpace} (f : StratMor S T), IsOpenEmbV4 f → IsOpenEmbV5 f) ∧
    (∀ {S T : StratSpace} (f : StratMor S T), IsOpenEmbV5 f → IsOpenEmbFH f) ∧
    (IsOpenEmbV5 morV5NotV4 ∧ ¬ IsOpenEmbV4 morV5NotV4) ∧
    (IsOpenEmbFH morFHNotV5 ∧ ¬ IsOpenEmbV5 morFHNotV5) ∧
    (∀ (T : StratSpace) (U : T.X → Prop), T.top.IsOpen U →
      IsOpenEmbV5 (openRestrictIncl T U) ∧ ∀ q, ∃ x, (openRestrict T U).str x = q) ∧
    (∀ (T : StratSpace),
      (∀ (U : T.X → Prop), T.top.IsOpen U → IsOpenEmbV4 (openRestrictIncl T U)) ↔
        OpenMap T.top (alexandroffTop T.poset) T.str) ∧
    (¬ ∃ (S : StratSpace) (f : StratMor S stratDisc01),
      IsOpenEmbV4 f ∧ (∀ p, ∃ x, S.str x = p) ∧ (∀ y, (∃ x, f.mapX x = y) ↔ y = false)) := by
  sorry

end OMA.S_mo_497635
