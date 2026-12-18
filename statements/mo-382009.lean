import Mathlib.Init

/-!
# MathOverflow 382009: Definability up to Isomorphism vs. Definability of an Isomorphic Copy

We formalize from first principles the symmetry-group / equivariant-definability framework
underlying MathOverflow 382009 (*Definability up to isomorphism versus definability of an
isomorphic copy*):

Given a symmetry group `G` acting on a universe `X` (`GroupAct G X`), a relational structure
`M : StructIn L X` living in `X` is:
- **$G$-definable** (`IsDefStruct`) if every `g ∈ G` fixes its domain setwise and preserves
  all its relations;
- **$G$-definable up to isomorphism** (`IsDefUpToIso`) if `g · M ≅ M` for all `g ∈ G`;
- **admitting a $G$-definable copy** (`HasDefCopy`) if there exists `N ≅ M` with `IsDefStruct N`.

We establish:
1. **Automatic Isomorphism-Definability**: Every structure `M` in a `G`-universe satisfies
   `IsDefUpToIso M`, and `IsDefStruct M → HasDefCopy M`.
2. **Equivariant Descent (Galois) Characterization**: `HasDefCopy M` holds if and only if
   there exist a `G`-invariant domain `D' ⊆ X`, a bijection `e : M.Dom ≃ D'`, and a `G`-action
   `ρ : G → Aut(M)` intertwined by `e`.
3. **Rigid Obstruction Theorem**: If `M` is rigid (`Aut(M) = {id}`), then `HasDefCopy M` holds
   if and only if `M.Dom` bijects with a subset of the fixed-point subuniverse `Fix(G)`.
4. **Positive Definable-Subuniverse Copy Theorem**: Any structure whose domain bijects with a
   subset of `Fix(G)` admits a `G`-definable isomorphic copy (even if `M` itself contains no
   fixed points).
5. **Trivial Symmetry ($V = \mathrm{HOD}$ analog)**: When `G` acts trivially on `X`, every
   structure is `G`-definable and hence has a `G`-definable copy.
6. **Finite Rigidity Counterexample**: In a fixed-point-free `ℤ/2`-universe, a 2-element rigid
   directed edge is `G`-definable up to isomorphism yet has no `G`-definable copy.
7. **Uncountable Cantor Separation over Infinite Countable `Fix(G)`**: In a `ℤ/2`-universe
   `X = Nat ⊕ (Bool × (Nat → Prop))` whose fixed-point subuniverse is `Nat`, every structure
   whose domain bijects with a subset of `Nat` has a `G`-definable copy; yet there exists an
   uncountable rigid structure on `Bool × (Nat → Prop)` that is `G`-definable up to isomorphism
   with no `G`-definable copy, while the pure equality structure on the exact same uncountable
   domain does admit a `G`-definable copy.
-/

namespace OMA.S_mo_382009

/-- A group `G` acting on a universe `X`. -/
structure GroupAct (G : Type) (X : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  act : G → X → X
  mul_one : ∀ g, mul g one = g
  one_mul : ∀ g, mul one g = g
  mul_assoc : ∀ g h k, mul (mul g h) k = mul g (mul h k)
  mul_left_inv : ∀ g, mul (inv g) g = one
  mul_right_inv : ∀ g, mul g (inv g) = one
  act_one : ∀ x, act one x = x
  act_mul : ∀ g h x, act (mul g h) x = act g (act h x)

/-- A relational first-order signature. -/
structure RelLang where
  Rel : Nat → Type

/-- A relational `L`-structure whose domain is a subset of a universe `X`. -/
structure StructIn (L : RelLang) (X : Type) where
  Dom : X → Prop
  interp : ∀ {k : Nat}, L.Rel k → (Fin k → X) → Prop

/-- Explicit bijection between two types. -/
structure Bij (α : Type) (β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

/-- Explicit isomorphism between two `L`-structures in `X`. -/
structure Iso {L : RelLang} {X : Type} (M N : StructIn L X) where
  toFun : { x : X // M.Dom x } → { y : X // N.Dom y }
  invFun : { y : X // N.Dom y } → { x : X // M.Dom x }
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  map_rel : ∀ {k : Nat} (r : L.Rel k) (v : Fin k → { x : X // M.Dom x }),
    N.interp r (fun i => (toFun (v i)).val) ↔ M.interp r (fun i => (v i).val)

/-- Action of a symmetry `g : G` on a structure `M : StructIn L X`. -/
def actStruct {G X : Type} (A : GroupAct G X) {L : RelLang} (g : G)
    (M : StructIn L X) : StructIn L X where
  Dom y := M.Dom (A.act (A.inv g) y)
  interp r v := M.interp r (fun i => A.act (A.inv g) (v i))

/-- Fixed-point predicate for a `G`-action on `X`. -/
def IsFixed {G X : Type} (A : GroupAct G X) (x : X) : Prop :=
  ∀ g : G, A.act g x = x

/-- A structure `M` is `G`-definable (`G`-fixed) if every `g : G` fixes its domain
    setwise and preserves all relations on its domain. -/
def IsDefStruct {G X : Type} (A : GroupAct G X) {L : RelLang} (M : StructIn L X) : Prop :=
  ∀ g : G,
    (∀ x, M.Dom (A.act (A.inv g) x) ↔ M.Dom x) ∧
    (∀ {k : Nat} (r : L.Rel k) (v : Fin k → X),
      (∀ i, M.Dom (v i)) →
      (M.interp r (fun i => A.act (A.inv g) (v i)) ↔ M.interp r v))

/-- A structure `M` is `G`-definable up to isomorphism if `M ≅ g · M` for every `g : G`. -/
def IsDefUpToIso {G X : Type} (A : GroupAct G X) {L : RelLang} (M : StructIn L X) : Prop :=
  ∀ g : G, Nonempty (Iso M (actStruct A g M))

/-- A structure `M` admits a `G`-definable isomorphic copy in `X`. -/
def HasDefCopy {G X : Type} (A : GroupAct G X) {L : RelLang} (M : StructIn L X) : Prop :=
  ∃ N : StructIn L X, Nonempty (Iso M N) ∧ IsDefStruct A N

/-- A structure `M` is rigid if its only automorphism is the identity. -/
def IsRigid {L : RelLang} {X : Type} (M : StructIn L X) : Prop :=
  ∀ (σ : Iso M M) (x : { x : X // M.Dom x }), σ.toFun x = x

/-- A subset `D' ⊆ X` is `G`-invariant. -/
def IsInvSubset {G X : Type} (A : GroupAct G X) (D' : X → Prop) : Prop :=
  ∀ g x, D' (A.act (A.inv g) x) ↔ D' x

/-- Equivariant descent data: a `G`-invariant subset `D' ⊆ X`, a bijection `e : M.Dom ≃ D'`,
    and a `G`-action on `M` by automorphisms intertwined by `e`. -/
def HasEquivDescent {G X : Type} (A : GroupAct G X) {L : RelLang} (M : StructIn L X) : Prop :=
  ∃ (D' : X → Prop),
    IsInvSubset A D' ∧
    ∃ (e : Bij { x : X // M.Dom x } { y : X // D' y }) (ρ : G → Iso M M),
      ∀ (g : G) (x : { x : X // M.Dom x }),
        (e.toFun ((ρ g).toFun x)).val = A.act g (e.toFun x).val

/-- `M.Dom` bijects with a subset of the fixed-point subuniverse `Fix(G)`. -/
def EmbedsInFixed {G X : Type} (A : GroupAct G X) {L : RelLang} (M : StructIn L X) : Prop :=
  ∃ (D' : X → Prop),
    (∀ y, D' y → IsFixed A y) ∧
    Nonempty (Bij { x : X // M.Dom x } { y : X // D' y })

theorem main :
    (∀ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      IsDefUpToIso A M ∧ (IsDefStruct A M → HasDefCopy A M)) ∧
    (∀ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      HasDefCopy A M ↔ HasEquivDescent A M) ∧
    (∀ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      IsRigid M → (HasDefCopy A M ↔ EmbedsInFixed A M)) ∧
    (∀ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      EmbedsInFixed A M → HasDefCopy A M) ∧
    (∀ (G X : Type) (A : GroupAct G X) (L : RelLang),
      (∀ g x, A.act g x = x) →
      ∀ M : StructIn L X, IsDefStruct A M ∧ HasDefCopy A M) ∧
    (∃ (G X : Type) (A : GroupAct G X) (L : RelLang) (M : StructIn L X),
      IsDefUpToIso A M ∧ IsRigid M ∧ ¬ HasDefCopy A M) ∧
    (∃ (G X : Type) (A : GroupAct G X) (ι : Nat → X),
      (∀ n, IsFixed A (ι n)) ∧
      (∀ m n, ι m = ι n → m = n) ∧
      (∀ (L : RelLang) (M : StructIn L X) (P : Nat → Prop),
        Nonempty (Bij { x : X // M.Dom x } { n : Nat // P n }) → HasDefCopy A M) ∧
      (∃ (L₁ : RelLang) (M₁ : StructIn L₁ X) (L₂ : RelLang) (M₂ : StructIn L₂ X),
        (∀ x, M₁.Dom x ↔ M₂.Dom x) ∧
        IsDefUpToIso A M₁ ∧
        IsRigid M₁ ∧
        ¬ HasDefCopy A M₁ ∧
        HasDefCopy A M₂)) := by
  sorry

end OMA.S_mo_382009
