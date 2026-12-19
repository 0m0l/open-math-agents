import Mathlib.Order.ModularLattice
import Mathlib.Order.Hom.Lattice
import Mathlib.Data.Fintype.Defs

/-!
# Formalization of `mo-279800`: Equations Satisfied by Finite Modular Lattices

Given the lattice-theoretic equational theories of all lattices (`LatEq`), all modular lattices
(`ModEq`), all finite modular lattices (`FinModEq`), and all distributive lattices (`DistEq`),
we formalize the structural properties of `FinModEq`, Birkhoff's `HSP(FinMod)` invariance,
the strict equational hierarchy `LatEq ⊊ ModEq ⊆ FinModEq ⊊ DistEq`, the 2-variable collapse
`LatEq = ModEq = FinModEq = DistEq` (determined by `Bool`), and Dedekind's 3-variable collapse
`FinModEq e ↔ ModEq e ↔ Satisfies Bool e ∧ Satisfies DiamondM3 e` (showing that any identity
separating finite modular lattices from arbitrary modular lattices, such as Freese's identity,
must involve at least 4 variables).
-/

namespace OMA.S_mo_279800

/-- Formal lattice terms in `n` variables built from variables, join (`sup`), and meet (`inf`). -/
inductive LTerm (n : ℕ) : Type
  | var : Fin n → LTerm n
  | sup : LTerm n → LTerm n → LTerm n
  | inf : LTerm n → LTerm n → LTerm n

/-- Evaluation of a lattice term in a lattice `L` under a variable assignment `v : Fin n → L`. -/
def LTerm.eval {L : Type} [Lattice L] {n : ℕ} (v : Fin n → L) : LTerm n → L
  | .var i => v i
  | .sup t₁ t₂ => t₁.eval v ⊔ t₂.eval v
  | .inf t₁ t₂ => t₁.eval v ⊓ t₂.eval v

/-- Uniform substitution of terms `σ : Fin n → LTerm m` into a lattice term. -/
def LTerm.subst {n m : ℕ} (σ : Fin n → LTerm m) : LTerm n → LTerm m
  | .var i => σ i
  | .sup t₁ t₂ => .sup (t₁.subst σ) (t₂.subst σ)
  | .inf t₁ t₂ => .inf (t₁.subst σ) (t₂.subst σ)

/-- Order-dual lattice term obtained by swapping `sup` and `inf`. -/
def LTerm.dual {n : ℕ} : LTerm n → LTerm n
  | .var i => .var i
  | .sup t₁ t₂ => .inf t₁.dual t₂.dual
  | .inf t₁ t₂ => .sup t₁.dual t₂.dual

/-- A lattice `L` satisfies the identity `e = (t₁, t₂)` if `t₁` and `t₂` evaluate equally under
every variable assignment. -/
def Satisfies (L : Type) [Lattice L] {n : ℕ} (e : LTerm n × LTerm n) : Prop :=
  ∀ v : Fin n → L, e.1.eval v = e.2.eval v

/-- Identities satisfied by all lattices. -/
def LatEq {n : ℕ} (e : LTerm n × LTerm n) : Prop :=
  ∀ (L : Type) [Lattice L], Satisfies L e

/-- Identities satisfied by all modular lattices. -/
def ModEq {n : ℕ} (e : LTerm n × LTerm n) : Prop :=
  ∀ (L : Type) [Lattice L] [IsModularLattice L], Satisfies L e

/-- Identities satisfied by all finite modular lattices. -/
def FinModEq {n : ℕ} (e : LTerm n × LTerm n) : Prop :=
  ∀ (L : Type) [Lattice L] [IsModularLattice L] [Fintype L], Satisfies L e

/-- Identities satisfied by all distributive lattices. -/
def DistEq {n : ℕ} (e : LTerm n × LTerm n) : Prop :=
  ∀ (L : Type) [DistribLattice L], Satisfies L e

/-- The 3-variable modular identity `(x ⊓ z) ⊔ (y ⊓ z) = ((x ⊓ z) ⊔ y) ⊓ z`. -/
def modId : LTerm 3 × LTerm 3 :=
  (.sup (.inf (.var 0) (.var 2)) (.inf (.var 1) (.var 2)),
   .inf (.sup (.inf (.var 0) (.var 2)) (.var 1)) (.var 2))

/-- The 3-variable distributive identity `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
def distId : LTerm 3 × LTerm 3 :=
  (.inf (.var 0) (.sup (.var 1) (.var 2)),
   .sup (.inf (.var 0) (.var 1)) (.inf (.var 0) (.var 2)))

/-- The 5-element modular diamond lattice `M₃ = {⊥, a, b, c, ⊤}`. -/
inductive DiamondM3 : Type
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

instance : Lattice DiamondM3 where
  le x y := x = .bot ∨ y = .top ∨ x = y
  le_refl x := Or.inr (Or.inr rfl)
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp_all
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp_all
  sup x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> simp
  le_sup_right x y := by cases x <;> cases y <;> simp
  sup_le x y z hxz hyz := by cases x <;> cases y <;> cases z <;> simp_all
  inf x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> simp
  inf_le_right x y := by cases x <;> cases y <;> simp
  le_inf x y z hxy hxz := by cases x <;> cases y <;> cases z <;> simp_all

instance : IsModularLattice DiamondM3 where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    change x = .bot ∨ z = .top ∨ x = z at hxz
    change (x ⊔ y) ⊓ z = .bot ∨ x ⊔ y ⊓ z = .top ∨ (x ⊔ y) ⊓ z = x ⊔ y ⊓ z
    cases x <;> cases y <;> cases z <;> revert hxz <;> decide

instance : Fintype DiamondM3 where
  elems := ⟨([DiamondM3.bot, .a, .b, .c, .top] : List DiamondM3), by decide⟩
  complete x := by cases x <;> decide

theorem main :
    -- Part 1: Equational inclusions and closure of `FinModEq` under duality and substitution
    ((∀ {n : ℕ} (e : LTerm n × LTerm n), LatEq e → ModEq e) ∧
     (∀ {n : ℕ} (e : LTerm n × LTerm n), ModEq e → FinModEq e) ∧
     (∀ {n : ℕ} (e : LTerm n × LTerm n), FinModEq e → DistEq e) ∧
     (∀ {n : ℕ} (e : LTerm n × LTerm n), FinModEq e → FinModEq (e.1.dual, e.2.dual)) ∧
     (∀ {n m : ℕ} (e : LTerm n × LTerm n) (σ : Fin n → LTerm m),
       FinModEq e → FinModEq (e.1.subst σ, e.2.subst σ))) ∧
    -- Part 2: Birkhoff HSP invariance (`HSP(FinMod)` satisfies every identity in `FinModEq`)
    (∀ {n : ℕ} (e : LTerm n × LTerm n), FinModEq e →
      ∀ (ι : Type) (F : ι → Type) [∀ i, Lattice (F i)] [∀ i, IsModularLattice (F i)]
        [∀ i, Fintype (F i)]
        (Q : Type) [Lattice Q] (f : LatticeHom (∀ i, F i) Q) (_ : Function.Surjective f)
        (S : Type) [Lattice S] (g : LatticeHom S Q) (_ : Function.Injective g),
        Satisfies S e) ∧
    -- Part 3: Strict equational hierarchy `LatEq ⊊ ModEq ⊆ FinModEq ⊊ DistEq`
    (ModEq modId ∧ ¬ LatEq modId ∧ DistEq distId ∧ ¬ FinModEq distId) ∧
    -- Part 4: Dedekind's 3-variable collapse (`FinModEq = ModEq`, decided by `Bool` and `M₃`)
    (∀ e : LTerm 3 × LTerm 3,
      (FinModEq e ↔ ModEq e) ∧ (ModEq e ↔ Satisfies Bool e ∧ Satisfies DiamondM3 e)) ∧
    -- Part 5: 2-variable collapse (`LatEq = ModEq = FinModEq = DistEq`, decided by `Bool`)
    (∀ e : LTerm 2 × LTerm 2,
      (LatEq e ↔ ModEq e) ∧ (ModEq e ↔ FinModEq e) ∧
      (FinModEq e ↔ DistEq e) ∧ (DistEq e ↔ Satisfies Bool e)) := by
  sorry

end OMA.S_mo_279800
