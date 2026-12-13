import Mathlib.Logic.Equiv.Defs

/-!
MO-83944: Enriched categories: metric spaces, monoidal endofunctors and Lipschitz-continuous maps.
https://mathoverflow.net/questions/83944
-/

namespace OMA.S_mo_83944

structure CommQuantale where
  V : Type
  le : V → V → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  mul : V → V → V
  unit : V
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  mul_unit_left : ∀ a, mul unit a = a
  mul_mono : ∀ {a b c d}, le a b → le c d → le (mul a c) (mul b d)
  le_unit : ∀ a, le a unit
  sInf : (V → Prop) → V
  sInf_le : ∀ {S : V → Prop} {a}, S a → le (sInf S) a
  le_sInf : ∀ {S : V → Prop} {b}, (∀ a, S a → le b a) → le b (sInf S)

structure VSpace (Q : CommQuantale) where
  X : Type
  d : X → X → Q.V
  d_refl : ∀ x, Q.le Q.unit (d x x)
  d_trans : ∀ x y z, Q.le (Q.mul (d x y) (d y z)) (d x z)

structure LaxMonEndo (Q : CommQuantale) where
  fn : Q.V → Q.V
  mono : ∀ {a b}, Q.le a b → Q.le (fn a) (fn b)
  lax_unit : Q.le Q.unit (fn Q.unit)
  lax_mul : ∀ a b, Q.le (Q.mul (fn a) (fn b)) (fn (Q.mul a b))

def idEndo (Q : CommQuantale) : LaxMonEndo Q where
  fn a := a
  mono h := h
  lax_unit := Q.le_refl Q.unit
  lax_mul a b := Q.le_refl (Q.mul a b)

def compEndo {Q : CommQuantale} (lam mu : LaxMonEndo Q) : LaxMonEndo Q where
  fn a := lam.fn (mu.fn a)
  mono h := lam.mono (mu.mono h)
  lax_unit := Q.le_trans lam.lax_unit (lam.mono mu.lax_unit)
  lax_mul a b := Q.le_trans (lam.lax_mul (mu.fn a) (mu.fn b)) (lam.mono (mu.lax_mul a b))

def pushSpace {Q : CommQuantale} (lam : LaxMonEndo Q) (Y : VSpace Q) : VSpace Q where
  X := Y.X
  d y₁ y₂ := lam.fn (Y.d y₁ y₂)
  d_refl y := Q.le_trans lam.lax_unit (lam.mono (Y.d_refl y))
  d_trans x y z := Q.le_trans (lam.lax_mul (Y.d x y) (Y.d y z)) (lam.mono (Y.d_trans x y z))

def IsLip {Q : CommQuantale} (lam : LaxMonEndo Q) (X Y : VSpace Q) (f : X.X → Y.X) : Prop :=
  ∀ x₁ x₂, Q.le (X.d x₁ x₂) ((pushSpace lam Y).d (f x₁) (f x₂))

def lipSpace {Q : CommQuantale} (mu : LaxMonEndo Q) (Y Z : VSpace Q) : VSpace Q where
  X := {h : Y.X → Z.X // IsLip mu Y Z h}
  d h₁ h₂ := Q.sInf (fun v => ∃ y : Y.X, v = Z.d (h₁.1 y) (h₂.1 y))
  d_refl h := Q.le_sInf (fun _ ⟨y, hv⟩ => by subst hv; exact Z.d_refl (h.1 y))
  d_trans h₁ h₂ h₃ := Q.le_sInf (fun _ ⟨y, hv⟩ => by
    subst hv
    exact Q.le_trans (Q.mul_mono (Q.sInf_le ⟨y, rfl⟩) (Q.sInf_le ⟨y, rfl⟩))
      (Z.d_trans (h₁.1 y) (h₂.1 y) (h₃.1 y)))

structure LaxLeftAdj {Q : CommQuantale} (lam : LaxMonEndo Q) where
  adj : LaxMonEndo Q
  iff_le : ∀ a b, Q.le (adj.fn a) b ↔ Q.le a (lam.fn b)

def idLaxLeftAdj (Q : CommQuantale) : LaxLeftAdj (idEndo Q) where
  adj := idEndo Q
  iff_le _ _ := Iff.rfl

def twistedTensor {Q : CommQuantale} {lam mu : LaxMonEndo Q}
    (X Y : VSpace Q) (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) : VSpace Q where
  X := X.X × Y.X
  d p q := Q.mul (hlam.adj.fn (X.d p.1 q.1)) (hmu.adj.fn (Y.d p.2 q.2))
  d_refl p := by
    have h1 := Q.le_trans hlam.adj.lax_unit (hlam.adj.mono (X.d_refl p.1))
    have h2 := Q.le_trans hmu.adj.lax_unit (hmu.adj.mono (Y.d_refl p.2))
    have h3 := Q.mul_mono h1 h2
    rw [Q.mul_unit_left] at h3
    exact h3
  d_trans p q r := by
    have h1 := Q.le_trans (hlam.adj.lax_mul (X.d p.1 q.1) (X.d q.1 r.1))
      (hlam.adj.mono (X.d_trans p.1 q.1 r.1))
    have h2 := Q.le_trans (hmu.adj.lax_mul (Y.d p.2 q.2) (Y.d q.2 r.2))
      (hmu.adj.mono (Y.d_trans p.2 q.2 r.2))
    have h3 := Q.mul_mono h1 h2
    have hrearr :
        Q.mul (Q.mul (hlam.adj.fn (X.d p.1 q.1)) (hmu.adj.fn (Y.d p.2 q.2)))
          (Q.mul (hlam.adj.fn (X.d q.1 r.1)) (hmu.adj.fn (Y.d q.2 r.2))) =
        Q.mul (Q.mul (hlam.adj.fn (X.d p.1 q.1)) (hlam.adj.fn (X.d q.1 r.1)))
          (Q.mul (hmu.adj.fn (Y.d p.2 q.2)) (hmu.adj.fn (Y.d q.2 r.2))) := by
      rw [Q.mul_assoc, ← Q.mul_assoc (hmu.adj.fn (Y.d p.2 q.2)),
          Q.mul_comm (hmu.adj.fn (Y.d p.2 q.2)), Q.mul_assoc, ← Q.mul_assoc]
    rw [hrearr]
    exact h3

def natInfLe : Option Nat → Option Nat → Prop
  | none, _ => True
  | some _, none => False
  | some a, some b => b ≤ a

def natInfMul : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a + b)
  | _, _ => none

def natInfBounded (S : Option Nat → Prop) : Prop :=
  ∃ n : Nat, ∀ a, S a → natInfLe (some n) a

noncomputable def natInfSInf (S : Option Nat → Prop) : Option Nat :=
  open Classical in
  if h : ∃ m : Nat, (∀ a, S a → natInfLe (some m) a) ∧
      (∀ k : Nat, (∀ a, S a → natInfLe (some k) a) → m ≤ k)
  then some (Classical.choose h)
  else none

def ceilDivOpt (k : Nat) : Option Nat → Option Nat
  | none => none
  | some n => some ((n + k - 1) / k)

def mulOpt (k : Nat) : Option Nat → Option Nat
  | none => none
  | some n => some (k * n)

theorem main :
    (∀ {Q : CommQuantale} {lam mu : LaxMonEndo Q} {X Y Z : VSpace Q}
      {f : X.X → Y.X} {g : Y.X → Z.X},
      IsLip lam X Y f → IsLip mu Y Z g → IsLip (compEndo lam mu) X Z (fun x => g (f x))) ∧
    (∀ {Q : CommQuantale} {lam mu : LaxMonEndo Q}
      (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) (X Y Z : VSpace Q),
      Nonempty (
        {f : X.X × Y.X → Z.X // IsLip (idEndo Q) (twistedTensor X Y hlam hmu) Z f} ≃
        {g : X.X → {h : Y.X → Z.X // IsLip mu Y Z h} // IsLip lam X (lipSpace mu Y Z) g})) ∧
    (∀ {Q : CommQuantale} {lam mu nu : LaxMonEndo Q}
      (hlam : LaxLeftAdj lam) (hmu : LaxLeftAdj mu) (hnu : LaxLeftAdj nu) (X Y Z : VSpace Q)
      (p q : (X.X × Y.X) × Z.X),
      (twistedTensor (twistedTensor X Y hlam hmu) Z (idLaxLeftAdj Q) hnu).d p q =
      (twistedTensor X (twistedTensor Y Z hmu hnu) hlam (idLaxLeftAdj Q)).d
        (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2))) ∧
    (∃ (Q : CommQuantale) (hV : Q.V = Option Nat),
      (∀ a b, Q.le a b ↔ natInfLe (cast hV a) (cast hV b)) ∧
      (∀ k : Nat, 0 < k →
        ∃ (lam : LaxMonEndo Q) (hlam : LaxLeftAdj lam),
          (∀ a, cast hV (lam.fn a) = ceilDivOpt k (cast hV a)) ∧
          (∀ a, cast hV (hlam.adj.fn a) = mulOpt k (cast hV a)))) := by
  sorry

end OMA.S_mo_83944
