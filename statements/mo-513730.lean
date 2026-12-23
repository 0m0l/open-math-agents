import Mathlib.Logic.Basic

namespace OMA.S_mo_513730

/-- Galois group G of the Galois closure of a CM field equipped with its central
    complex-conjugation involution c. -/
structure CMGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  conj : G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one
  conj_ne_one : conj ≠ one
  conj_sq : mul conj conj = one
  conj_comm : ∀ g, mul conj g = mul g conj

/-- Predicate for a subgroup H <= G. -/
def IsSubgroup (G : Type) (M : CMGroup G) (H : G → Prop) : Prop :=
  H M.one ∧ (∀ a b, H a → H b → H (M.mul a b)) ∧ (∀ a, H a → H (M.inv a))

/-- A CM type Phi on the CM field L = M^H lifted to the Galois group G:
    H is a subgroup not containing complex conjugation, Phi is right-H-invariant,
    and Phi partitions G together with c * Phi. -/
def IsCMType (G : Type) (M : CMGroup G) (H : G → Prop) (Φ : G → Prop) : Prop :=
  IsSubgroup G M H ∧
  ¬ H M.conj ∧
  (∀ g h, Φ g → H h → Φ (M.mul g h)) ∧
  (∀ g, (Φ g ∨ Φ (M.mul M.conj g)) ∧ ¬(Φ g ∧ Φ (M.mul M.conj g)))

/-- The reflex subgroup H* = {g in G : g * Phi = Phi}, whose fixed field is the
    reflex field L* of the CM pair (L, Phi). -/
def reflexSubgroup (G : Type) (M : CMGroup G) (Φ : G → Prop) (g : G) : Prop :=
  ∀ x, Φ x ↔ Φ (M.mul g x)

/-- The right stabilizer R(Phi) = {g in G : Phi * g = Phi}. -/
def rightStab (G : Type) (M : CMGroup G) (Φ : G → Prop) (g : G) : Prop :=
  ∀ x, Φ x ↔ Φ (M.mul x g)

/-- The reflex CM type Phi* = Phi^{-1} on the reflex field L* = M^{H*}. -/
def reflexType (G : Type) (M : CMGroup G) (Φ : G → Prop) (g : G) : Prop :=
  Φ (M.inv g)

/-- Primitivity of a CM type (L, Phi): Phi is not inflated from any proper CM subfield,
    equivalently R(Phi) = H. -/
def IsPrimitive (G : Type) (M : CMGroup G) (H : G → Prop) (Φ : G → Prop) : Prop :=
  ∀ g, rightStab G M Φ g ↔ H g

/-- Cyclic quartic Galois group C4 with complex conjugation 2. -/
def c4Group : CMGroup (Fin 4) where
  one := 0
  mul a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by decide)⟩
  inv a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by decide)⟩
  conj := 2
  mul_assoc a b c := by
    cases a; cases b; cases c
    apply Fin.ext; dsimp; omega
  one_mul a := by
    cases a; apply Fin.ext; dsimp; omega
  mul_one a := by
    cases a; apply Fin.ext; dsimp; omega
  inv_mul_cancel a := by
    cases a; apply Fin.ext; dsimp; omega
  mul_inv_cancel a := by
    cases a; apply Fin.ext; dsimp; omega
  conj_ne_one := by decide
  conj_sq := by decide
  conj_comm g := by
    cases g; apply Fin.ext; dsimp; omega

/-- Biquadratic Galois group C2 x C2 with complex conjugation (true, true). -/
def v4Group : CMGroup (Bool × Bool) where
  one := (false, false)
  mul a b := (xor a.1 b.1, xor a.2 b.2)
  inv a := a
  conj := (true, true)
  mul_assoc a b c := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl
  one_mul a := by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_one a := by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  inv_mul_cancel a := by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  mul_inv_cancel a := by
    rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl
  conj_ne_one := by decide
  conj_sq := rfl
  conj_comm g := by
    rcases g with ⟨g1, g2⟩; cases g1 <;> cases g2 <;> rfl

/-- Elements of the dihedral group D4 of order 8 (Galois closure of a non-Galois
    quartic CM field). -/
inductive D4 where
  | e | r | r2 | r3 | s | rs | r2s | r3s
  deriving DecidableEq

/-- Multiplication in D4 = <r, s | r^4 = s^2 = 1, s r = r^3 s>. -/
def d4Mul : D4 → D4 → D4
  | .e, x => x
  | .r, .e => .r | .r, .r => .r2 | .r, .r2 => .r3 | .r, .r3 => .e
  | .r, .s => .rs | .r, .rs => .r2s | .r, .r2s => .r3s | .r, .r3s => .s
  | .r2, .e => .r2 | .r2, .r => .r3 | .r2, .r2 => .e | .r2, .r3 => .r
  | .r2, .s => .r2s | .r2, .rs => .r3s | .r2, .r2s => .s | .r2, .r3s => .rs
  | .r3, .e => .r3 | .r3, .r => .e | .r3, .r2 => .r | .r3, .r3 => .r2
  | .r3, .s => .r3s | .r3, .rs => .s | .r3, .r2s => .rs | .r3, .r3s => .r2s
  | .s, .e => .s | .s, .r => .r3s | .s, .r2 => .r2s | .s, .r3 => .rs
  | .s, .s => .e | .s, .rs => .r3 | .s, .r2s => .r2 | .s, .r3s => .r
  | .rs, .e => .rs | .rs, .r => .s | .rs, .r2 => .r3s | .rs, .r3 => .r2s
  | .rs, .s => .r | .rs, .rs => .e | .rs, .r2s => .r3 | .rs, .r3s => .r2
  | .r2s, .e => .r2s | .r2s, .r => .rs | .r2s, .r2 => .s | .r2s, .r3 => .r3s
  | .r2s, .s => .r2 | .r2s, .rs => .r | .r2s, .r2s => .e | .r2s, .r3s => .r3
  | .r3s, .e => .r3s | .r3s, .r => .r2s | .r3s, .r2 => .rs | .r3s, .r3 => .s
  | .r3s, .s => .r3 | .r3s, .rs => .r2 | .r3s, .r2s => .r | .r3s, .r3s => .e

/-- Inversion in D4. -/
def d4Inv : D4 → D4
  | .e => .e | .r => .r3 | .r2 => .r2 | .r3 => .r
  | .s => .s | .rs => .rs | .r2s => .r2s | .r3s => .r3s

/-- Dihedral CM group D4 with central complex conjugation r^2. -/
def d4Group : CMGroup D4 where
  one := .e
  mul := d4Mul
  inv := d4Inv
  conj := .r2
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl
  conj_ne_one := by decide
  conj_sq := rfl
  conj_comm g := by cases g <;> rfl

/-- Minimal field of definition of a CM abelian variety via Shimura-Taniyama reflex
    theory (mo-513730):
    1. For any CM type (L, Phi) in a Galois closure with group G, the reflex pair
       (L*, Phi*) is a valid CM type, is automatically primitive, and satisfies
       double-reflex duality (H**, Phi**) = (R(Phi), Phi) with H** = H iff primitive.
    2. For any abelian CM field, every primitive CM type is self-reflex (L* = L).
    3. Complete classification of quartic CM fields (g = 2):
       - Cyclic C4: every CM type is primitive and self-reflex (L* = L, deg 4).
       - Biquadratic C2 x C2: every CM type is imprimitive with nontrivial reflex
         stabilizer (imaginary quadratic reflex field L*, deg 2).
       - Non-Galois D4 with H = {e, s}: every CM type is primitive, its reflex
         subgroup is {e, rs} or {e, r^3 s} (non-conjugate to H, so L* != L), and
         double reflex recovers H (L** = L). -/
theorem main :
    (∀ (G : Type) (M : CMGroup G) (H Φ : G → Prop),
      IsCMType G M H Φ →
      IsCMType G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      IsPrimitive G M (reflexSubgroup G M Φ) (reflexType G M Φ) ∧
      (∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ rightStab G M Φ g) ∧
      (∀ g, reflexType G M (reflexType G M Φ) g ↔ Φ g) ∧
      (IsPrimitive G M H Φ ↔ ∀ g, reflexSubgroup G M (reflexType G M Φ) g ↔ H g)) ∧
    (∀ (G : Type) (M : CMGroup G) (H Φ : G → Prop),
      (∀ a b, M.mul a b = M.mul b a) →
      IsCMType G M H Φ →
      IsPrimitive G M H Φ →
      ∀ g, reflexSubgroup G M Φ g ↔ H g) ∧
    (∀ Φ : Fin 4 → Prop,
      IsCMType (Fin 4) c4Group (fun g => g = 0) Φ →
      IsPrimitive (Fin 4) c4Group (fun g => g = 0) Φ ∧
      (∀ g, reflexSubgroup (Fin 4) c4Group Φ g ↔ g = 0)) ∧
    (∀ Φ : Bool × Bool → Prop,
      IsCMType (Bool × Bool) v4Group (fun g => g = (false, false)) Φ →
      ¬ IsPrimitive (Bool × Bool) v4Group (fun g => g = (false, false)) Φ ∧
      ∃ h : Bool × Bool, h ≠ (false, false) ∧ reflexSubgroup (Bool × Bool) v4Group Φ h) ∧
    (∀ Φ : D4 → Prop,
      IsCMType D4 d4Group (fun g => g = .e ∨ g = .s) Φ →
      IsPrimitive D4 d4Group (fun g => g = .e ∨ g = .s) Φ ∧
      ((∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .rs)) ∨
       (∀ g, reflexSubgroup D4 d4Group Φ g ↔ (g = .e ∨ g = .r3s))) ∧
      (∀ x : D4, ¬(∀ g, reflexSubgroup D4 d4Group Φ g ↔
        (d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .e ∨
         d4Group.mul (d4Group.inv x) (d4Group.mul g x) = .s))) ∧
      (∀ g, reflexSubgroup D4 d4Group (reflexType D4 d4Group Φ) g ↔ (g = .e ∨ g = .s))) := by
  sorry

end OMA.S_mo_513730
