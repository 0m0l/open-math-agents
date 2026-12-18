import Mathlib.Logic.Equiv.Defs

/-!
# Schemes and First-Order Logic (`mo-47116`)

MathOverflow 47116 asks how schemes relate to first-order logic:
- Affine schemes correspond to commutative rings (models of a first-order theory),
  and local rings are axiomatized by the coherent first-order geometric sentence
  $(0 \neq 1) \wedge \forall a,\; \mathrm{IsUnit}(a) \vee \mathrm{IsUnit}(1 - a)$.
- As explained in the answer (following Johnstone's *Stone Spaces* and Hakim),
  interpreting this first-order local-ring axiom internally in the category of
  sheaves on a space yields the exact Zariski covering condition of a locally
  ringed space / scheme: for every open $U$ and section $a \in \mathcal{O}(U)$,
  there exist opens $V, W \le U$ with $V \vee W = U$ such that $a|_V$ and
  $(1 - a)|_W$ are invertible.
- Meanwhile, the question also proposes modeling sheaves via a first-order
  language of partial sections (with extension and same-domain relations) and
  asks about unintended non-scheme models.

We formalize the complete logical and sheaf-theoretic picture in **pure
constructive Lean 4** (only `import Mathlib.Logic.Equiv.Defs`, zero `Classical.choice`):
1. **Coherent First-Order Local Ring Equivalence**: `IsLocalFO R` implies that
   the non-units of `R` are closed under addition and contain every proper ideal;
   conversely, when invertibility is decidable, `0 ≠ 1` and additive closure of
   non-units imply `IsLocalFO R`.
2. **Unit-Reflection Descent & Counterexample**: Any ring homomorphism `f : R → S`
   into a local ring that reflects units forces `R` to be local; conversely, the
   projection `π₁ : 𝔽₂ × 𝔽₂ → 𝔽₂` is a ring homomorphism into a local ring that
   fails unit-reflection and has a non-local domain.
3. **Internal Local Ring Object over a Point**: On the 1-point open-set lattice
   `Bool`, a ringed presheaf with trivial empty section `O(false) = Unit` is an
   internal local ring object iff its global-section ring `O(true)` satisfies
   `IsLocalFO`.
4. **Non-Local Global Sections Positive Witness (`Spec(𝔽₂ × 𝔽₂)`)**: The
   structure sheaf of `Spec(𝔽₂ × 𝔽₂)` on the 2-point discrete lattice
   `Bool × Bool` IS an internal local ring object, even though its global
   sections `𝔽₂ × 𝔽₂` are NOT a local ring.
5. **Partial-Section First-Order Structure & Unintended Non-Scheme Witness**:
   Every ringed presheaf canonically induces a partial-section model with a
   preorder `secExtends` and equivalence relation `secSameDom`; yet the 1-point
   ringed space with stalk `𝔽₂ × 𝔽₂` yields a valid partial-section model that
   fails `IsInternalLocal` (an unintended non-locally-ringed model).
-/

namespace OMA.S_mo_47116

/-! ### 1. Minimal Commutative Rings, Units, Ideals, and First-Order Local Rings -/

/-- Minimal commutative ring structure on `R`. -/
structure CRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_comm : ∀ x y, mul x y = mul y x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

/-- Unital ring homomorphism. -/
structure CRingHom {A B : Type} (rA : CRing A) (rB : CRing B) where
  toFun : A → B
  map_zero : toFun rA.zero = rB.zero
  map_one : toFun rA.one = rB.one
  map_add : ∀ x y, toFun (rA.add x y) = rB.add (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (rA.mul x y) = rB.mul (toFun x) (toFun y)

/-- Invertibility (unit predicate) in a commutative ring. -/
def IsUnit {R : Type} (rR : CRing R) (a : R) : Prop :=
  ∃ b : R, rR.mul a b = rR.one

/-- Coherent first-order geometric axiom of a local ring:
`0 ≠ 1` and `∀ a, IsUnit a ∨ IsUnit (1 - a)`. -/
def IsLocalFO {R : Type} (rR : CRing R) : Prop :=
  rR.zero ≠ rR.one ∧
  ∀ a : R, IsUnit rR a ∨ IsUnit rR (rR.add rR.one (rR.neg a))

/-- A proper ideal of `R`. -/
def IsProperIdeal {R : Type} (rR : CRing R) (I : R → Prop) : Prop :=
  I rR.zero ∧
  (∀ x y, I x → I y → I (rR.add x y)) ∧
  (∀ r x, I x → I (rR.mul r x)) ∧
  ¬ I rR.one

/-- Additive closure of non-units (characterizing a unique maximal ideal). -/
def NonUnitsAddClosed {R : Type} (rR : CRing R) : Prop :=
  ∀ x y : R, ¬ IsUnit rR x → ¬ IsUnit rR y → ¬ IsUnit rR (rR.add x y)

/-- Unit-reflection property of a local ring homomorphism. -/
def ReflectsUnits {A B : Type} {rA : CRing A} {rB : CRing B}
    (f : CRingHom rA rB) : Prop :=
  ∀ a : A, IsUnit rB (f.toFun a) → IsUnit rA a

/-! ### 2. Bounded Lattice of Opens, Ringed Presheaves, and Internal Local Ring Objects -/

/-- Bounded join-semilattice of open sets (sufficient for the coherent Zariski axiom). -/
structure OpenLattice (Ω : Type) where
  le : Ω → Ω → Prop
  bot : Ω
  top : Ω
  join : Ω → Ω → Ω
  le_refl : ∀ U, le U U
  le_trans : ∀ {U V W}, le U V → le V W → le U W
  bot_le : ∀ U, le bot U
  le_top : ∀ U, le U top
  le_join_left : ∀ U V, le U (join U V)
  le_join_right : ∀ U V, le V (join U V)

/-- A ringed presheaf (contravariant functor of commutative rings) on an `OpenLattice Ω`. -/
structure RingedPresheaf {Ω : Type} (L : OpenLattice Ω) where
  sec : Ω → Type
  ring : ∀ U : Ω, CRing (sec U)
  res : ∀ {U V : Ω}, L.le V U → CRingHom (ring U) (ring V)
  res_id : ∀ (U : Ω) (s : sec U), (res (L.le_refl U)).toFun s = s
  res_comp : ∀ {U V W : Ω} (hWV : L.le W V) (hVU : L.le V U) (s : sec U),
    (res hWV).toFun ((res hVU).toFun s) = (res (L.le_trans hWV hVU)).toFun s

/-- Internal interpretation of the coherent first-order local-ring axiom
in a ringed presheaf (Johnstone / Hakim Zariski covering condition):
(1) `0 ≠ 1` on every non-bottom open (equivalently `0 = 1` only at `bot`), and
(2) for every open `U` and section `a ∈ O(U)`, there exist `V, W ≤ U` covering `U`
    (`V ∨ W = U`) such that `a|_V` and `(1 - a)|_W` are invertible. -/
def IsInternalLocal {Ω : Type} {L : OpenLattice Ω} (O : RingedPresheaf L) : Prop :=
  (∀ U : Ω, (O.ring U).zero = (O.ring U).one → U = L.bot) ∧
  ∀ (U : Ω) (a : O.sec U),
    ∃ (V W : Ω) (hVU : L.le V U) (hWU : L.le W U),
      L.join V W = U ∧
      IsUnit (O.ring V) ((O.res hVU).toFun a) ∧
      IsUnit (O.ring W)
        ((O.res hWU).toFun ((O.ring U).add (O.ring U).one ((O.ring U).neg a)))

/-! ### 3. Partial-Section First-Order Structure (Question's Language) -/

/-- Carrier of partial sections `Σ U : Ω, O.sec U`. -/
structure PartialSec {Ω : Type} {L : OpenLattice Ω} (O : RingedPresheaf L) where
  dom : Ω
  val : O.sec dom

/-- Extension relation: section `s` extends section `t` if `t.dom ≤ s.dom`
and `s` restricts to `t`. -/
def secExtends {Ω : Type} {L : OpenLattice Ω} {O : RingedPresheaf L}
    (s t : PartialSec O) : Prop :=
  ∃ h : L.le t.dom s.dom, (O.res h).toFun s.val = t.val

/-- Same-domain relation on partial sections. -/
def secSameDom {Ω : Type} {L : OpenLattice Ω} {O : RingedPresheaf L}
    (s t : PartialSec O) : Prop :=
  s.dom = t.dom

/-! ### 4. Concrete Rings (`Unit`, `𝔽₂`, `𝔽₂ × 𝔽₂`) and Sheaf Witnesses -/

/-- The zero ring on `Unit`. -/
def unitRing : CRing Unit where
  zero := ()
  one := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  mul := fun _ _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  add_left_neg := fun _ => rfl
  mul_assoc := fun _ _ _ => rfl
  one_mul := fun _ => rfl
  mul_comm := fun _ _ => rfl
  left_distrib := fun _ _ _ => rfl

/-- The field `𝔽₂` on `Bool` (`xor` = addition, `and` = multiplication). -/
def f2Ring : CRing Bool where
  zero := false
  one := true
  add := xor
  neg := id
  mul := and
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

/-- The product ring `𝔽₂ × 𝔽₂` on `Bool × Bool`. -/
def f2ProdRing : CRing (Bool × Bool) where
  zero := (false, false)
  one := (true, true)
  add := fun p q => (xor p.1 q.1, xor p.2 q.2)
  neg := id
  mul := fun p q => (and p.1 q.1, and p.2 q.2)
  add_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl
  zero_add := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  add_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
  add_left_neg := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  mul_assoc := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl
  one_mul := fun ⟨a, b⟩ => by cases a <;> cases b <;> rfl
  mul_comm := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
  left_distrib := fun ⟨a1, b1⟩ ⟨a2, b2⟩ ⟨a3, b3⟩ => by
    cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> rfl

/-- First projection `π₁ : 𝔽₂ × 𝔽₂ → 𝔽₂`. -/
def proj1F2 : CRingHom f2ProdRing f2Ring where
  toFun := Prod.fst
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl

/-- Open-set lattice of the 1-point space (`Bool`: `false = ∅`, `true = {*}`). -/
def pointLattice : OpenLattice Bool where
  le := fun a b => a = false ∨ b = true
  bot := false
  top := true
  join := or
  le_refl := by decide
  le_trans := by decide
  bot_le := by decide
  le_top := by decide
  le_join_left := by decide
  le_join_right := by decide

/-- Ringed space over a point with stalk `R`. -/
def pointPresheaf {R : Type} (rR : CRing R) : RingedPresheaf pointLattice where
  sec := fun | false => Unit | true => R
  ring := fun | false => unitRing | true => rR
  res := fun {U V} h =>
    match U, V, h with
    | false, false, _ =>
        { toFun := id, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | true, false, _ =>
        { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | true, true, _ =>
        { toFun := id, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | false, true, h => False.elim (by cases h with | inl h1 => exact Bool.noConfusion h1 | inr h2 => exact Bool.noConfusion h2)
  res_id := fun U s => by cases U <;> rfl
  res_comp := fun {U V W} hWV hVU s => by
    cases U <;> cases V <;> cases W
    · rfl
    · cases hWV with | inl h => cases h | inr h => cases h
    · cases hVU with | inl h => cases h | inr h => cases h
    · cases hVU with | inl h => cases h | inr h => cases h
    · rfl
    · cases hWV with | inl h => cases h | inr h => cases h
    · rfl
    · rfl

/-- Open-set lattice of the 2-point discrete space `Spec(𝔽₂ × 𝔽₂)` on `Bool × Bool`. -/
def twoPtLattice : OpenLattice (Bool × Bool) where
  le := fun u v => (u.1 = true → v.1 = true) ∧ (u.2 = true → v.2 = true)
  bot := (false, false)
  top := (true, true)
  join := fun u v => (or u.1 v.1, or u.2 v.2)
  le_refl := fun _ => ⟨id, id⟩
  le_trans := fun h1 h2 => ⟨fun h => h2.1 (h1.1 h), fun h => h2.2 (h1.2 h)⟩
  bot_le := fun _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩
  le_top := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩
  le_join_left := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide
  le_join_right := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-- Carrier of sections of `Spec(𝔽₂ × 𝔽₂)` over `Bool × Bool`. -/
def spec2Sec : Bool × Bool → Type
  | (false, false) => Unit
  | (true, false)  => Bool
  | (false, true)  => Bool
  | (true, true)   => Bool × Bool

/-- Ring structure on each open of `Spec(𝔽₂ × 𝔽₂)`. -/
def spec2Ring : ∀ U : Bool × Bool, CRing (spec2Sec U)
  | (false, false) => unitRing
  | (true, false)  => f2Ring
  | (false, true)  => f2Ring
  | (true, true)   => f2ProdRing

/-- Structure sheaf of the affine scheme `Spec(𝔽₂ × 𝔽₂)` on `Bool × Bool`. -/
def spec2Sheaf : RingedPresheaf twoPtLattice where
  sec := spec2Sec
  ring := spec2Ring
  res := fun {U V} h =>
    match U, V, h with
    | (false, false), (false, false), _ =>
        { toFun := id, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (true, false), (false, false), _ =>
        { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (true, false), (true, false), _ =>
        { toFun := id, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (false, true), (false, false), _ =>
        { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (false, true), (false, true), _ =>
        { toFun := id, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (true, true), (false, false), _ =>
        { toFun := fun _ => (), map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (true, true), (true, false), _ => proj1F2
    | (true, true), (false, true), _ =>
        { toFun := Prod.snd, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (true, true), (true, true), _ =>
        { toFun := id, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
    | (false, false), (true, false), h => absurd (h.1 rfl) (by decide)
    | (false, false), (false, true), h => absurd (h.2 rfl) (by decide)
    | (false, false), (true, true), h  => absurd (h.1 rfl) (by decide)
    | (true, false), (false, true), h  => absurd (h.2 rfl) (by decide)
    | (true, false), (true, true), h   => absurd (h.2 rfl) (by decide)
    | (false, true), (true, false), h  => absurd (h.1 rfl) (by decide)
    | (false, true), (true, true), h   => absurd (h.1 rfl) (by decide)
  res_id := fun U s => by rcases U with ⟨a, b⟩; cases a <;> cases b <;> rfl
  res_comp := fun {U V W} hWV hVU s => by
    rcases U with ⟨u1, u2⟩; rcases V with ⟨v1, v2⟩; rcases W with ⟨w1, w2⟩
    cases u1 <;> cases u2 <;> cases v1 <;> cases v2 <;> cases w1 <;> cases w2 <;>
      first
      | rfl
      | exact absurd (hVU.1 rfl) (by decide)
      | exact absurd (hVU.2 rfl) (by decide)
      | exact absurd (hWV.1 rfl) (by decide)
      | exact absurd (hWV.2 rfl) (by decide)

/-! ### Main Theorem (`OMA.S_mo_47116.main`) -/

/-- Complete constructive characterization of coherent first-order local rings,
internal local ring objects in ringed presheaves, and partial-section models
(`mo-47116`). -/
theorem main :
    -- (1) Coherent first-order local ring characterization:
    --     `IsLocalFO` implies `0 ≠ 1`, additive closure of non-units, and every
    --     proper ideal is contained in non-units; conversely, with decidable units,
    --     `0 ≠ 1` and additive closure of non-units imply `IsLocalFO`.
    ((∀ {R : Type} (rR : CRing R),
        IsLocalFO rR →
          rR.zero ≠ rR.one ∧ NonUnitsAddClosed rR ∧
          ∀ (I : R → Prop), IsProperIdeal rR I → ∀ x : R, I x → ¬ IsUnit rR x) ∧
     (∀ {R : Type} (rR : CRing R),
        (∀ a : R, IsUnit rR a ∨ ¬ IsUnit rR a) →
        rR.zero ≠ rR.one → NonUnitsAddClosed rR → IsLocalFO rR)) ∧
    -- (2) Unit-reflection descent & counterexample:
    --     unit-reflecting ring hom into a local ring forces domain to be local,
    --     while `proj1F2 : 𝔽₂ × 𝔽₂ → 𝔽₂` fails unit-reflection and has non-local domain.
    ((∀ {A B : Type} (rA : CRing A) (rB : CRing B) (f : CRingHom rA rB),
        ReflectsUnits f → IsLocalFO rB → IsLocalFO rA) ∧
     (IsLocalFO f2Ring ∧ ¬ ReflectsUnits proj1F2 ∧ ¬ IsLocalFO f2ProdRing)) ∧
    -- (3) Internal local ring object over a point:
    --     `pointPresheaf rR` is internally local iff `rR` satisfies `IsLocalFO`.
    (∀ {R : Type} (rR : CRing R),
      IsInternalLocal (pointPresheaf rR) ↔ IsLocalFO rR) ∧
    -- (4) Scheme positive witness: `spec2Sheaf` (structure sheaf of `Spec(𝔽₂ × 𝔽₂)`)
    --     IS an internal local ring object, yet its global sections `𝔽₂ × 𝔽₂`
    --     are NOT a local ring.
    (IsInternalLocal spec2Sheaf ∧ ¬ IsLocalFO (spec2Sheaf.ring twoPtLattice.top)) ∧
    -- (5) Partial-section first-order model & unintended non-scheme witness:
    --     for every ringed presheaf, `secExtends` is a preorder and `secSameDom`
    --     is an equivalence relation; yet `pointPresheaf f2ProdRing` is a valid
    --     ringed-space / partial-section model that fails `IsInternalLocal`.
    ((∀ {Ω : Type} (L : OpenLattice Ω) (O : RingedPresheaf L),
        (∀ s : PartialSec O, secExtends s s) ∧
        (∀ s t u : PartialSec O, secExtends s t → secExtends t u → secExtends s u) ∧
        (∀ s : PartialSec O, secSameDom s s) ∧
        (∀ s t : PartialSec O, secSameDom s t → secSameDom t s) ∧
        (∀ s t u : PartialSec O, secSameDom s t → secSameDom t u → secSameDom s u)) ∧
     ¬ IsInternalLocal (pointPresheaf f2ProdRing)) := by
  sorry

end OMA.S_mo_47116
