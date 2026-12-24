import Mathlib.Logic.Basic

/-!
# MathOverflow 196016: Turning Left Modules into Right Modules over a Homotopy Gerstenhaber Algebra

Over `𝔽₂ = ℤ/2ℤ` (characteristic 2, eliminating all Koszul signs), a homotopy Gerstenhaber algebra
(hGa / `E₂`-algebra model) is a dg-algebra `(A, d, ·, 1)` equipped with a brace / `∪₁`-product
satisfying homotopy commutativity `d(a ∪₁ b) + (da) ∪₁ b + a ∪₁ (db) = ab + ba` and the Hirsch
derivation formula `(ab) ∪₁ c = a(b ∪₁ c) + (a ∪₁ c)b`.

We formalize how `∪₁` turns left `A`-modules into homotopy-right `A`-modules (and strict right
`H_*(A)`-modules on homology, enabling module structures on balanced tensor products / `Tor`):

1. **Chain-Level Homotopy-Right Module Structure from `∪₁`**:
   For any left dg-`A`-module `M` over a homotopy Gerstenhaber algebra `A`, the transposed action
   `m ◁ a := a · m` and associator homotopy `h(m, a, b) := (a ∪₁ b) · m` satisfy `m ◁ 1 = m` and
   the exact homotopy-right associativity identity
   `d_M(h(m, a, b)) + h(d_M m, a, b) + h(m, d_A a, b) + h(m, a, d_A b) = m ◁ (ab) + (m ◁ a) ◁ b`.
2. **Strict Commutativity of `H_*(A)` & Induced Right `H_*(A)`-Module on `H_*(M)`**:
   For all cycles `a, b ∈ ker d_A` and `m ∈ ker d_M`, `ab ~ ba` in `H_*(A)` and
   `(m ◁ a) ◁ b ~ m ◁ (ab)` in `H_*(M)` (modulo `im d_M`), with `HomEq` preserved by `rightAct`.
3. **Hirsch Higher Coherence & Bimodule Compatibility for `Tor`**:
   The Hirsch formula yields the chain-level associator-derivation identity
   `h(m, ab, c) = a · h(m, b, c) + h(b · m, a, c)`, and on homology `(a · m) ◁ c ~ a · (m ◁ c)`
   for all cycles `a, c ∈ ker d_A`, `m ∈ ker d_M`.
4. **Explicit Non-Commutative 5D Homotopy Gerstenhaber Algebra Witness over `𝔽₂`**:
   On `Vec5` (basis `{1, x, y, z, w}` with `x·y = z ≠ 0 = y·x`, `d(w) = z`,
   `x ∪₁ y = y ∪₁ x = w`), we exhibit a strictly non-commutative dg-algebra satisfying both
   `cup1_comm_htpy` and `hirsch`, where naive transposed right action fails strict associativity
   (`(1 ◁ x) ◁ y ≠ 1 ◁ (xy)`) yet satisfies exact homotopy associativity with witness
   `h(1, x, y) = w` (`d(w) = z`).
-/

namespace OMA.S_mo_196016

/-- `𝔽₂`-vector space data (abelian group of exponent 2: `x + x = 0`). -/
structure F2VecData (V : Type) where
  zero : V
  add : V → V → V
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_self : ∀ x, add x x = zero

/-- Differential graded algebra over `𝔽₂`. -/
structure DGAlgF2 (A : Type) extends F2VecData A where
  one : A
  mul : A → A → A
  d : A → A
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  d_add : ∀ a b, d (add a b) = add (d a) (d b)
  d_sq : ∀ a, d (d a) = zero
  d_mul : ∀ a b, d (mul a b) = add (mul (d a) b) (mul a (d b))

/-- Homotopy Gerstenhaber algebra over `𝔽₂`: a `DGAlgF2` with a `∪₁` product obeying homotopy
commutativity and the Hirsch formula. -/
structure HomotopyGAlgF2 (A : Type) extends DGAlgF2 A where
  cup1 : A → A → A
  cup1_add_left : ∀ a b c, cup1 (add a b) c = add (cup1 a c) (cup1 b c)
  cup1_add_right : ∀ a b c, cup1 a (add b c) = add (cup1 a b) (cup1 a c)
  cup1_comm_htpy : ∀ a b,
    add (d (cup1 a b)) (add (cup1 (d a) b) (cup1 a (d b))) = add (mul a b) (mul b a)
  hirsch : ∀ a b c,
    cup1 (mul a b) c = add (mul a (cup1 b c)) (mul (cup1 a c) b)

/-- Left dg-module `M` over a dg-algebra `A`. -/
structure LeftDGModF2 {A : Type} (alg : DGAlgF2 A) (M : Type) extends F2VecData M where
  act : A → M → M
  dM : M → M
  act_one : ∀ m, act alg.one m = m
  act_mul : ∀ a b m, act (alg.mul a b) m = act a (act b m)
  act_add_left : ∀ a b m, act (alg.add a b) m = add (act a m) (act b m)
  act_add_right : ∀ a m n, act a (add m n) = add (act a m) (act a n)
  dM_add : ∀ m n, dM (add m n) = add (dM m) (dM n)
  dM_sq : ∀ m, dM (dM m) = zero
  dM_act : ∀ a m, dM (act a m) = add (act (alg.d a) m) (act a (dM m))

/-- Homology equivalence `x ~ y` in a dg-vector space over `𝔽₂`: `x + y ∈ im d`. -/
def HomEq {V : Type} (Vdata : F2VecData V) (d : V → V) (x y : V) : Prop :=
  ∃ z : V, Vdata.add x y = d z

/-- Transposed right action `m ◁ a := a · m` on a left dg-module. -/
def rightAct {A M : Type} {alg : DGAlgF2 A} (mod : LeftDGModF2 alg M) (m : M) (a : A) : M :=
  mod.act a m

/-- Associativity homotopy `h(m, a, b) := (a ∪₁ b) · m` making `M` a homotopy-right module. -/
def rightAssocHtpy {A M : Type} {H : HomotopyGAlgF2 A} (mod : LeftDGModF2 H.toDGAlgF2 M)
    (m : M) (a b : A) : M :=
  mod.act (H.cup1 a b) m

/-- Regular left dg-module of any `DGAlgF2 A` over itself. -/
def regularLeftMod {A : Type} (alg : DGAlgF2 A) : LeftDGModF2 alg A where
  zero := alg.zero
  add := alg.add
  add_assoc := alg.add_assoc
  zero_add := alg.zero_add
  add_comm := alg.add_comm
  add_self := alg.add_self
  act := alg.mul
  dM := alg.d
  act_one := alg.one_mul
  act_mul := alg.mul_assoc
  act_add_left := alg.right_distrib
  act_add_right := alg.left_distrib
  dM_add := alg.d_add
  dM_sq := alg.d_sq
  dM_act := alg.d_mul

/-- 5-dimensional vector space over `𝔽₂` with basis `{1, x, y, z, w}`. -/
structure Vec5 where
  u : Bool
  x : Bool
  y : Bool
  z : Bool
  w : Bool

/-- 5D non-commutative homotopy Gerstenhaber algebra over `𝔽₂` on `Vec5`
with `x·y = z`, `y·x = 0`, `d(w) = z`, and `x ∪₁ y = y ∪₁ x = w`. -/
def witnessHGA : HomotopyGAlgF2 Vec5 where
  zero := ⟨false, false, false, false, false⟩
  add a b := ⟨xor a.u b.u, xor a.x b.x, xor a.y b.y, xor a.z b.z, xor a.w b.w⟩
  add_assoc := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, bz, bw⟩ ⟨cu, cx, cy, cz, cw⟩
    congr 1
    · cases au <;> cases bu <;> cases cu <;> rfl
    · cases ax <;> cases bx <;> cases cx <;> rfl
    · cases ay <;> cases by_ <;> cases cy <;> rfl
    · cases az <;> cases bz <;> cases cz <;> rfl
    · cases aw <;> cases bw <;> cases cw <;> rfl
  zero_add := by
    rintro ⟨au, ax, ay, az, aw⟩
    congr 1
    · cases au <;> rfl
    · cases ax <;> rfl
    · cases ay <;> rfl
    · cases az <;> rfl
    · cases aw <;> rfl
  add_comm := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, bz, bw⟩
    congr 1
    · cases au <;> cases bu <;> rfl
    · cases ax <;> cases bx <;> rfl
    · cases ay <;> cases by_ <;> rfl
    · cases az <;> cases bz <;> rfl
    · cases aw <;> cases bw <;> rfl
  add_self := by
    rintro ⟨au, ax, ay, az, aw⟩
    congr 1
    · cases au <;> rfl
    · cases ax <;> rfl
    · cases ay <;> rfl
    · cases az <;> rfl
    · cases aw <;> rfl
  one := ⟨true, false, false, false, false⟩
  mul a b :=
    ⟨a.u && b.u,
     xor (a.u && b.x) (a.x && b.u),
     xor (a.u && b.y) (a.y && b.u),
     xor (xor (a.u && b.z) (a.z && b.u)) (a.x && b.y),
     xor (a.u && b.w) (a.w && b.u)⟩
  d a := ⟨false, false, false, a.w, false⟩
  mul_assoc := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, bz, bw⟩ ⟨cu, cx, cy, cz, cw⟩
    congr 1
    · cases au <;> cases bu <;> cases cu <;> rfl
    · cases au <;> cases ax <;> cases bu <;> cases bx <;> cases cu <;> cases cx <;> rfl
    · cases au <;> cases ay <;> cases bu <;> cases by_ <;> cases cu <;> cases cy <;> rfl
    · cases au <;> cases ax <;> cases az <;> cases bu <;> cases bx <;> cases by_ <;>
        cases bz <;> cases cu <;> cases cy <;> cases cz <;> rfl
    · cases au <;> cases aw <;> cases bu <;> cases bw <;> cases cu <;> cases cw <;> rfl
  one_mul := by
    rintro ⟨au, ax, ay, az, aw⟩
    congr 1
    · cases ax <;> rfl
    · cases ay <;> rfl
    · cases az <;> rfl
    · cases aw <;> rfl
  mul_one := by
    rintro ⟨au, ax, ay, az, aw⟩
    congr 1
    · cases au <;> rfl
    · cases au <;> cases ax <;> rfl
    · cases au <;> cases ay <;> rfl
    · cases au <;> cases ax <;> cases az <;> rfl
    · cases au <;> cases aw <;> rfl
  left_distrib := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, bz, bw⟩ ⟨cu, cx, cy, cz, cw⟩
    congr 1
    · cases au <;> cases bu <;> cases cu <;> rfl
    · cases au <;> cases ax <;> cases bu <;> cases bx <;> cases cu <;> cases cx <;> rfl
    · cases au <;> cases ay <;> cases bu <;> cases by_ <;> cases cu <;> cases cy <;> rfl
    · cases au <;> cases ax <;> cases az <;> cases bu <;> cases by_ <;> cases bz <;>
        cases cu <;> cases cy <;> cases cz <;> rfl
    · cases au <;> cases aw <;> cases bu <;> cases bw <;> cases cu <;> cases cw <;> rfl
  right_distrib := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, bz, bw⟩ ⟨cu, cx, cy, cz, cw⟩
    congr 1
    · cases au <;> cases bu <;> cases cu <;> rfl
    · cases au <;> cases ax <;> cases bu <;> cases bx <;> cases cu <;> cases cx <;> rfl
    · cases au <;> cases ay <;> cases bu <;> cases by_ <;> cases cu <;> cases cy <;> rfl
    · cases au <;> cases ax <;> cases az <;> cases bu <;> cases bx <;> cases bz <;>
        cases cu <;> cases cy <;> cases cz <;> rfl
    · cases au <;> cases aw <;> cases bu <;> cases bw <;> cases cu <;> cases cw <;> rfl
  d_add := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩
    rfl
  d_sq := by
    rintro ⟨_, _, _, _, _⟩
    rfl
  d_mul := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, _, _, _, bw⟩
    congr 1
    · cases au <;> rfl
    · cases au <;> cases ax <;> rfl
    · cases au <;> cases ay <;> rfl
    · cases au <;> cases ax <;> cases az <;> cases aw <;> cases bu <;> cases bw <;> rfl
    · cases au <;> cases aw <;> rfl
  cup1 a b := ⟨false, false, false, false, xor (a.x && b.y) (a.y && b.x)⟩
  cup1_add_left := by
    rintro ⟨_, ax, ay, _, _⟩ ⟨_, bx, by_, _, _⟩ ⟨_, cx, cy, _, _⟩
    congr 1
    cases ax <;> cases ay <;> cases bx <;> cases by_ <;> cases cx <;> cases cy <;> rfl
  cup1_add_right := by
    rintro ⟨_, ax, ay, _, _⟩ ⟨_, bx, by_, _, _⟩ ⟨_, cx, cy, _, _⟩
    congr 1
    cases ax <;> cases ay <;> cases bx <;> cases by_ <;> cases cx <;> cases cy <;> rfl
  cup1_comm_htpy := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, bz, bw⟩
    congr 1
    · cases au <;> cases bu <;> rfl
    · cases au <;> cases ax <;> cases bu <;> cases bx <;> rfl
    · cases au <;> cases ay <;> cases bu <;> cases by_ <;> rfl
    · cases au <;> cases ax <;> cases ay <;> cases az <;>
        cases bu <;> cases bx <;> cases by_ <;> cases bz <;> rfl
    · cases au <;> cases ax <;> cases ay <;> cases aw <;> cases bu <;> cases bw <;> rfl
  hirsch := by
    rintro ⟨au, ax, ay, az, aw⟩ ⟨bu, bx, by_, _, bw⟩ ⟨_, cx, cy, _, _⟩
    congr 1
    · cases au <;> rfl
    · cases au <;> cases ax <;> rfl
    · cases au <;> cases ay <;> rfl
    · cases au <;> cases ax <;> cases az <;> rfl
    · change xor (xor (au && bx) (ax && bu) && cy) (xor (au && by_) (ay && bu) && cx) =
        xor (xor (au && xor (bx && cy) (by_ && cx)) (aw && false))
          (xor (false && bw) (xor (ax && cy) (ay && cx) && bu))
      rw [Bool.and_false, Bool.xor_false, Bool.false_and, Bool.false_xor]
      cases au <;> cases ax <;> cases ay <;>
        cases bu <;> cases bx <;> cases by_ <;>
        cases cx <;> cases cy <;> rfl

/-- Generator `x` of `witnessHGA`. -/
def witnessX : Vec5 := ⟨false, true, false, false, false⟩

/-- Generator `y` of `witnessHGA`. -/
def witnessY : Vec5 := ⟨false, false, true, false, false⟩

/-- Homotopy generator `w` of `witnessHGA` with `d(w) = x · y`. -/
def witnessW : Vec5 := ⟨false, false, false, false, true⟩

/--
Main Theorem (MathOverflow 196016 — Turning Left Modules into Right Modules over a Homotopy
Gerstenhaber Algebra):

1. **Chain-Level Homotopy-Right Module Structure**:
   For any `HomotopyGAlgF2 A` and `LeftDGModF2 H.toDGAlgF2 M`, the transposed right action
   `rightAct mod m a = mod.act a m` and associator homotopy `rightAssocHtpy mod m a b = mod.act (H.cup1 a b) m`
   satisfy `rightAct mod m 1 = m` and the exact homotopy-right associativity law:
   `dM (h m a b) + h (dM m) a b + h m (d a) b + h m a (d b) = rightAct mod m (a · b) + rightAct mod (rightAct mod m a) b`.
2. **Commutative Homology `H_*(A)` & Strict Right `H_*(A)`-Module on `H_*(M)`**:
   For cycles `a, b ∈ ker d` and `m ∈ ker dM`:
   - `HomEq _ H.d (a · b) (b · a)` (strict commutativity of `H_*(A)`);
   - `HomEq _ mod.dM (rightAct mod (rightAct mod m a) b) (rightAct mod m (a · b))`;
   - `rightAct` descends to homology.
3. **Hirsch Higher Coherence & Bimodule Compatibility for `Tor`**:
   - Chain-level Hirsch associator-derivation identity:
     `rightAssocHtpy mod m (H.mul a b) c = mod.add (mod.act a (rightAssocHtpy mod m b c)) (rightAssocHtpy mod (mod.act b m) a c)`;
   - On homology, left and transposed right actions commute:
     `HomEq _ mod.dM (rightAct mod (mod.act a m) c) (mod.act a (rightAct mod m c))`.
4. **Explicit Non-Commutative 5D `𝔽₂` Homotopy Gerstenhaber Algebra Witness**:
   In `witnessHGA`, `x · y ≠ y · x` and on `regularLeftMod witnessHGA`, naive right associativity
   fails strictly (`(1 ◁ x) ◁ y ≠ 1 ◁ (x · y)`), yet `HomEq` holds with explicit homotopy witness
   `rightAssocHtpy _ 1 x y = w` (`d(w) = z`).
-/
theorem main :
    -- Part 1: Chain-level homotopy-right module structure from ∪₁
    (∀ {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M),
      (∀ m, rightAct mod m H.one = m) ∧
      (∀ m a b,
        mod.add (mod.dM (rightAssocHtpy (H := H) mod m a b))
          (mod.add (rightAssocHtpy (H := H) mod (mod.dM m) a b)
            (mod.add (rightAssocHtpy (H := H) mod m (H.d a) b)
              (rightAssocHtpy (H := H) mod m a (H.d b)))) =
        mod.add (rightAct mod m (H.mul a b)) (rightAct mod (rightAct mod m a) b))) ∧
    -- Part 2: Commutative H_*(A) & induced strict right H_*(A)-module on H_*(M)
    (∀ {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M),
      (∀ a b, H.d a = H.zero → H.d b = H.zero →
        HomEq H.toF2VecData H.d (H.mul a b) (H.mul b a)) ∧
      (∀ m a b, mod.dM m = mod.zero → H.d a = H.zero → H.d b = H.zero →
        HomEq mod.toF2VecData mod.dM
          (rightAct mod (rightAct mod m a) b) (rightAct mod m (H.mul a b))) ∧
      (∀ m₁ m₂ a₁ a₂, mod.dM m₁ = mod.zero → H.d a₂ = H.zero →
        HomEq mod.toF2VecData mod.dM m₁ m₂ → HomEq H.toF2VecData H.d a₁ a₂ →
        HomEq mod.toF2VecData mod.dM (rightAct mod m₁ a₁) (rightAct mod m₂ a₂))) ∧
    -- Part 3: Hirsch higher coherence & bimodule compatibility on homology (for Tor)
    (∀ {A M : Type} (H : HomotopyGAlgF2 A) (mod : LeftDGModF2 H.toDGAlgF2 M),
      (∀ m a b c,
        rightAssocHtpy (H := H) mod m (H.mul a b) c =
          mod.add (mod.act a (rightAssocHtpy (H := H) mod m b c))
            (rightAssocHtpy (H := H) mod (mod.act b m) a c)) ∧
      (∀ m a c, mod.dM m = mod.zero → H.d a = H.zero → H.d c = H.zero →
        HomEq mod.toF2VecData mod.dM
          (rightAct mod (mod.act a m) c) (mod.act a (rightAct mod m c)))) ∧
    -- Part 4: Explicit 5D non-commutative homotopy G-algebra witness over 𝔽₂
    (let reg := regularLeftMod witnessHGA.toDGAlgF2
     witnessHGA.mul witnessX witnessY ≠ witnessHGA.mul witnessY witnessX ∧
     rightAct reg (rightAct reg witnessHGA.one witnessX) witnessY ≠
       rightAct reg witnessHGA.one (witnessHGA.mul witnessX witnessY) ∧
     rightAssocHtpy (H := witnessHGA) reg witnessHGA.one witnessX witnessY = witnessW ∧
     HomEq reg.toF2VecData reg.dM
       (rightAct reg (rightAct reg witnessHGA.one witnessX) witnessY)
       (rightAct reg witnessHGA.one (witnessHGA.mul witnessX witnessY))) := by
  sorry

end OMA.S_mo_196016
