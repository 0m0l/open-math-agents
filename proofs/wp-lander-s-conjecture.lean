import OMAStatements.S_wp_lander_s_conjecture
import Mathlib

/-
Adapted from the Lean formalization in
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment
(commit 2273d1cd1ffff8ccd9230c350328d8c99f511945, directory lander-conjecture/lean),
accompanying the paper "lander_counterexample" in the same directory: a
(147456, 73536, 36672) Hadamard difference set in C₉ × C₈³ × C₂⁵, whose Sylow
3-subgroups are cyclic although 3 divides both the group order and the order of the
difference set.

Licensed under the Apache License, Version 2.0 (http://www.apache.org/licenses/LICENSE-2.0).

Changes: the modules are concatenated into one file in dependency order, their imports are
replaced by `import Mathlib`, small adjustments are made for the pinned toolchain, and a final
theorem transfers the result to the statement of this problem.
-/

-- ===== Lander.Group =====
/-!
# The Group `G = C₉ × C₈³ × C₂⁵`, Its Sylow 3-Subgroup, and Coset Decomposition

This module defines:
- the additive group `GAdd = ZMod 9 × (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)` and multiplicative
  counterpart `G = Multiplicative GAdd`;
- cardinality `|G| = 147456` and the proof that every Sylow 3-subgroup of `G` is cyclic;
- the decomposition `Cell × Offset ≃ GAdd` corresponding to `U = H / A = C₄³` (576 cells with
  `C₉`) and `A = 4 C₈³ × C₂⁵ ≅ C₂⁸` (256 offsets);
- the characters `charA` on `A` indexed by `Label = Fin 8 × Fin 32`, and bit-level helpers for
  `Q`-packet translations.
-/

namespace Lander

/-- Additive 2-part `H = C₈³ × C₂⁵`. -/
abbrev HAdd : Type := (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)

/-- Additive group `G = C₉ × C₈³ × C₂⁵`. -/
abbrev GAdd : Type := ZMod 9 × HAdd

/-- Multiplicative 2-part `H`. -/
abbrev H : Type := Multiplicative HAdd

/-- Multiplicative group `G = C₉ × C₈³ × C₂⁵`. -/
abbrev G : Type := Multiplicative GAdd

theorem card_HAdd : Fintype.card HAdd = 16384 := by
  simp [HAdd]

theorem card_GAdd : Fintype.card GAdd = 147456 := by
  simp [GAdd, HAdd]

theorem card_H : Fintype.card H = 16384 := by
  simp [H]

theorem card_G : Fintype.card G = 147456 := by
  simp [G]

/-- Group isomorphism `G ≃* C₉ × H`. -/
def G_mulEquiv_prod : G ≃* Multiplicative (ZMod 9) × H where
  toFun g := (Multiplicative.ofAdd (Multiplicative.toAdd g).1,
              Multiplicative.ofAdd (Multiplicative.toAdd g).2)
  invFun p := Multiplicative.ofAdd (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  left_inv g := by cases g; rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl
  map_mul' g₁ g₂ := by rfl

/-- In `ZMod 8`, if `3 ^ k • x = 0`, then `x = 0`. -/
private lemma zmod8_eq_zero_of_three_pow_nsmul {k : ℕ} {x : ZMod 8}
    (h : 3 ^ k • x = 0) : x = 0 := by
  have hcop : Nat.Coprime (3 ^ k) 8 := (by decide : Nat.Coprime 3 8).pow_left k
  have hu : IsUnit ((3 ^ k : ℕ) : ZMod 8) := (ZMod.isUnit_iff_coprime (3 ^ k) 8).mpr hcop
  rw [nsmul_eq_mul] at h
  exact hu.mul_right_eq_zero.mp h

/-- In `ZMod 2`, if `3 ^ k • y = 0`, then `y = 0`. -/
private lemma zmod2_eq_zero_of_three_pow_nsmul {k : ℕ} {y : ZMod 2}
    (h : 3 ^ k • y = 0) : y = 0 := by
  have hcop : Nat.Coprime (3 ^ k) 2 := (by decide : Nat.Coprime 3 2).pow_left k
  have hu : IsUnit ((3 ^ k : ℕ) : ZMod 2) := (ZMod.isUnit_iff_coprime (3 ^ k) 2).mpr hcop
  rw [nsmul_eq_mul] at h
  exact hu.mul_right_eq_zero.mp h

/-- Projection `G →* Multiplicative (ZMod 9)`. -/
def projC9 : G →* Multiplicative (ZMod 9) where
  toFun g := Multiplicative.ofAdd (Multiplicative.toAdd g).1
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Every Sylow 3-subgroup of `G = C₉ × C₈³ × C₂⁵` is cyclic. -/
theorem sylow3_cyclic (P : Sylow 3 G) : IsCyclic P := by
  let f : P →* Multiplicative (ZMod 9) := projC9.comp P.toSubgroup.subtype
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    have h1 : (Multiplicative.toAdd (a : G)).1 = (Multiplicative.toAdd (b : G)).1 := by
      simpa [f, projC9] using congrArg Multiplicative.toAdd hab
    have h2 : ∀ g : P, (Multiplicative.toAdd (g : G)).2 = 0 := by
      intro g
      obtain ⟨k, hk⟩ := P.isPGroup' g
      have hk' : (3 ^ k) • (Multiplicative.toAdd (g : G)) = 0 := by
        have := congrArg Multiplicative.toAdd (congrArg Subtype.val hk)
        simpa [toAdd_pow] using this
      ext i
      · exact zmod8_eq_zero_of_three_pow_nsmul (congrFun (congrArg (fun z : GAdd => z.2.1) hk') i)
      · exact zmod2_eq_zero_of_three_pow_nsmul (congrFun (congrArg (fun z : GAdd => z.2.2) hk') i)
    apply Multiplicative.toAdd.injective
    exact Prod.ext h1 (by rw [h2 a, h2 b])
  exact isCyclic_of_injective f hf

/-! ### Bit-level coordinates for `A` and `U = H / A` -/

/-- Label `μ = (τ, s) ∈ 𝔽₂³ × 𝔽₂⁵` for a character of `A = 4 C₈³ × C₂⁵`. -/
abbrev Label : Type := Fin 8 × Fin 32

/-- Cell `(r, u, b) ∈ C₉ × 𝔽₂³ × 𝔽₂³` indexing the 576 cosets of `A` in `G`. -/
abbrev Cell : Type := Fin 9 × Fin 8 × Fin 8

/-- Offset `(h, y) ∈ 𝔽₂³ × 𝔽₂⁵` indexing the 256 elements of `A`. -/
abbrev Offset : Type := Fin 8 × Fin 32

/-- Bitwise XOR on `Fin 8`. -/
def xor8 (a b : Fin 8) : Fin 8 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 3) a.isLt b.isLt⟩

/-- Bitwise XOR on `Fin 32`. -/
def xor32 (a b : Fin 32) : Fin 32 :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n := 5) a.isLt b.isLt⟩

/-- Bitwise XOR on `Label` (or `Offset`). -/
def xorLabel (μ₁ μ₂ : Label) : Label :=
  (xor8 μ₁.1 μ₂.1, xor32 μ₁.2 μ₂.2)

/-- Dot product in `𝔽₂³` (low bit first). -/
def dot3 (a b : Fin 8) : Bool :=
  xor (a.val.testBit 0 && b.val.testBit 0)
    (xor (a.val.testBit 1 && b.val.testBit 1)
         (a.val.testBit 2 && b.val.testBit 2))

/-- Dot product in `𝔽₂⁵` (low bit first). -/
def dot5 (a b : Fin 32) : Bool :=
  xor (a.val.testBit 0 && b.val.testBit 0)
    (xor (a.val.testBit 1 && b.val.testBit 1)
      (xor (a.val.testBit 2 && b.val.testBit 2)
        (xor (a.val.testBit 3 && b.val.testBit 3)
             (a.val.testBit 4 && b.val.testBit 4))))

/-- Sign `(-1)^b ∈ {1, -1} ⊆ ℤ`. -/
def signBool (b : Bool) : ℤ := if b then -1 else 1

/-- Value of the character `μ = (τ, s)` of `A` at `a = (h, y)`. -/
def charA (μ : Label) (a : Offset) : ℤ :=
  signBool (xor (dot3 μ.1 a.1) (dot5 μ.2 a.2))

lemma signBool_xor (b₁ b₂ : Bool) : signBool (xor b₁ b₂) = signBool b₁ * signBool b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

lemma signBool_mul_self (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> rfl

lemma signBool_eq_one_or_neg_one (b : Bool) : signBool b = 1 ∨ signBool b = -1 := by
  cases b <;> simp [signBool]

lemma dot3_xor_left (a₁ a₂ b : Fin 8) : dot3 (xor8 a₁ a₂) b = xor (dot3 a₁ b) (dot3 a₂ b) := by
  simp only [dot3, xor8, Nat.testBit_xor]
  cases a₁.val.testBit 0 <;> cases a₂.val.testBit 0 <;> cases b.val.testBit 0 <;>
  cases a₁.val.testBit 1 <;> cases a₂.val.testBit 1 <;> cases b.val.testBit 1 <;>
  cases a₁.val.testBit 2 <;> cases a₂.val.testBit 2 <;> cases b.val.testBit 2 <;> rfl

lemma dot3_xor_right (a b₁ b₂ : Fin 8) : dot3 a (xor8 b₁ b₂) = xor (dot3 a b₁) (dot3 a b₂) := by
  simp only [dot3, xor8, Nat.testBit_xor]
  cases a.val.testBit 0 <;> cases b₁.val.testBit 0 <;> cases b₂.val.testBit 0 <;>
  cases a.val.testBit 1 <;> cases b₁.val.testBit 1 <;> cases b₂.val.testBit 1 <;>
  cases a.val.testBit 2 <;> cases b₁.val.testBit 2 <;> cases b₂.val.testBit 2 <;> rfl

private lemma xor_pair_distrib (x₁ x₂ y : Bool) :
    ((xor x₁ x₂) && y) = xor (x₁ && y) (x₂ && y) := by
  cases x₁ <;> cases x₂ <;> cases y <;> rfl

private lemma xor_swap4 (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

lemma dot5_xor_left (a₁ a₂ b : Fin 32) :
    dot5 (xor32 a₁ a₂) b = xor (dot5 a₁ b) (dot5 a₂ b) := by
  simp only [dot5, xor32, Nat.testBit_xor, xor_pair_distrib]
  simp only [xor_swap4]

lemma dot5_xor_right (a b₁ b₂ : Fin 32) :
    dot5 a (xor32 b₁ b₂) = xor (dot5 a b₁) (dot5 a b₂) := by
  have hcomm : ∀ x y : Fin 32, dot5 x y = dot5 y x := by
    intro x y
    simp only [dot5, Bool.and_comm]
  rw [hcomm, dot5_xor_left, hcomm b₁ a, hcomm b₂ a]

lemma dot3_zero_left (b : Fin 8) : dot3 0 b = false := rfl
lemma dot5_zero_left (b : Fin 32) : dot5 0 b = false := rfl

lemma charA_mul_self (μ : Label) (a : Offset) : charA μ a * charA μ a = 1 :=
  signBool_mul_self _

lemma charA_eq_one_or_neg_one (μ : Label) (a : Offset) : charA μ a = 1 ∨ charA μ a = -1 :=
  signBool_eq_one_or_neg_one _

lemma charA_zero_left (a : Offset) : charA (0, 0) a = 1 := by
  simp [charA, dot3_zero_left, dot5_zero_left, signBool]

lemma charA_xor_left (μ₁ μ₂ : Label) (a : Offset) :
    charA (xorLabel μ₁ μ₂) a = charA μ₁ a * charA μ₂ a := by
  simp only [charA, xorLabel, dot3_xor_left, dot5_xor_left, signBool_xor]
  ring

lemma charA_xor_right (μ : Label) (a₁ a₂ : Offset) :
    charA μ (xorLabel a₁ a₂) = charA μ a₁ * charA μ a₂ := by
  simp only [charA, xorLabel, dot3_xor_right, dot5_xor_right, signBool_xor]
  ring

/-- Standard representative `g([u, b])` in `(ZMod 8)³` of `[u, b] = u + 2b ∈ C₄³`. -/
def liftVec (u b : Fin 8) : Fin 3 → ZMod 8 :=
  fun k => (if u.val.testBit k.val then 1 else 0) + (if b.val.testBit k.val then 2 else 0)

/-- Offset vector `4h ∈ (ZMod 8)³` for `h ∈ 𝔽₂³`. -/
def offsetVec (h : Fin 8) : Fin 3 → ZMod 8 :=
  fun k => if h.val.testBit k.val then 4 else 0

/-- Vector in `(ZMod 2)⁵` for `y ∈ Fin 32`. -/
def yVec (y : Fin 32) : Fin 5 → ZMod 2 :=
  fun m => if y.val.testBit m.val then 1 else 0

lemma offsetVec_xor (h₁ h₂ : Fin 8) :
    offsetVec (xor8 h₁ h₂) = offsetVec h₁ + offsetVec h₂ := by
  funext k
  simp only [offsetVec, xor8, Pi.add_apply, Nat.testBit_xor]
  cases h₁.val.testBit k.val <;> cases h₂.val.testBit k.val <;> decide

lemma offsetVec_zero : offsetVec 0 = 0 := by
  funext k
  simp [offsetVec]

lemma yVec_zero : yVec 0 = 0 := by
  funext m
  simp [yVec]

lemma liftVec_zero : liftVec 0 0 = 0 := by
  funext k
  simp [liftVec]

private lemma fin8_from_bits_lt (b0 b1 b2 : Bool) :
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma fin32_from_bits_lt (b0 b1 b2 b3 b4 : Bool) :
    (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
    (if b3 then 8 else 0) + (if b4 then 16 else 0) < 32 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Extract the `(u, b, h)` coordinates from `x : Fin 3 → ZMod 8`. -/
def uOfVec (x : Fin 3 → ZMod 8) : Fin 8 :=
  ⟨(if (x 0).val.testBit 0 then 1 else 0) +
   (if (x 1).val.testBit 0 then 2 else 0) +
   (if (x 2).val.testBit 0 then 4 else 0), fin8_from_bits_lt _ _ _⟩

def bOfVec (x : Fin 3 → ZMod 8) : Fin 8 :=
  ⟨(if (x 0).val.testBit 1 then 1 else 0) +
   (if (x 1).val.testBit 1 then 2 else 0) +
   (if (x 2).val.testBit 1 then 4 else 0), fin8_from_bits_lt _ _ _⟩

def hOfVec (x : Fin 3 → ZMod 8) : Fin 8 :=
  ⟨(if (x 0).val.testBit 2 then 1 else 0) +
   (if (x 1).val.testBit 2 then 2 else 0) +
   (if (x 2).val.testBit 2 then 4 else 0), fin8_from_bits_lt _ _ _⟩

def yOfVec (y : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨(if decide (y 0 = 1) then 1 else 0) +
   (if decide (y 1 = 1) then 2 else 0) +
   (if decide (y 2 = 1) then 4 else 0) +
   (if decide (y 3 = 1) then 8 else 0) +
   (if decide (y 4 = 1) then 16 else 0), fin32_from_bits_lt _ _ _ _ _⟩

private lemma zmod8_bits_reconstruct (z : ZMod 8) :
    (if z.val.testBit 0 then (1 : ZMod 8) else 0) +
    (if z.val.testBit 1 then (2 : ZMod 8) else 0) +
    (if z.val.testBit 2 then (4 : ZMod 8) else 0) = z := by
  fin_cases z <;> rfl

private lemma fin8_reconstruct_bits (a : Fin 8) :
    (⟨(if a.val.testBit 0 then 1 else 0) +
      (if a.val.testBit 1 then 2 else 0) +
      (if a.val.testBit 2 then 4 else 0), fin8_from_bits_lt _ _ _⟩ : Fin 8) = a := by
  fin_cases a <;> decide

private lemma fin32_reconstruct_bits (a : Fin 32) :
    (⟨(if a.val.testBit 0 then 1 else 0) +
      (if a.val.testBit 1 then 2 else 0) +
      (if a.val.testBit 2 then 4 else 0) +
      (if a.val.testBit 3 then 8 else 0) +
      (if a.val.testBit 4 then 16 else 0), fin32_from_bits_lt _ _ _ _ _⟩ : Fin 32) = a := by
  fin_cases a <;> decide

private lemma zmod8_bit_of_parts (bu bb bh : Bool) :
    let z : ZMod 8 := (if bu then 1 else 0) + (if bb then 2 else 0) + (if bh then 4 else 0)
    z.val.testBit 0 = bu ∧ z.val.testBit 1 = bb ∧ z.val.testBit 2 = bh := by
  cases bu <;> cases bb <;> cases bh <;> decide

private lemma fin8_bits_testBit (b0 b1 b2 : Bool) :
    let a : Fin 8 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0),
                      fin8_from_bits_lt _ _ _⟩
    a.val.testBit 0 = b0 ∧ a.val.testBit 1 = b1 ∧ a.val.testBit 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma fin32_bits_testBit (b0 b1 b2 b3 b4 : Bool) :
    let a : Fin 32 := ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
                       (if b3 then 8 else 0) + (if b4 then 16 else 0),
                       fin32_from_bits_lt _ _ _ _ _⟩
    a.val.testBit 0 = b0 ∧ a.val.testBit 1 = b1 ∧ a.val.testBit 2 = b2 ∧
    a.val.testBit 3 = b3 ∧ a.val.testBit 4 = b4 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private lemma zmod2_reconstruct (z : ZMod 2) :
    (if decide (z = 1) then (1 : ZMod 2) else 0) = z := by
  fin_cases z <;> rfl

/-- Equivalence `Cell × Offset ≃ GAdd` decomposing `GAdd` into 576 cosets of `A` of size 256. -/
def cellOffsetEquiv : Cell × Offset ≃ GAdd where
  toFun p := ((p.1.1.val : ZMod 9), liftVec p.1.2.1 p.1.2.2 + offsetVec p.2.1, yVec p.2.2)
  invFun g := ((⟨g.1.val, ZMod.val_lt g.1⟩, uOfVec g.2.1, bOfVec g.2.1),
               (hOfVec g.2.1, yOfVec g.2.2))
  left_inv := by
    rintro ⟨⟨r, u, b⟩, ⟨h, y⟩⟩
    have hr : (⟨((r.val : ZMod 9)).val, ZMod.val_lt _⟩ : Fin 9) = r := by
      ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt]
    have hx : ∀ k : Fin 3,
        ((liftVec u b + offsetVec h) k).val.testBit 0 = u.val.testBit k.val ∧
        ((liftVec u b + offsetVec h) k).val.testBit 1 = b.val.testBit k.val ∧
        ((liftVec u b + offsetVec h) k).val.testBit 2 = h.val.testBit k.val := by
      intro k
      simpa [liftVec, offsetVec, Pi.add_apply] using
        zmod8_bit_of_parts (u.val.testBit k.val) (b.val.testBit k.val) (h.val.testBit k.val)
    have hu : uOfVec (liftVec u b + offsetVec h) = u := by
      simp only [uOfVec, (hx 0).1, (hx 1).1, (hx 2).1]
      exact fin8_reconstruct_bits u
    have hb : bOfVec (liftVec u b + offsetVec h) = b := by
      simp only [bOfVec, (hx 0).2.1, (hx 1).2.1, (hx 2).2.1]
      exact fin8_reconstruct_bits b
    have hh : hOfVec (liftVec u b + offsetVec h) = h := by
      simp only [hOfVec, (hx 0).2.2, (hx 1).2.2, (hx 2).2.2]
      exact fin8_reconstruct_bits h
    have hy : yOfVec (yVec y) = y := by
      have hbit : ∀ m : Fin 5, decide (yVec y m = 1) = y.val.testBit m.val := by
        intro m
        by_cases hm : y.val.testBit m.val = true
        · simp [yVec, hm]
        · simp [yVec, hm]
      simp only [yOfVec, hbit]
      exact fin32_reconstruct_bits y
    simp only [hr, hu, hb, hh, hy]
  right_inv := by
    rintro ⟨r, x, y⟩
    refine Prod.ext (ZMod.natCast_zmod_val r) (Prod.ext ?_ ?_)
    · funext k
      have hu := fin8_bits_testBit ((x 0).val.testBit 0) ((x 1).val.testBit 0) ((x 2).val.testBit 0)
      have hb := fin8_bits_testBit ((x 0).val.testBit 1) ((x 1).val.testBit 1) ((x 2).val.testBit 1)
      have hh := fin8_bits_testBit ((x 0).val.testBit 2) ((x 1).val.testBit 2) ((x 2).val.testBit 2)
      fin_cases k
      · simp only [liftVec, offsetVec, Pi.add_apply, uOfVec, bOfVec, hOfVec, hu.1, hb.1, hh.1]
        exact zmod8_bits_reconstruct (x 0)
      · simp only [liftVec, offsetVec, Pi.add_apply, uOfVec, bOfVec, hOfVec, hu.2.1, hb.2.1, hh.2.1]
        exact zmod8_bits_reconstruct (x 1)
      · simp only [liftVec, offsetVec, Pi.add_apply, uOfVec, bOfVec, hOfVec, hu.2.2, hb.2.2, hh.2.2]
        exact zmod8_bits_reconstruct (x 2)
    · funext m
      have hy := fin32_bits_testBit (decide (y 0 = 1)) (decide (y 1 = 1)) (decide (y 2 = 1))
        (decide (y 3 = 1)) (decide (y 4 = 1))
      fin_cases m
      · simp only [yVec, yOfVec, hy.1]; exact zmod2_reconstruct (y 0)
      · simp only [yVec, yOfVec, hy.2.1]; exact zmod2_reconstruct (y 1)
      · simp only [yVec, yOfVec, hy.2.2.1]; exact zmod2_reconstruct (y 2)
      · change (if (yOfVec y).val.testBit 3 then (1 : ZMod 2) else 0) = y 3
        simp only [yOfVec, hy.2.2.2.1]; exact zmod2_reconstruct (y 3)
      · change (if (yOfVec y).val.testBit 4 then (1 : ZMod 2) else 0) = y 4
        simp only [yOfVec, hy.2.2.2.2]; exact zmod2_reconstruct (y 4)

/-! ### Bit-level identities for `Q`-packet translations -/

/-- For a single coordinate bit quadruple `(u, b, w, y)`, the high bit (bit 2) of
`3 * (w + 2y) - 2 * (u + 2b)` modulo 8. -/
def otherHighBit (bu bb bw by_ : Bool) : Bool :=
  let g : Nat := (if bu then 1 else 0) + (if bb then 2 else 0)
  let e : Nat := (if bw then 1 else 0) + (if by_ then 2 else 0)
  (((3 * e + 6 * g) % 8) / 4) == 1

/-- High-bit vector `h ∈ Fin 8` of `3 • liftVec w y - 2 • liftVec u b` in `(ZMod 8)³`. -/
def highOther (u b w y : Fin 8) : Fin 8 :=
  ⟨(if otherHighBit (u.val.testBit 0) (b.val.testBit 0) (w.val.testBit 0) (y.val.testBit 0)
      then 1 else 0) +
   (if otherHighBit (u.val.testBit 1) (b.val.testBit 1) (w.val.testBit 1) (y.val.testBit 1)
      then 2 else 0) +
   (if otherHighBit (u.val.testBit 2) (b.val.testBit 2) (w.val.testBit 2) (y.val.testBit 2)
      then 4 else 0), fin8_from_bits_lt _ _ _⟩

private lemma other_coord_eq (bu bb bw by_ : Bool) :
    let g : ZMod 8 := (if bu then 1 else 0) + (if bb then 2 else 0)
    let e : ZMod 8 := (if bw then 1 else 0) + (if by_ then 2 else 0)
    let b' : Bool := xor by_ (xor bu bw)
    ((if bw then (1 : ZMod 8) else 0) + (if b' then 2 else 0)) +
      (if otherHighBit bu bb bw by_ then 4 else 0) = 3 * e - 2 * g := by
  cases bu <;> cases bb <;> cases bw <;> cases by_ <;> decide

/-- Exact decomposition of the second `Q`-endpoint `g(x) + 3z = 3 g([w,y]) - 2 g([u,b])`. -/
lemma liftVec_other_eq (u b w y : Fin 8) :
    liftVec w (xor8 y (xor8 u w)) + offsetVec (highOther u b w y) =
      (3 : ℕ) • liftVec w y - (2 : ℕ) • liftVec u b := by
  funext k
  have hh := fin8_bits_testBit
    (otherHighBit (u.val.testBit 0) (b.val.testBit 0) (w.val.testBit 0) (y.val.testBit 0))
    (otherHighBit (u.val.testBit 1) (b.val.testBit 1) (w.val.testBit 1) (y.val.testBit 1))
    (otherHighBit (u.val.testBit 2) (b.val.testBit 2) (w.val.testBit 2) (y.val.testBit 2))
  fin_cases k
  · simp only [liftVec, offsetVec, highOther, Pi.add_apply, Pi.sub_apply,
      hh.1, xor8, Nat.testBit_xor, nsmul_eq_mul, Nat.cast_ofNat]
    exact other_coord_eq (u.val.testBit 0) (b.val.testBit 0) (w.val.testBit 0) (y.val.testBit 0)
  · simp only [liftVec, offsetVec, highOther, Pi.add_apply, Pi.sub_apply,
      hh.2.1, xor8, Nat.testBit_xor, nsmul_eq_mul, Nat.cast_ofNat]
    exact other_coord_eq (u.val.testBit 1) (b.val.testBit 1) (w.val.testBit 1) (y.val.testBit 1)
  · simp only [liftVec, offsetVec, highOther, Pi.add_apply, Pi.sub_apply,
      hh.2.2, xor8, Nat.testBit_xor, nsmul_eq_mul, Nat.cast_ofNat]
    exact other_coord_eq (u.val.testBit 2) (b.val.testBit 2) (w.val.testBit 2) (y.val.testBit 2)

private lemma four_mul_sub_coord (bu bb bw by_ : Bool) :
    let g : ZMod 8 := (if bu then 1 else 0) + (if bb then 2 else 0)
    let e : ZMod 8 := (if bw then 1 else 0) + (if by_ then 2 else 0)
    (4 : ZMod 8) * (e - g) = if xor bu bw then 4 else 0 := by
  cases bu <;> cases bb <;> cases bw <;> cases by_ <;> decide

/-- `4z = 4(g([w,y]) - g([u,b])) = offsetVec (u ⊕ w)` in `(ZMod 8)³`. -/
lemma four_nsmul_sub_liftVec (u b w y : Fin 8) :
    (4 : ℕ) • (liftVec w y - liftVec u b) = offsetVec (xor8 u w) := by
  funext k
  simpa [liftVec, offsetVec, xor8, Nat.testBit_xor, nsmul_eq_mul] using
    four_mul_sub_coord (u.val.testBit k.val) (b.val.testBit k.val)
      (w.val.testBit k.val) (y.val.testBit k.val)

end Lander

-- ===== Lander.Construction =====
/-!
# The 256-Packet Construction (Sections 2–4)

This module formalizes the exact construction from Sections 2–4 of the paper:
- `Packet` (`L`, `N`, `Q`), `Atom`, and `CellData` (`one`, `four`);
- the `𝔽₈` field arithmetic (`mulF8`, `invF8` with `a³ = a + 1`);
- the row 0–1 pairings and plane coloring (`firstRowEdges`, `colorLean`);
- the closed-form assignment `pktFormula : Label → Packet` covering all 256 labels
  (8 `N`-packets, 50 `L`-packets, 198 `Q`-packets).
-/

namespace Lander

/-- The three packet types of Section 2. -/
inductive Packet : Type where
  | L (i j : Fin 3) (u b : Fin 8)
  | N (i : Fin 2) (neg : Bool) (b2 : Fin 8)
  | Q (r : Fin 9) (u b w y : Fin 8)
  deriving DecidableEq

/-- Number of canonical pulse atoms in a packet (3 for `L` and `Q`, 6 for `N`). -/
def packetArity : Packet → ℕ
  | .L _ _ _ _ => 3
  | .N _ _ _ => 6
  | .Q _ _ _ _ _ => 3

lemma packetArity_le (p : Packet) : packetArity p ≤ 6 := by
  cases p <;> simp [packetArity]

/-- Side condition of Section 2: for `Q`-packets, `τ · (u ⊕ w) = 1`. -/
def packetValid (μ : Label) : Packet → Bool
  | .L _ _ _ _ => true
  | .N _ _ _ => true
  | .Q _ u _ w _ => dot3 μ.1 (xor8 u w)

/-- An atomic pulse entry `(cell, label, coeff)` representing `coeff * canonicalPulse cell label`. -/
structure Atom : Type where
  cell : Cell
  label : Label
  coeff : ℤ
  deriving DecidableEq

/-- The `k`-th atomic entry produced by packet `p` with label `μ`. -/
def packetAtom (μ : Label) (p : Packet) (k : Fin (packetArity p)) : Atom :=
  match p, k with
  | .L i j u b, ⟨k, hk⟩ =>
    let r : Fin 9 := ⟨i.val + 3 * k, by have := i.isLt; simp [packetArity] at hk; omega⟩
    ⟨(r, u, b), μ, if k = j.val then 1 else -2⟩
  | .N i neg b2, ⟨k, hk⟩ =>
    if hlt : k < 3 then
      let r : Fin 9 := ⟨i.val + 3 * k, by have := i.isLt; omega⟩
      ⟨(r, 0, 0), μ, if neg then -1 else 1⟩
    else
      let l := k - 3
      let r : Fin 9 := ⟨2 + 3 * l, by simp [packetArity] at hk; omega⟩
      ⟨(r, 0, b2), μ, if l = 0 then -2 else 1⟩
  | .Q r u b w y, ⟨k, _⟩ =>
    match k with
    | 0 => ⟨(r, u, b), μ, -1⟩
    | 1 => ⟨(r, w, y), μ, 2⟩
    | _ => ⟨(r, w, xor8 y (xor8 u w)), μ, 2 * signBool (dot3 μ.1 (highOther u b w y))⟩

/-- Contents of a single coset cell `(r, u, b)`: either one `±2` entry or four `±1` entries. -/
inductive CellData : Type where
  | one (μ : Label) (neg : Bool)
  | four (μ₀ : Label) (s₀ : Bool) (μ₁ : Label) (s₁ : Bool)
         (μ₂ : Label) (s₂ : Bool) (μ₃ : Label) (s₃ : Bool)
  deriving DecidableEq

/-- Number of atoms landing in a cell (1 or 4). -/
def cellArity : CellData → ℕ
  | .one _ _ => 1
  | .four _ _ _ _ _ _ _ _ => 4

lemma cellArity_le (d : CellData) : cellArity d ≤ 4 := by
  cases d <;> simp [cellArity]

/-- Section 2 pointwise `±2` condition on a cell: for four `±1` entries, the labels XOR to `0`
and the product of signs is `-1` (odd number of negative signs). -/
def cellValid : CellData → Bool
  | .one _ _ => true
  | .four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃ =>
    (xorLabel (xorLabel μ₀ μ₁) (xorLabel μ₂ μ₃) == (0, 0)) &&
    (xor (xor s₀ s₁) (xor s₂ s₃))

/-- The `k`-th atomic entry stored in cell `c` with data `d`. -/
def cellAtom (c : Cell) (d : CellData) (k : Fin (cellArity d)) : Atom :=
  match d, k with
  | .one μ neg, _ => ⟨c, μ, if neg then -2 else 2⟩
  | .four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃, ⟨k, _⟩ =>
    match k with
    | 0 => ⟨c, μ₀, if s₀ then -1 else 1⟩
    | 1 => ⟨c, μ₁, if s₁ then -1 else 1⟩
    | 2 => ⟨c, μ₂, if s₂ then -1 else 1⟩
    | _ => ⟨c, μ₃, if s₃ then -1 else 1⟩

/-! ### `𝔽₈` arithmetic and Section 3–4 closed-form construction -/

private def mulStep (x y out : Nat) : Nat × Nat × Nat :=
  let out' := if y % 2 == 1 then out ^^^ x else out
  let y' := y / 2
  let x1 := x * 2
  let x' := if x1 >= 8 then x1 ^^^ 11 else x1
  (x', y', out')

/-- Multiplication in `𝔽₈ = 𝔽₂[a]/(a³ + a + 1)` with basis `1, a, a²` (low bit first). -/
def mulF8 (x y : Fin 8) : Fin 8 :=
  let (x1, y1, o1) := mulStep x.val y.val 0
  let (x2, y2, o2) := mulStep x1 y1 o1
  let (_, _, o3) := mulStep x2 y2 o2
  ⟨o3 % 8, Nat.mod_lt _ (by decide)⟩

/-- Multiplicative inverse in `𝔽₈*` (`x⁻¹ = x⁶`). -/
def invF8 (x : Fin 8) : Fin 8 :=
  let x2 := mulF8 x x
  let x4 := mulF8 x2 x2
  mulF8 x2 x4

private def allFin8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
private def nonzeroFin8 : List (Fin 8) := [1, 2, 3, 4, 5, 6, 7]

private def firstMatch (l : List (Fin 8)) (p : Fin 8 → Bool) : Fin 8 :=
  match l.find? p with
  | some x => x
  | none => 0

/-- Minimal nonzero vector `d₀` outside `{v₀, v₁, v₂}`. -/
def minOutside (v₀ v₁ v₂ : Fin 8) : Fin 8 :=
  firstMatch nonzeroFin8 (fun x => x != v₀ && x != v₁ && x != v₂)

/-- Section 3 label coloring for three directions `(v₀, v₁, v₂)` on affine plane `τ · d₀ = side`.
Returns `(τ₀, τ₁, τ₂, τ_L)` for the three `Q`-packets and the `L`-packet. -/
def colorLean (v₀ v₁ v₂ : Fin 8) (side : Bool) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  let d := minOutside v₀ v₁ v₂
  let plane := allFin8.filter (fun z => dot3 z d == side)
  let first := plane.filter (fun z => dot3 z v₀)
  let second := plane.filter (fun z => dot3 z v₁)
  let third := plane.filter (fun z => dot3 z v₂)
  let a0 := firstMatch first (fun _ => true)
  let b0 := firstMatch second (fun z => z != a0)
  let rem3 := third.filter (fun z => z != a0 && z != b0)
  let (a, b, c) :=
    match rem3 with
    | c0 :: _ => (a0, b0, c0)
    | [] =>
      if first != third then
        (firstMatch first (fun z => !third.contains z), b0, a0)
      else
        (a0, firstMatch second (fun z => !third.contains z), b0)
  let l := firstMatch plane (fun z => z != a && z != b && z != c)
  (a, b, c, l)

/-- Section 3 center `[u, b]` and three endpoint records `(w, y, v)` for slot `j` and `c ∈ 𝔽₈*`. -/
def firstRowEdges (j : Fin 3) (c : Fin 8) :
    (Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) × (Fin 8 × Fin 8 × Fin 8) :=
  if j.val == 0 then
    let w0 := mulF8 c 1
    let w1 := mulF8 c 2
    let w2 := mulF8 c 4
    ((0, c),
     (w0, mulF8 w0 2, w0),
     (w1, mulF8 w1 4, w1),
     (w2, mulF8 w2 6, w2))
  else
    let w0 := mulF8 c (invF8 7) -- 1 ⊕ (2 ⊕ 4) = 1 ⊕ 6 = 7
    let w1 := mulF8 c (invF8 4) -- 1 ⊕ (3 ⊕ 6) = 1 ⊕ 5 = 4
    let w2 := mulF8 c (invF8 3) -- 1 ⊕ (5 ⊕ 7) = 1 ⊕ 2 = 3
    let cell := (c, if j.val == 1 then 0 else c)
    (cell,
     (w0, mulF8 w0 2, mulF8 w0 6),
     (w1, mulF8 w1 3, mulF8 w1 5),
     (w2, mulF8 w2 5, mulF8 w2 2))

/-- The `idx`-th element `y ∈ Fin 8` satisfying `y < y ⊕ v` (in increasing order). -/
def kthStart (v : Fin 8) (idx : Nat) : Fin 8 :=
  let starts := allFin8.filter (fun y => y.val < (xor8 y v).val)
  starts.getD idx 0

/-- Closed-form Section 3–4 assignment of a `Packet` to each of the 256 labels `μ = (τ, s)`. -/
def pktFormula (μ : Label) : Packet :=
  let τ := μ.1
  let s := μ.2
  if hs11 : 11 ≤ s.val then
    let j : Fin 3 := ⟨(s.val - 11) / 7, by omega⟩
    let c : Fin 8 := ⟨(s.val - 11) % 7 + 1, by omega⟩
    let (cell, e0, e1, e2) := firstRowEdges j c
    let d0 := minOutside e0.2.2 e1.2.2 e2.2.2
    let side := dot3 τ d0
    let i : Fin 3 := if side then 1 else 0
    let r : Fin 9 := ⟨i.val + 3 * j.val, by have := i.isLt; have := j.isLt; omega⟩
    let (a, bm, cm, lm) := colorLean e0.2.2 e1.2.2 e2.2.2 side
    if τ == lm then .L i j cell.1 cell.2
    else if τ == a then .Q r cell.1 cell.2 e0.1 e0.2.1
    else if τ == bm then .Q r cell.1 cell.2 e1.1 e1.2.1
    else .Q r cell.1 cell.2 e2.1 e2.2.1
  else if hs8 : 8 ≤ s.val then
    let h := s.val - 8
    let p := τ.val / 4
    let k := τ.val % 4
    let b : Fin 8 := ⟨2 + 2 * h + p, by omega⟩
    if k == 0 then .L 2 0 4 b
    else if p == 1 && h < 2 then
      let v : Fin 8 := match k with | 1 => 6 | 2 => 5 | _ => 7
      let rank := if b.val == 3 then 2 else 3
      .Q 2 4 b (xor8 4 v) (kthStart v rank)
    else
      let v : Fin 8 := match k with | 1 => 1 | 2 => 3 | _ => 2
      let rank := match b.val with | 2 => 0 | 4 => 1 | 6 => 2 | _ => 3
      .Q 2 4 b (xor8 4 v) (kthStart v rank)
  else
    -- s < 8
    if τ.val == 0 then
      .N ⟨s.val / 4, by omega⟩ (s.val % 4 == 3) ⟨s.val, by omega⟩
    else if τ.val == 4 then
      let b : Fin 8 := ⟨s.val / 4, by omega⟩
      let k := s.val % 4
      if k == 0 then .L 2 0 4 b
      else
        let v : Fin 8 := match k with | 1 => 5 | 2 => 6 | _ => 7
        .Q 2 4 b (xor8 4 v) (kthStart v b.val)
    else if τ.val % 4 == 1 then
      let eps := τ.val / 4
      let j := 1 + eps
      let r : Fin 9 := ⟨2 + 3 * j, by omega⟩
      let t := (s.val / 2) % 2
      let v : Fin 8 := ⟨1 + 2 * t, by omega⟩
      let rank := (s.val / 4) * 2 + (s.val % 2)
      .Q r 0 ⟨s.val, by omega⟩ v (kthStart v rank)
    else if τ.val % 4 == 2 then
      let b := τ.val / 4
      let eps := s.val % 2
      let j := 1 + eps
      let r : Fin 9 := ⟨2 + 3 * j, by omega⟩
      let rbit := (b + eps) % 2
      let cellS : Fin 8 := ⟨(s.val / 2) * 2 + rbit, by omega⟩
      let v : Fin 8 := if b == 0 then 6 else 5
      let rank := s.val / 2
      .Q r 0 cellS v (kthStart v rank)
    else
      let rbit := τ.val / 4
      let eps := s.val % 2
      let j := 1 + eps
      let r : Fin 9 := ⟨2 + 3 * j, by omega⟩
      let cellS : Fin 8 := ⟨(s.val / 2) * 2 + rbit, by omega⟩
      let v : Fin 8 := if rbit == 0 then 2 else 7
      let rank := s.val / 2
      .Q r 0 cellS v (kthStart v rank)

end Lander

-- ===== Lander.CellTable =====
/-!
# Radix-Indexed Cell Grouping and 792-Slot Bijection

This module packages:
- `pktFast`: depth-3 radix lookup equal to `pktFormula` on all 256 labels;
- `cellSpec`: the 576-cell grouping into 504 single-entry (`±2`) and 72 four-entry (`±1`) cells;
- `toCellRaw` / `toPacketRaw`: explicit mutual inverses realizing the 792-atom bijection
  between packet slots and cell slots.

All finite identities are verified directly by Lean's kernel via `decide` (no `native_decide`).
-/

namespace Lander

/-- Radix-indexed packet table (`s = 8 * shi + slo`). -/
def pktFast (τ : Fin 8) (shi : Fin 4) (slo : Fin 8) : Packet :=
  match τ.val with
  | 0 => match shi.val with
    | 0 => match slo.val with
      | 0 => .N 0 false 0
      | 1 => .N 0 false 1
      | 2 => .N 0 false 2
      | 3 => .N 0 true 3
      | 4 => .N 1 false 4
      | 5 => .N 1 false 5
      | 6 => .N 1 false 6
      | _ => .N 1 true 7
    | 1 => match slo.val with
      | 0 => .L 2 0 4 2
      | 1 => .L 2 0 4 4
      | 2 => .L 2 0 4 6
      | 3 => .L 0 0 0 1
      | 4 => .L 0 0 0 2
      | 5 => .L 0 0 0 3
      | 6 => .L 0 0 0 4
      | _ => .L 0 0 0 5
    | 2 => match slo.val with
      | 0 => .L 0 0 0 6
      | 1 => .L 0 0 0 7
      | 2 => .L 0 1 1 0
      | 3 => .L 0 1 2 0
      | 4 => .L 0 1 3 0
      | 5 => .L 0 1 4 0
      | 6 => .L 0 1 5 0
      | _ => .L 0 1 6 0
    | _ => match slo.val with
      | 0 => .L 0 1 7 0
      | 1 => .L 0 2 1 1
      | 2 => .L 0 2 2 2
      | 3 => .L 0 2 3 3
      | 4 => .L 0 2 4 4
      | 5 => .L 0 2 5 5
      | 6 => .L 0 2 6 6
      | _ => .L 0 2 7 7
  | 1 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 0 1 0
      | 1 => .Q 5 0 1 1 2
      | 2 => .Q 5 0 2 3 0
      | 3 => .Q 5 0 3 3 1
      | 4 => .Q 5 0 4 1 4
      | 5 => .Q 5 0 5 1 6
      | 6 => .Q 5 0 6 3 4
      | _ => .Q 5 0 7 3 5
    | 1 => match slo.val with
      | 0 => .Q 2 4 2 5 0
      | 1 => .Q 2 4 4 5 2
      | 2 => .Q 2 4 6 5 4
      | 3 => .Q 1 0 1 1 2
      | 4 => .Q 1 0 2 3 1
      | 5 => .Q 1 0 3 3 6
      | 6 => .Q 1 0 4 3 7
      | _ => .Q 1 0 5 5 1
    | 2 => match slo.val with
      | 0 => .Q 1 0 6 7 1
      | 1 => .Q 0 0 7 7 5
      | 2 => .Q 4 1 0 4 3
      | 3 => .Q 3 2 0 7 6
      | 4 => .Q 4 3 0 2 6
      | 5 => .Q 4 4 0 1 3
      | 6 => .Q 4 5 0 2 4
      | _ => .Q 4 6 0 5 1
    | _ => match slo.val with
      | 0 => .Q 4 7 0 4 2
      | 1 => .Q 7 1 1 4 3
      | 2 => .Q 6 2 2 7 6
      | 3 => .Q 7 3 3 2 6
      | 4 => .Q 7 4 4 1 3
      | 5 => .Q 7 5 5 2 4
      | 6 => .Q 7 6 6 5 1
      | _ => .Q 7 7 7 4 2
  | 2 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 0 6 0
      | 1 => .Q 8 0 1 6 0
      | 2 => .Q 5 0 2 6 1
      | 3 => .Q 8 0 3 6 1
      | 4 => .Q 5 0 4 6 2
      | 5 => .Q 8 0 5 6 2
      | 6 => .Q 5 0 6 6 3
      | _ => .Q 8 0 7 6 3
    | 1 => match slo.val with
      | 0 => .Q 2 4 2 7 0
      | 1 => .Q 2 4 4 7 1
      | 2 => .Q 2 4 6 7 4
      | 3 => .Q 1 0 1 2 3
      | 4 => .Q 0 0 2 2 4
      | 5 => .Q 0 0 3 7 4
      | 6 => .Q 0 0 4 3 7
      | _ => .Q 1 0 5 2 7
    | 2 => match slo.val with
      | 0 => .Q 0 0 6 6 7
      | 1 => .Q 1 0 7 7 5
      | 2 => .Q 3 1 0 7 2
      | 3 => .Q 4 2 0 5 4
      | 4 => .Q 4 3 0 1 5
      | 5 => .Q 4 4 0 6 7
      | 6 => .Q 3 5 0 2 4
      | _ => .Q 3 6 0 5 1
    | _ => match slo.val with
      | 0 => .Q 3 7 0 1 2
      | 1 => .Q 6 1 1 7 2
      | 2 => .Q 7 2 2 5 4
      | 3 => .Q 7 3 3 1 5
      | 4 => .Q 7 4 4 6 7
      | 5 => .Q 6 5 5 2 4
      | 6 => .Q 6 6 6 5 1
      | _ => .Q 6 7 7 1 2
  | 3 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 0 2 0
      | 1 => .Q 8 0 0 2 0
      | 2 => .Q 5 0 2 2 1
      | 3 => .Q 8 0 2 2 1
      | 4 => .Q 5 0 4 2 4
      | 5 => .Q 8 0 4 2 4
      | 6 => .Q 5 0 6 2 5
      | _ => .Q 8 0 6 2 5
    | 1 => match slo.val with
      | 0 => .Q 2 4 2 6 0
      | 1 => .Q 2 4 4 6 1
      | 2 => .Q 2 4 6 6 4
      | 3 => .Q 0 0 1 1 2
      | 4 => .Q 1 0 2 2 4
      | 5 => .Q 1 0 3 6 5
      | 6 => .Q 1 0 4 6 2
      | _ => .Q 0 0 5 2 7
    | 2 => match slo.val with
      | 0 => .Q 1 0 6 5 3
      | 1 => .Q 1 0 7 5 2
      | 2 => .Q 4 1 0 7 2
      | 3 => .Q 4 2 0 3 6
      | 4 => .Q 3 3 0 2 6
      | 5 => .Q 3 4 0 6 7
      | 6 => .Q 4 5 0 3 4
      | _ => .Q 4 6 0 4 7
    | _ => match slo.val with
      | 0 => .Q 4 7 0 1 2
      | 1 => .Q 7 1 1 7 2
      | 2 => .Q 7 2 2 3 6
      | 3 => .Q 6 3 3 2 6
      | 4 => .Q 6 4 4 6 7
      | 5 => .Q 7 5 5 3 4
      | 6 => .Q 7 6 6 4 7
      | _ => .Q 7 7 7 1 2
  | 4 => match shi.val with
    | 0 => match slo.val with
      | 0 => .L 2 0 4 0
      | 1 => .Q 2 4 0 1 0
      | 2 => .Q 2 4 0 2 0
      | 3 => .Q 2 4 0 3 0
      | 4 => .L 2 0 4 1
      | 5 => .Q 2 4 1 1 1
      | 6 => .Q 2 4 1 2 1
      | _ => .Q 2 4 1 3 1
    | 1 => match slo.val with
      | 0 => .L 2 0 4 3
      | 1 => .L 2 0 4 5
      | 2 => .L 2 0 4 7
      | 3 => .Q 0 0 1 4 5
      | 4 => .Q 0 0 2 4 6
      | 5 => .Q 0 0 3 6 5
      | 6 => .Q 0 0 4 6 2
      | _ => .Q 0 0 5 5 1
    | 2 => match slo.val with
      | 0 => .Q 0 0 6 7 1
      | 1 => .Q 0 0 7 5 2
      | 2 => .Q 3 1 0 6 3
      | 3 => .Q 3 2 0 5 4
      | 4 => .Q 3 3 0 7 5
      | 5 => .Q 3 4 0 1 3
      | 6 => .Q 3 5 0 3 4
      | _ => .Q 3 6 0 2 1
    | _ => match slo.val with
      | 0 => .Q 3 7 0 3 5
      | 1 => .Q 6 1 1 6 3
      | 2 => .Q 6 2 2 5 4
      | 3 => .Q 6 3 3 7 5
      | 4 => .Q 6 4 4 1 3
      | 5 => .Q 6 5 5 3 4
      | 6 => .Q 6 6 6 2 1
      | _ => .Q 6 7 7 3 5
  | 5 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 8 0 0 1 0
      | 1 => .Q 8 0 1 1 2
      | 2 => .Q 8 0 2 3 0
      | 3 => .Q 8 0 3 3 1
      | 4 => .Q 8 0 4 1 4
      | 5 => .Q 8 0 5 1 6
      | 6 => .Q 8 0 6 3 4
      | _ => .Q 8 0 7 3 5
    | 1 => match slo.val with
      | 0 => .Q 2 4 3 2 2
      | 1 => .Q 2 4 5 2 3
      | 2 => .Q 2 4 7 5 6
      | 3 => .Q 1 0 1 4 5
      | 4 => .Q 1 0 2 4 6
      | 5 => .L 1 0 0 3
      | 6 => .Q 1 0 4 4 3
      | _ => .Q 1 0 5 1 4
    | 2 => match slo.val with
      | 0 => .Q 1 0 6 6 7
      | 1 => .Q 0 0 7 1 6
      | 2 => .L 1 1 1 0
      | 3 => .Q 3 2 0 3 6
      | 4 => .Q 4 3 0 7 5
      | 5 => .Q 4 4 0 5 7
      | 6 => .Q 4 5 0 6 1
      | _ => .Q 4 6 0 2 1
    | _ => match slo.val with
      | 0 => .Q 4 7 0 3 5
      | 1 => .L 1 2 1 1
      | 2 => .Q 6 2 2 3 6
      | 3 => .Q 7 3 3 7 5
      | 4 => .Q 7 4 4 5 7
      | 5 => .Q 7 5 5 6 1
      | 6 => .Q 7 6 6 2 1
      | _ => .Q 7 7 7 3 5
  | 6 => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 1 5 0
      | 1 => .Q 8 0 0 5 0
      | 2 => .Q 5 0 3 5 1
      | 3 => .Q 8 0 2 5 1
      | 4 => .Q 5 0 5 5 2
      | 5 => .Q 8 0 4 5 2
      | 6 => .Q 5 0 7 5 3
      | _ => .Q 8 0 6 5 3
    | 1 => match slo.val with
      | 0 => .Q 2 4 3 1 2
      | 1 => .Q 2 4 5 1 3
      | 2 => .Q 2 4 7 7 5
      | 3 => .L 1 0 0 1
      | 4 => .Q 0 0 2 3 1
      | 5 => .Q 0 0 3 3 6
      | 6 => .Q 0 0 4 4 3
      | _ => .L 1 0 0 5
    | 2 => match slo.val with
      | 0 => .Q 0 0 6 5 3
      | 1 => .L 1 0 0 7
      | 2 => .Q 3 1 0 4 3
      | 3 => .Q 4 2 0 7 6
      | 4 => .L 1 1 3 0
      | 5 => .L 1 1 4 0
      | 6 => .Q 3 5 0 6 1
      | _ => .Q 3 6 0 4 7
    | _ => match slo.val with
      | 0 => .Q 3 7 0 4 2
      | 1 => .Q 6 1 1 4 3
      | 2 => .Q 7 2 2 7 6
      | 3 => .L 1 2 3 3
      | 4 => .L 1 2 4 4
      | 5 => .Q 6 5 5 6 1
      | 6 => .Q 6 6 6 4 7
      | _ => .Q 6 7 7 4 2
  | _ => match shi.val with
    | 0 => match slo.val with
      | 0 => .Q 5 0 1 7 0
      | 1 => .Q 8 0 1 7 0
      | 2 => .Q 5 0 3 7 1
      | 3 => .Q 8 0 3 7 1
      | 4 => .Q 5 0 5 7 2
      | 5 => .Q 8 0 5 7 2
      | 6 => .Q 5 0 7 7 3
      | _ => .Q 8 0 7 7 3
    | 1 => match slo.val with
      | 0 => .Q 2 4 3 3 2
      | 1 => .Q 2 4 5 3 3
      | 2 => .Q 2 4 7 6 5
      | 3 => .Q 0 0 1 2 3
      | 4 => .L 1 0 0 2
      | 5 => .Q 1 0 3 7 4
      | 6 => .L 1 0 0 4
      | _ => .Q 0 0 5 1 4
    | 2 => match slo.val with
      | 0 => .L 1 0 0 6
      | 1 => .Q 1 0 7 1 6
      | 2 => .Q 4 1 0 6 3
      | 3 => .L 1 1 2 0
      | 4 => .Q 3 3 0 1 5
      | 5 => .Q 3 4 0 5 7
      | 6 => .L 1 1 5 0
      | _ => .L 1 1 6 0
    | _ => match slo.val with
      | 0 => .L 1 1 7 0
      | 1 => .Q 7 1 1 6 3
      | 2 => .L 1 2 2 2
      | 3 => .Q 6 3 3 1 5
      | 4 => .Q 6 4 4 5 7
      | 5 => .L 1 2 5 5
      | 6 => .L 1 2 6 6
      | _ => .L 1 2 7 7

/-- Grouping of all 792 atoms across the 576 coset cells `(r, u, b)`. -/
def cellSpec (r : Fin 9) (u b : Fin 8) : CellData :=
  match r.val with
  | 0 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (0, 1) false (0, 2) false (0, 3) true
      | 1 => .four (0, 11) false (3, 11) true (4, 11) true (7, 11) true
      | 2 => .four (0, 12) false (2, 12) true (4, 12) true (6, 12) true
      | 3 => .four (0, 13) false (2, 13) true (4, 13) true (6, 13) true
      | 4 => .four (0, 14) false (2, 14) true (4, 14) true (6, 14) true
      | 5 => .four (0, 15) false (3, 15) true (4, 15) true (7, 15) true
      | 6 => .four (0, 16) false (2, 16) true (4, 16) true (6, 16) true
      | _ => .four (0, 17) false (1, 17) true (4, 17) true (5, 17) true
    | 1 => match b.val with
      | 0 => .one (0, 18) true
      | 1 => .one (0, 25) true
      | 2 => .one (3, 11) false
      | 3 => .one (3, 11) false
      | 4 => .one (7, 15) false
      | 5 => .one (7, 15) true
      | 6 => .one (5, 17) false
      | _ => .one (5, 17) true
    | 2 => match b.val with
      | 0 => .one (0, 19) true
      | 1 => .one (7, 11) false
      | 2 => .one (0, 26) true
      | 3 => .one (7, 11) false
      | 4 => .one (2, 12) false
      | 5 => .one (3, 15) false
      | 6 => .one (2, 12) true
      | _ => .one (3, 15) false
    | 3 => match b.val with
      | 0 => .one (0, 20) true
      | 1 => .one (6, 12) false
      | 2 => .one (6, 12) true
      | 3 => .one (0, 27) true
      | 4 => .one (2, 14) false
      | 5 => .one (6, 13) false
      | 6 => .one (6, 13) false
      | _ => .one (2, 14) false
    | 4 => match b.val with
      | 0 => .one (0, 21) true
      | 1 => .one (4, 11) false
      | 2 => .one (4, 12) false
      | 3 => .one (6, 14) false
      | 4 => .one (0, 28) true
      | 5 => .one (4, 11) false
      | 6 => .one (4, 12) false
      | _ => .one (6, 14) false
    | 5 => match b.val with
      | 0 => .one (0, 22) true
      | 1 => .one (4, 15) false
      | 2 => .one (4, 17) false
      | 3 => .one (6, 16) false
      | 4 => .one (4, 15) true
      | 5 => .one (0, 29) true
      | 6 => .one (6, 16) true
      | _ => .one (4, 17) true
    | 6 => match b.val with
      | 0 => .one (0, 23) true
      | 1 => .one (2, 16) true
      | 2 => .one (4, 14) false
      | 3 => .one (4, 13) false
      | 4 => .one (4, 14) true
      | 5 => .one (4, 13) false
      | 6 => .one (0, 30) true
      | _ => .one (2, 16) false
    | _ => match b.val with
      | 0 => .one (0, 24) true
      | 1 => .one (4, 16) false
      | 2 => .one (1, 17) true
      | 3 => .one (2, 13) true
      | 4 => .one (2, 13) false
      | 5 => .one (1, 17) false
      | 6 => .one (4, 16) true
      | _ => .one (0, 31) true
  | 1 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 4) false (0, 5) false (0, 6) false (0, 7) true
      | 1 => .four (1, 11) true (2, 11) true (5, 11) true (6, 11) false
      | 2 => .four (1, 12) true (3, 12) true (5, 12) true (7, 12) false
      | 3 => .four (1, 13) true (3, 13) true (5, 13) false (7, 13) true
      | 4 => .four (1, 14) true (3, 14) true (5, 14) true (7, 14) false
      | 5 => .four (1, 15) true (2, 15) true (5, 15) true (6, 15) false
      | 6 => .four (1, 16) true (3, 16) true (5, 16) true (7, 16) false
      | _ => .four (2, 17) true (3, 17) true (6, 17) false (7, 17) true
    | 1 => match b.val with
      | 0 => .one (5, 18) true
      | 1 => .one (5, 25) true
      | 2 => .one (1, 11) false
      | 3 => .one (1, 11) true
      | 4 => .one (5, 15) false
      | 5 => .one (5, 15) true
      | 6 => .one (7, 17) false
      | _ => .one (7, 17) true
    | 2 => match b.val with
      | 0 => .one (7, 19) true
      | 1 => .one (2, 11) false
      | 2 => .one (7, 26) true
      | 3 => .one (2, 11) false
      | 4 => .one (3, 12) false
      | 5 => .one (2, 15) false
      | 6 => .one (3, 12) true
      | _ => .one (2, 15) false
    | 3 => match b.val with
      | 0 => .one (6, 20) true
      | 1 => .one (1, 12) false
      | 2 => .one (1, 12) false
      | 3 => .one (6, 27) true
      | 4 => .one (1, 14) false
      | 5 => .one (1, 13) true
      | 6 => .one (1, 13) false
      | _ => .one (1, 14) false
    | 4 => match b.val with
      | 0 => .one (6, 21) true
      | 1 => .one (5, 11) false
      | 2 => .one (5, 12) false
      | 3 => .one (5, 14) false
      | 4 => .one (6, 28) true
      | 5 => .one (5, 11) false
      | 6 => .one (5, 12) false
      | _ => .one (5, 14) false
    | 5 => match b.val with
      | 0 => .one (7, 22) true
      | 1 => .one (1, 15) false
      | 2 => .one (3, 17) false
      | 3 => .one (3, 16) false
      | 4 => .one (1, 15) true
      | 5 => .one (7, 29) true
      | 6 => .one (3, 16) false
      | _ => .one (3, 17) true
    | 6 => match b.val with
      | 0 => .one (7, 23) true
      | 1 => .one (5, 16) false
      | 2 => .one (3, 14) false
      | 3 => .one (3, 13) true
      | 4 => .one (3, 14) false
      | 5 => .one (3, 13) false
      | 6 => .one (7, 30) true
      | _ => .one (5, 16) false
    | _ => match b.val with
      | 0 => .one (7, 24) true
      | 1 => .one (1, 16) false
      | 2 => .one (2, 17) true
      | 3 => .one (7, 13) false
      | 4 => .one (7, 13) false
      | 5 => .one (2, 17) false
      | 6 => .one (1, 16) false
      | _ => .one (7, 31) true
  | 2 => match u.val with
    | 0 => match b.val with
      | 0 => .one (0, 0) true
      | 1 => .one (0, 1) true
      | 2 => .one (0, 2) true
      | 3 => .one (0, 3) true
      | 4 => .one (0, 4) true
      | 5 => .one (0, 5) true
      | 6 => .one (0, 6) true
      | _ => .one (0, 7) true
    | 1 => match b.val with
      | 0 => .one (4, 1) false
      | 1 => .one (4, 5) false
      | 2 => .one (6, 8) false
      | 3 => .one (6, 9) false
      | 4 => .one (4, 5) true
      | 5 => .one (4, 1) true
      | 6 => .one (6, 9) true
      | _ => .one (6, 8) true
    | 2 => match b.val with
      | 0 => .one (4, 2) false
      | 1 => .one (4, 6) false
      | 2 => .one (5, 8) false
      | 3 => .one (5, 9) false
      | 4 => .one (5, 8) false
      | 5 => .one (5, 9) false
      | 6 => .one (4, 2) true
      | _ => .one (4, 6) true
    | 3 => match b.val with
      | 0 => .one (4, 3) false
      | 1 => .one (4, 7) false
      | 2 => .one (7, 8) false
      | 3 => .one (7, 9) false
      | 4 => .one (7, 9) true
      | 5 => .one (7, 8) true
      | 6 => .one (4, 7) true
      | _ => .one (4, 3) true
    | 4 => match b.val with
      | 0 => .four (4, 0) false (4, 1) true (4, 2) true (4, 3) true
      | 1 => .four (4, 4) false (4, 5) true (4, 6) true (4, 7) true
      | 2 => .four (0, 8) false (1, 8) true (2, 8) true (3, 8) true
      | 3 => .four (4, 8) false (5, 8) true (6, 8) true (7, 8) true
      | 4 => .four (0, 9) false (1, 9) true (2, 9) true (3, 9) true
      | 5 => .four (4, 9) false (5, 9) true (6, 9) true (7, 9) true
      | 6 => .four (0, 10) false (1, 10) true (2, 10) true (3, 10) true
      | _ => .four (4, 10) false (5, 10) true (6, 10) true (7, 10) true
    | 5 => match b.val with
      | 0 => .one (1, 8) false
      | 1 => .one (1, 8) false
      | 2 => .one (1, 9) false
      | 3 => .one (1, 9) false
      | 4 => .one (1, 10) false
      | 5 => .one (1, 10) false
      | 6 => .one (5, 10) false
      | _ => .one (5, 10) true
    | 6 => match b.val with
      | 0 => .one (3, 8) false
      | 1 => .one (3, 9) false
      | 2 => .one (3, 8) true
      | 3 => .one (3, 9) true
      | 4 => .one (3, 10) false
      | 5 => .one (7, 10) false
      | 6 => .one (3, 10) true
      | _ => .one (7, 10) true
    | _ => match b.val with
      | 0 => .one (2, 8) false
      | 1 => .one (2, 9) false
      | 2 => .one (2, 9) false
      | 3 => .one (2, 8) true
      | 4 => .one (2, 10) false
      | 5 => .one (6, 10) false
      | 6 => .one (6, 10) true
      | _ => .one (2, 10) true
  | 3 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (0, 1) false (0, 2) false (0, 3) true
      | 1 => .one (0, 11) true
      | 2 => .one (0, 12) true
      | 3 => .one (0, 13) true
      | 4 => .one (0, 14) true
      | 5 => .one (0, 15) true
      | 6 => .one (0, 16) true
      | _ => .one (0, 17) true
    | 1 => match b.val with
      | 0 => .four (0, 18) false (2, 18) true (4, 18) true (6, 18) true
      | 1 => .one (0, 25) true
      | 2 => .one (2, 24) false
      | 3 => .one (4, 21) false
      | 4 => .one (2, 24) true
      | 5 => .one (7, 20) false
      | 6 => .one (4, 21) true
      | _ => .one (7, 20) true
    | 2 => match b.val with
      | 0 => .four (0, 19) false (1, 19) true (4, 19) true (5, 19) true
      | 1 => .one (4, 23) false
      | 2 => .one (0, 26) true
      | 3 => .one (2, 22) false
      | 4 => .one (2, 22) false
      | 5 => .one (4, 23) true
      | 6 => .one (3, 20) false
      | _ => .one (3, 20) false
    | 3 => match b.val with
      | 0 => .four (0, 20) false (3, 20) true (4, 20) true (7, 20) true
      | 1 => .one (4, 24) true
      | 2 => .one (4, 22) true
      | 3 => .one (0, 27) true
      | 4 => .one (4, 22) false
      | 5 => .one (4, 24) false
      | 6 => .one (5, 19) false
      | _ => .one (5, 19) true
    | 4 => match b.val with
      | 0 => .four (0, 21) false (3, 21) true (4, 21) true (7, 21) true
      | 1 => .one (6, 24) true
      | 2 => .one (6, 24) false
      | 3 => .one (6, 18) false
      | 4 => .one (0, 28) true
      | 5 => .one (6, 23) false
      | 6 => .one (6, 18) true
      | _ => .one (6, 23) false
    | 5 => match b.val with
      | 0 => .four (0, 22) false (2, 22) true (4, 22) true (6, 22) true
      | 1 => .one (2, 23) false
      | 2 => .one (2, 23) true
      | 3 => .one (4, 19) false
      | 4 => .one (4, 19) false
      | 5 => .one (0, 29) true
      | 6 => .one (7, 21) false
      | _ => .one (7, 21) false
    | 6 => match b.val with
      | 0 => .four (0, 23) false (2, 23) true (4, 23) true (6, 23) true
      | 1 => .one (6, 22) false
      | 2 => .one (6, 22) false
      | 3 => .one (4, 18) false
      | 4 => .one (4, 18) false
      | 5 => .one (3, 21) true
      | 6 => .one (0, 30) true
      | _ => .one (3, 21) false
    | _ => match b.val with
      | 0 => .four (0, 24) false (2, 24) true (4, 24) true (6, 24) true
      | 1 => .one (4, 20) false
      | 2 => .one (2, 18) false
      | 3 => .one (1, 19) false
      | 4 => .one (2, 18) false
      | 5 => .one (4, 20) false
      | 6 => .one (1, 19) false
      | _ => .one (0, 31) true
  | 4 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 4) false (0, 5) false (0, 6) false (0, 7) true
      | 1 => .one (6, 11) true
      | 2 => .one (7, 12) true
      | 3 => .one (5, 13) true
      | 4 => .one (7, 14) true
      | 5 => .one (6, 15) true
      | 6 => .one (7, 16) true
      | _ => .one (6, 17) true
    | 1 => match b.val with
      | 0 => .four (1, 18) true (3, 18) true (5, 18) false (7, 18) true
      | 1 => .one (5, 25) true
      | 2 => .one (3, 24) false
      | 3 => .one (1, 21) false
      | 4 => .one (3, 24) true
      | 5 => .one (2, 20) false
      | 6 => .one (1, 21) false
      | _ => .one (2, 20) true
    | 2 => match b.val with
      | 0 => .four (2, 19) true (3, 19) true (6, 19) true (7, 19) false
      | 1 => .one (5, 23) false
      | 2 => .one (7, 26) true
      | 3 => .one (1, 22) true
      | 4 => .one (1, 22) false
      | 5 => .one (5, 23) false
      | 6 => .one (1, 20) false
      | _ => .one (1, 20) true
    | 3 => match b.val with
      | 0 => .four (1, 20) true (2, 20) true (5, 20) true (6, 20) false
      | 1 => .one (5, 24) false
      | 2 => .one (3, 22) false
      | 3 => .one (6, 27) true
      | 4 => .one (3, 22) false
      | 5 => .one (5, 24) false
      | 6 => .one (3, 19) false
      | _ => .one (3, 19) true
    | 4 => match b.val with
      | 0 => .four (1, 21) true (2, 21) true (5, 21) true (6, 21) false
      | 1 => .one (1, 24) true
      | 2 => .one (1, 24) false
      | 3 => .one (1, 18) false
      | 4 => .one (6, 28) true
      | 5 => .one (3, 23) false
      | 6 => .one (1, 18) true
      | _ => .one (3, 23) false
    | 5 => match b.val with
      | 0 => .four (1, 22) true (3, 22) true (5, 22) true (7, 22) false
      | 1 => .one (1, 23) false
      | 2 => .one (1, 23) false
      | 3 => .one (2, 19) true
      | 4 => .one (2, 19) false
      | 5 => .one (7, 29) true
      | 6 => .one (5, 21) true
      | _ => .one (5, 21) false
    | 6 => match b.val with
      | 0 => .four (1, 23) true (3, 23) true (5, 23) true (7, 23) false
      | 1 => .one (5, 22) false
      | 2 => .one (5, 22) true
      | 3 => .one (7, 18) false
      | 4 => .one (7, 18) true
      | 5 => .one (2, 21) false
      | 6 => .one (7, 30) true
      | _ => .one (2, 21) false
    | _ => match b.val with
      | 0 => .four (1, 24) true (3, 24) true (5, 24) true (7, 24) false
      | 1 => .one (5, 20) true
      | 2 => .one (3, 18) false
      | 3 => .one (6, 19) true
      | 4 => .one (3, 18) false
      | 5 => .one (5, 20) false
      | 6 => .one (6, 19) false
      | _ => .one (7, 31) true
  | 5 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (1, 0) true (2, 0) true (3, 0) true
      | 1 => .four (0, 1) false (1, 1) true (6, 0) true (7, 0) true
      | 2 => .four (0, 2) false (1, 2) true (2, 2) true (3, 2) true
      | 3 => .four (0, 3) false (1, 3) true (6, 2) true (7, 2) true
      | 4 => .four (0, 4) false (1, 4) true (2, 4) true (3, 4) true
      | 5 => .four (0, 5) false (1, 5) true (6, 4) true (7, 4) true
      | 6 => .four (0, 6) false (1, 6) true (2, 6) true (3, 6) true
      | _ => .four (0, 7) false (1, 7) true (6, 6) true (7, 6) true
    | 1 => match b.val with
      | 0 => .one (1, 0) false
      | 1 => .one (1, 0) false
      | 2 => .one (1, 1) false
      | 3 => .one (1, 1) true
      | 4 => .one (1, 4) false
      | 5 => .one (1, 4) false
      | 6 => .one (1, 5) false
      | _ => .one (1, 5) true
    | 2 => match b.val with
      | 0 => .one (3, 0) false
      | 1 => .one (3, 2) false
      | 2 => .one (3, 0) false
      | 3 => .one (3, 2) false
      | 4 => .one (3, 4) false
      | 5 => .one (3, 6) false
      | 6 => .one (3, 4) false
      | _ => .one (3, 6) false
    | 3 => match b.val with
      | 0 => .one (1, 2) false
      | 1 => .one (1, 3) false
      | 2 => .one (1, 3) true
      | 3 => .one (1, 2) false
      | 4 => .one (1, 6) false
      | 5 => .one (1, 7) false
      | 6 => .one (1, 7) true
      | _ => .one (1, 6) false
    | 4 => match b.val with
      | 0 => .one (4, 0) true
      | 1 => .one (4, 4) true
      | 2 => .one (0, 8) true
      | 3 => .one (4, 8) true
      | 4 => .one (0, 9) true
      | 5 => .one (4, 9) true
      | 6 => .one (0, 10) true
      | _ => .one (4, 10) true
    | 5 => match b.val with
      | 0 => .one (6, 0) false
      | 1 => .one (6, 2) false
      | 2 => .one (6, 4) false
      | 3 => .one (6, 6) false
      | 4 => .one (6, 2) true
      | 5 => .one (6, 0) false
      | 6 => .one (6, 6) true
      | _ => .one (6, 4) false
    | 6 => match b.val with
      | 0 => .one (2, 0) false
      | 1 => .one (2, 2) false
      | 2 => .one (2, 4) false
      | 3 => .one (2, 6) false
      | 4 => .one (2, 4) false
      | 5 => .one (2, 6) true
      | 6 => .one (2, 0) false
      | _ => .one (2, 2) true
    | _ => match b.val with
      | 0 => .one (7, 0) false
      | 1 => .one (7, 2) false
      | 2 => .one (7, 4) false
      | 3 => .one (7, 6) false
      | 4 => .one (7, 6) true
      | 5 => .one (7, 4) false
      | 6 => .one (7, 2) false
      | _ => .one (7, 0) true
  | 6 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (0, 1) false (0, 2) false (0, 3) true
      | 1 => .one (0, 11) true
      | 2 => .one (0, 12) true
      | 3 => .one (0, 13) true
      | 4 => .one (0, 14) true
      | 5 => .one (0, 15) true
      | 6 => .one (0, 16) true
      | _ => .one (0, 17) true
    | 1 => match b.val with
      | 0 => .one (0, 18) true
      | 1 => .four (0, 25) false (2, 25) true (4, 25) true (6, 25) true
      | 2 => .one (2, 31) false
      | 3 => .one (4, 28) false
      | 4 => .one (2, 31) false
      | 5 => .one (7, 27) false
      | 6 => .one (4, 28) false
      | _ => .one (7, 27) true
    | 2 => match b.val with
      | 0 => .one (0, 19) true
      | 1 => .one (4, 30) false
      | 2 => .four (0, 26) false (1, 26) true (4, 26) true (5, 26) true
      | 3 => .one (2, 29) false
      | 4 => .one (2, 29) false
      | 5 => .one (4, 30) false
      | 6 => .one (3, 27) false
      | _ => .one (3, 27) false
    | 3 => match b.val with
      | 0 => .one (0, 20) true
      | 1 => .one (4, 31) false
      | 2 => .one (4, 29) false
      | 3 => .four (0, 27) false (3, 27) true (4, 27) true (7, 27) true
      | 4 => .one (4, 29) false
      | 5 => .one (4, 31) false
      | 6 => .one (5, 26) false
      | _ => .one (5, 26) true
    | 4 => match b.val with
      | 0 => .one (0, 21) true
      | 1 => .one (6, 31) true
      | 2 => .one (6, 31) false
      | 3 => .one (6, 25) false
      | 4 => .four (0, 28) false (3, 28) true (4, 28) true (7, 28) true
      | 5 => .one (6, 30) false
      | 6 => .one (6, 25) true
      | _ => .one (6, 30) false
    | 5 => match b.val with
      | 0 => .one (0, 22) true
      | 1 => .one (2, 30) false
      | 2 => .one (2, 30) false
      | 3 => .one (4, 26) false
      | 4 => .one (4, 26) false
      | 5 => .four (0, 29) false (2, 29) true (4, 29) true (6, 29) true
      | 6 => .one (7, 28) true
      | _ => .one (7, 28) false
    | 6 => match b.val with
      | 0 => .one (0, 23) true
      | 1 => .one (6, 29) false
      | 2 => .one (6, 29) true
      | 3 => .one (4, 25) false
      | 4 => .one (4, 25) false
      | 5 => .one (3, 28) true
      | 6 => .four (0, 30) false (2, 30) true (4, 30) true (6, 30) true
      | _ => .one (3, 28) false
    | _ => match b.val with
      | 0 => .one (0, 24) true
      | 1 => .one (4, 27) false
      | 2 => .one (2, 25) false
      | 3 => .one (1, 26) false
      | 4 => .one (2, 25) false
      | 5 => .one (4, 27) false
      | 6 => .one (1, 26) false
      | _ => .four (0, 31) false (2, 31) true (4, 31) true (6, 31) true
  | 7 => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 4) false (0, 5) false (0, 6) false (0, 7) true
      | 1 => .one (6, 11) true
      | 2 => .one (7, 12) true
      | 3 => .one (5, 13) true
      | 4 => .one (7, 14) true
      | 5 => .one (6, 15) true
      | 6 => .one (7, 16) true
      | _ => .one (6, 17) true
    | 1 => match b.val with
      | 0 => .one (5, 18) true
      | 1 => .four (1, 25) true (3, 25) true (5, 25) false (7, 25) true
      | 2 => .one (3, 31) false
      | 3 => .one (1, 28) false
      | 4 => .one (3, 31) true
      | 5 => .one (2, 27) false
      | 6 => .one (1, 28) false
      | _ => .one (2, 27) false
    | 2 => match b.val with
      | 0 => .one (7, 19) true
      | 1 => .one (5, 30) false
      | 2 => .four (2, 26) true (3, 26) true (6, 26) true (7, 26) false
      | 3 => .one (1, 29) false
      | 4 => .one (1, 29) false
      | 5 => .one (5, 30) true
      | 6 => .one (1, 27) false
      | _ => .one (1, 27) false
    | 3 => match b.val with
      | 0 => .one (6, 20) true
      | 1 => .one (5, 31) false
      | 2 => .one (3, 29) true
      | 3 => .four (1, 27) true (2, 27) true (5, 27) true (6, 27) false
      | 4 => .one (3, 29) false
      | 5 => .one (5, 31) false
      | 6 => .one (3, 26) false
      | _ => .one (3, 26) false
    | 4 => match b.val with
      | 0 => .one (6, 21) true
      | 1 => .one (1, 31) false
      | 2 => .one (1, 31) false
      | 3 => .one (1, 25) false
      | 4 => .four (1, 28) true (2, 28) true (5, 28) true (6, 28) false
      | 5 => .one (3, 30) true
      | 6 => .one (1, 25) false
      | _ => .one (3, 30) false
    | 5 => match b.val with
      | 0 => .one (7, 22) true
      | 1 => .one (1, 30) false
      | 2 => .one (1, 30) false
      | 3 => .one (2, 26) false
      | 4 => .one (2, 26) false
      | 5 => .four (1, 29) true (3, 29) true (5, 29) true (7, 29) false
      | 6 => .one (5, 28) false
      | _ => .one (5, 28) false
    | 6 => match b.val with
      | 0 => .one (7, 23) true
      | 1 => .one (5, 29) false
      | 2 => .one (5, 29) true
      | 3 => .one (7, 25) false
      | 4 => .one (7, 25) false
      | 5 => .one (2, 28) false
      | 6 => .four (1, 30) true (3, 30) true (5, 30) true (7, 30) false
      | _ => .one (2, 28) false
    | _ => match b.val with
      | 0 => .one (7, 24) true
      | 1 => .one (5, 27) false
      | 2 => .one (3, 25) false
      | 3 => .one (6, 26) false
      | 4 => .one (3, 25) true
      | 5 => .one (5, 27) false
      | 6 => .one (6, 26) false
      | _ => .four (1, 31) true (3, 31) true (5, 31) true (7, 31) false
  | _ => match u.val with
    | 0 => match b.val with
      | 0 => .four (0, 0) false (3, 1) true (5, 0) true (6, 1) true
      | 1 => .four (0, 1) false (2, 1) true (5, 1) true (7, 1) true
      | 2 => .four (0, 2) false (3, 3) true (5, 2) true (6, 3) true
      | 3 => .four (0, 3) false (2, 3) true (5, 3) true (7, 3) true
      | 4 => .four (0, 4) false (3, 5) true (5, 4) true (6, 5) true
      | 5 => .four (0, 5) false (2, 5) true (5, 5) true (7, 5) true
      | 6 => .four (0, 6) false (3, 7) true (5, 6) true (6, 7) true
      | _ => .four (0, 7) false (2, 7) true (5, 7) true (7, 7) true
    | 1 => match b.val with
      | 0 => .one (5, 0) false
      | 1 => .one (5, 0) false
      | 2 => .one (5, 1) false
      | 3 => .one (5, 1) true
      | 4 => .one (5, 4) false
      | 5 => .one (5, 4) false
      | 6 => .one (5, 5) false
      | _ => .one (5, 5) true
    | 2 => match b.val with
      | 0 => .one (3, 1) false
      | 1 => .one (3, 3) false
      | 2 => .one (3, 1) false
      | 3 => .one (3, 3) false
      | 4 => .one (3, 5) false
      | 5 => .one (3, 7) false
      | 6 => .one (3, 5) false
      | _ => .one (3, 7) false
    | 3 => match b.val with
      | 0 => .one (5, 2) false
      | 1 => .one (5, 3) false
      | 2 => .one (5, 3) true
      | 3 => .one (5, 2) false
      | 4 => .one (5, 6) false
      | 5 => .one (5, 7) false
      | 6 => .one (5, 7) true
      | _ => .one (5, 6) false
    | 4 => match b.val with
      | 0 => .one (4, 0) true
      | 1 => .one (4, 4) true
      | 2 => .one (0, 8) true
      | 3 => .one (4, 8) true
      | 4 => .one (0, 9) true
      | 5 => .one (4, 9) true
      | 6 => .one (0, 10) true
      | _ => .one (4, 10) true
    | 5 => match b.val with
      | 0 => .one (6, 1) false
      | 1 => .one (6, 3) false
      | 2 => .one (6, 5) false
      | 3 => .one (6, 7) false
      | 4 => .one (6, 3) true
      | 5 => .one (6, 1) false
      | 6 => .one (6, 7) true
      | _ => .one (6, 5) false
    | 6 => match b.val with
      | 0 => .one (2, 1) false
      | 1 => .one (2, 3) false
      | 2 => .one (2, 5) false
      | 3 => .one (2, 7) false
      | 4 => .one (2, 5) false
      | 5 => .one (2, 7) true
      | 6 => .one (2, 1) false
      | _ => .one (2, 3) true
    | _ => match b.val with
      | 0 => .one (7, 1) false
      | 1 => .one (7, 3) false
      | 2 => .one (7, 5) false
      | 3 => .one (7, 7) false
      | 4 => .one (7, 7) true
      | 5 => .one (7, 5) false
      | 6 => .one (7, 3) false
      | _ => .one (7, 1) true

/-- Forward map from packet slots `(τ, 8*shi+slo, k)` to cell slots `((r, u, b), j)`. -/
def toCellRaw (τ : Fin 8) (shi : Fin 4) (slo : Fin 8) (k : Fin 6) : Cell × Fin 4 :=
  match τ.val with
  | 0 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 0), 0) | 1 => ((3, 0, 0), 0) | 2 => ((6, 0, 0), 0) | 3 => ((2, 0, 0), 0) | 4 => ((5, 0, 0), 0) | _ => ((8, 0, 0), 0)
      | 1 => match k.val with | 0 => ((0, 0, 0), 1) | 1 => ((3, 0, 0), 1) | 2 => ((6, 0, 0), 1) | 3 => ((2, 0, 1), 0) | 4 => ((5, 0, 1), 0) | _ => ((8, 0, 1), 0)
      | 2 => match k.val with | 0 => ((0, 0, 0), 2) | 1 => ((3, 0, 0), 2) | 2 => ((6, 0, 0), 2) | 3 => ((2, 0, 2), 0) | 4 => ((5, 0, 2), 0) | _ => ((8, 0, 2), 0)
      | 3 => match k.val with | 0 => ((0, 0, 0), 3) | 1 => ((3, 0, 0), 3) | 2 => ((6, 0, 0), 3) | 3 => ((2, 0, 3), 0) | 4 => ((5, 0, 3), 0) | _ => ((8, 0, 3), 0)
      | 4 => match k.val with | 0 => ((1, 0, 0), 0) | 1 => ((4, 0, 0), 0) | 2 => ((7, 0, 0), 0) | 3 => ((2, 0, 4), 0) | 4 => ((5, 0, 4), 0) | _ => ((8, 0, 4), 0)
      | 5 => match k.val with | 0 => ((1, 0, 0), 1) | 1 => ((4, 0, 0), 1) | 2 => ((7, 0, 0), 1) | 3 => ((2, 0, 5), 0) | 4 => ((5, 0, 5), 0) | _ => ((8, 0, 5), 0)
      | 6 => match k.val with | 0 => ((1, 0, 0), 2) | 1 => ((4, 0, 0), 2) | 2 => ((7, 0, 0), 2) | 3 => ((2, 0, 6), 0) | 4 => ((5, 0, 6), 0) | _ => ((8, 0, 6), 0)
      | _ => match k.val with | 0 => ((1, 0, 0), 3) | 1 => ((4, 0, 0), 3) | 2 => ((7, 0, 0), 3) | 3 => ((2, 0, 7), 0) | 4 => ((5, 0, 7), 0) | _ => ((8, 0, 7), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 0) | 1 => ((5, 4, 2), 0) | _ => ((8, 4, 2), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 0) | 1 => ((5, 4, 4), 0) | _ => ((8, 4, 4), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 0) | 1 => ((5, 4, 6), 0) | _ => ((8, 4, 6), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 0) | 1 => ((3, 0, 1), 0) | _ => ((6, 0, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 0) | 1 => ((3, 0, 2), 0) | _ => ((6, 0, 2), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 0) | 1 => ((3, 0, 3), 0) | _ => ((6, 0, 3), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 0) | 1 => ((3, 0, 4), 0) | _ => ((6, 0, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 0) | 1 => ((3, 0, 5), 0) | _ => ((6, 0, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 0) | 1 => ((3, 0, 6), 0) | _ => ((6, 0, 6), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 0) | 1 => ((3, 0, 7), 0) | _ => ((6, 0, 7), 0)
      | 2 => match k.val with | 0 => ((0, 1, 0), 0) | 1 => ((3, 1, 0), 0) | _ => ((6, 1, 0), 0)
      | 3 => match k.val with | 0 => ((0, 2, 0), 0) | 1 => ((3, 2, 0), 0) | _ => ((6, 2, 0), 0)
      | 4 => match k.val with | 0 => ((0, 3, 0), 0) | 1 => ((3, 3, 0), 0) | _ => ((6, 3, 0), 0)
      | 5 => match k.val with | 0 => ((0, 4, 0), 0) | 1 => ((3, 4, 0), 0) | _ => ((6, 4, 0), 0)
      | 6 => match k.val with | 0 => ((0, 5, 0), 0) | 1 => ((3, 5, 0), 0) | _ => ((6, 5, 0), 0)
      | _ => match k.val with | 0 => ((0, 6, 0), 0) | 1 => ((3, 6, 0), 0) | _ => ((6, 6, 0), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((0, 7, 0), 0) | 1 => ((3, 7, 0), 0) | _ => ((6, 7, 0), 0)
      | 1 => match k.val with | 0 => ((0, 1, 1), 0) | 1 => ((3, 1, 1), 0) | _ => ((6, 1, 1), 0)
      | 2 => match k.val with | 0 => ((0, 2, 2), 0) | 1 => ((3, 2, 2), 0) | _ => ((6, 2, 2), 0)
      | 3 => match k.val with | 0 => ((0, 3, 3), 0) | 1 => ((3, 3, 3), 0) | _ => ((6, 3, 3), 0)
      | 4 => match k.val with | 0 => ((0, 4, 4), 0) | 1 => ((3, 4, 4), 0) | _ => ((6, 4, 4), 0)
      | 5 => match k.val with | 0 => ((0, 5, 5), 0) | 1 => ((3, 5, 5), 0) | _ => ((6, 5, 5), 0)
      | 6 => match k.val with | 0 => ((0, 6, 6), 0) | 1 => ((3, 6, 6), 0) | _ => ((6, 6, 6), 0)
      | _ => match k.val with | 0 => ((0, 7, 7), 0) | 1 => ((3, 7, 7), 0) | _ => ((6, 7, 7), 0)
  | 1 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 0), 1) | 1 => ((5, 1, 0), 0) | _ => ((5, 1, 1), 0)
      | 1 => match k.val with | 0 => ((5, 0, 1), 1) | 1 => ((5, 1, 2), 0) | _ => ((5, 1, 3), 0)
      | 2 => match k.val with | 0 => ((5, 0, 2), 1) | 1 => ((5, 3, 0), 0) | _ => ((5, 3, 3), 0)
      | 3 => match k.val with | 0 => ((5, 0, 3), 1) | 1 => ((5, 3, 1), 0) | _ => ((5, 3, 2), 0)
      | 4 => match k.val with | 0 => ((5, 0, 4), 1) | 1 => ((5, 1, 4), 0) | _ => ((5, 1, 5), 0)
      | 5 => match k.val with | 0 => ((5, 0, 5), 1) | 1 => ((5, 1, 6), 0) | _ => ((5, 1, 7), 0)
      | 6 => match k.val with | 0 => ((5, 0, 6), 1) | 1 => ((5, 3, 4), 0) | _ => ((5, 3, 7), 0)
      | _ => match k.val with | 0 => ((5, 0, 7), 1) | 1 => ((5, 3, 5), 0) | _ => ((5, 3, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 1) | 1 => ((2, 5, 0), 0) | _ => ((2, 5, 1), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 1) | 1 => ((2, 5, 2), 0) | _ => ((2, 5, 3), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 1) | 1 => ((2, 5, 4), 0) | _ => ((2, 5, 5), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 0) | 1 => ((1, 1, 2), 0) | _ => ((1, 1, 3), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 0) | 1 => ((1, 3, 1), 0) | _ => ((1, 3, 2), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 0) | 1 => ((1, 3, 6), 0) | _ => ((1, 3, 5), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 0) | 1 => ((1, 3, 7), 0) | _ => ((1, 3, 4), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 0) | 1 => ((1, 5, 1), 0) | _ => ((1, 5, 4), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 0) | 1 => ((1, 7, 1), 0) | _ => ((1, 7, 6), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 1) | 1 => ((0, 7, 5), 0) | _ => ((0, 7, 2), 0)
      | 2 => match k.val with | 0 => ((4, 1, 0), 0) | 1 => ((4, 4, 3), 0) | _ => ((4, 4, 6), 0)
      | 3 => match k.val with | 0 => ((3, 2, 0), 1) | 1 => ((3, 7, 6), 0) | _ => ((3, 7, 3), 0)
      | 4 => match k.val with | 0 => ((4, 3, 0), 0) | 1 => ((4, 2, 6), 0) | _ => ((4, 2, 7), 0)
      | 5 => match k.val with | 0 => ((4, 4, 0), 0) | 1 => ((4, 1, 3), 0) | _ => ((4, 1, 6), 0)
      | 6 => match k.val with | 0 => ((4, 5, 0), 0) | 1 => ((4, 2, 4), 0) | _ => ((4, 2, 3), 0)
      | _ => match k.val with | 0 => ((4, 6, 0), 0) | 1 => ((4, 5, 1), 0) | _ => ((4, 5, 2), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((4, 7, 0), 0) | 1 => ((4, 4, 2), 0) | _ => ((4, 4, 1), 0)
      | 1 => match k.val with | 0 => ((7, 1, 1), 0) | 1 => ((7, 4, 3), 0) | _ => ((7, 4, 6), 0)
      | 2 => match k.val with | 0 => ((6, 2, 2), 1) | 1 => ((6, 7, 6), 0) | _ => ((6, 7, 3), 0)
      | 3 => match k.val with | 0 => ((7, 3, 3), 0) | 1 => ((7, 2, 6), 0) | _ => ((7, 2, 7), 0)
      | 4 => match k.val with | 0 => ((7, 4, 4), 0) | 1 => ((7, 1, 3), 0) | _ => ((7, 1, 6), 0)
      | 5 => match k.val with | 0 => ((7, 5, 5), 0) | 1 => ((7, 2, 4), 0) | _ => ((7, 2, 3), 0)
      | 6 => match k.val with | 0 => ((7, 6, 6), 0) | 1 => ((7, 5, 1), 0) | _ => ((7, 5, 2), 0)
      | _ => match k.val with | 0 => ((7, 7, 7), 0) | 1 => ((7, 4, 2), 0) | _ => ((7, 4, 1), 0)
  | 2 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 0), 2) | 1 => ((5, 6, 0), 0) | _ => ((5, 6, 6), 0)
      | 1 => match k.val with | 0 => ((8, 0, 1), 1) | 1 => ((8, 6, 0), 0) | _ => ((8, 6, 6), 0)
      | 2 => match k.val with | 0 => ((5, 0, 2), 2) | 1 => ((5, 6, 1), 0) | _ => ((5, 6, 7), 0)
      | 3 => match k.val with | 0 => ((8, 0, 3), 1) | 1 => ((8, 6, 1), 0) | _ => ((8, 6, 7), 0)
      | 4 => match k.val with | 0 => ((5, 0, 4), 2) | 1 => ((5, 6, 2), 0) | _ => ((5, 6, 4), 0)
      | 5 => match k.val with | 0 => ((8, 0, 5), 1) | 1 => ((8, 6, 2), 0) | _ => ((8, 6, 4), 0)
      | 6 => match k.val with | 0 => ((5, 0, 6), 2) | 1 => ((5, 6, 3), 0) | _ => ((5, 6, 5), 0)
      | _ => match k.val with | 0 => ((8, 0, 7), 1) | 1 => ((8, 6, 3), 0) | _ => ((8, 6, 5), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 2) | 1 => ((2, 7, 0), 0) | _ => ((2, 7, 3), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 2) | 1 => ((2, 7, 1), 0) | _ => ((2, 7, 2), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 2) | 1 => ((2, 7, 4), 0) | _ => ((2, 7, 7), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 1) | 1 => ((1, 2, 3), 0) | _ => ((1, 2, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 1) | 1 => ((0, 2, 4), 0) | _ => ((0, 2, 6), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 1) | 1 => ((0, 7, 4), 0) | _ => ((0, 7, 3), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 1) | 1 => ((0, 3, 7), 0) | _ => ((0, 3, 4), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 1) | 1 => ((1, 2, 7), 0) | _ => ((1, 2, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 1) | 1 => ((0, 6, 7), 0) | _ => ((0, 6, 1), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 0) | 1 => ((1, 7, 5), 0) | _ => ((1, 7, 2), 0)
      | 2 => match k.val with | 0 => ((3, 1, 0), 1) | 1 => ((3, 7, 2), 0) | _ => ((3, 7, 4), 0)
      | 3 => match k.val with | 0 => ((4, 2, 0), 0) | 1 => ((4, 5, 4), 0) | _ => ((4, 5, 3), 0)
      | 4 => match k.val with | 0 => ((4, 3, 0), 1) | 1 => ((4, 1, 5), 0) | _ => ((4, 1, 7), 0)
      | 5 => match k.val with | 0 => ((4, 4, 0), 1) | 1 => ((4, 6, 7), 0) | _ => ((4, 6, 5), 0)
      | 6 => match k.val with | 0 => ((3, 5, 0), 1) | 1 => ((3, 2, 4), 0) | _ => ((3, 2, 3), 0)
      | _ => match k.val with | 0 => ((3, 6, 0), 1) | 1 => ((3, 5, 1), 0) | _ => ((3, 5, 2), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((3, 7, 0), 1) | 1 => ((3, 1, 2), 0) | _ => ((3, 1, 4), 0)
      | 1 => match k.val with | 0 => ((6, 1, 1), 1) | 1 => ((6, 7, 2), 0) | _ => ((6, 7, 4), 0)
      | 2 => match k.val with | 0 => ((7, 2, 2), 0) | 1 => ((7, 5, 4), 0) | _ => ((7, 5, 3), 0)
      | 3 => match k.val with | 0 => ((7, 3, 3), 1) | 1 => ((7, 1, 5), 0) | _ => ((7, 1, 7), 0)
      | 4 => match k.val with | 0 => ((7, 4, 4), 1) | 1 => ((7, 6, 7), 0) | _ => ((7, 6, 5), 0)
      | 5 => match k.val with | 0 => ((6, 5, 5), 1) | 1 => ((6, 2, 4), 0) | _ => ((6, 2, 3), 0)
      | 6 => match k.val with | 0 => ((6, 6, 6), 1) | 1 => ((6, 5, 1), 0) | _ => ((6, 5, 2), 0)
      | _ => match k.val with | 0 => ((6, 7, 7), 1) | 1 => ((6, 1, 2), 0) | _ => ((6, 1, 4), 0)
  | 3 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 0), 3) | 1 => ((5, 2, 0), 0) | _ => ((5, 2, 2), 0)
      | 1 => match k.val with | 0 => ((8, 0, 0), 1) | 1 => ((8, 2, 0), 0) | _ => ((8, 2, 2), 0)
      | 2 => match k.val with | 0 => ((5, 0, 2), 3) | 1 => ((5, 2, 1), 0) | _ => ((5, 2, 3), 0)
      | 3 => match k.val with | 0 => ((8, 0, 2), 1) | 1 => ((8, 2, 1), 0) | _ => ((8, 2, 3), 0)
      | 4 => match k.val with | 0 => ((5, 0, 4), 3) | 1 => ((5, 2, 4), 0) | _ => ((5, 2, 6), 0)
      | 5 => match k.val with | 0 => ((8, 0, 4), 1) | 1 => ((8, 2, 4), 0) | _ => ((8, 2, 6), 0)
      | 6 => match k.val with | 0 => ((5, 0, 6), 3) | 1 => ((5, 2, 5), 0) | _ => ((5, 2, 7), 0)
      | _ => match k.val with | 0 => ((8, 0, 6), 1) | 1 => ((8, 2, 5), 0) | _ => ((8, 2, 7), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 2), 3) | 1 => ((2, 6, 0), 0) | _ => ((2, 6, 2), 0)
      | 1 => match k.val with | 0 => ((2, 4, 4), 3) | 1 => ((2, 6, 1), 0) | _ => ((2, 6, 3), 0)
      | 2 => match k.val with | 0 => ((2, 4, 6), 3) | 1 => ((2, 6, 4), 0) | _ => ((2, 6, 6), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 1) | 1 => ((0, 1, 2), 0) | _ => ((0, 1, 3), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 1) | 1 => ((1, 2, 4), 0) | _ => ((1, 2, 6), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 1) | 1 => ((1, 6, 5), 0) | _ => ((1, 6, 3), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 1) | 1 => ((1, 6, 2), 0) | _ => ((1, 6, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 1) | 1 => ((0, 2, 7), 0) | _ => ((0, 2, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 1) | 1 => ((1, 5, 3), 0) | _ => ((1, 5, 6), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 1) | 1 => ((1, 5, 2), 0) | _ => ((1, 5, 7), 0)
      | 2 => match k.val with | 0 => ((4, 1, 0), 1) | 1 => ((4, 7, 2), 0) | _ => ((4, 7, 4), 0)
      | 3 => match k.val with | 0 => ((4, 2, 0), 1) | 1 => ((4, 3, 6), 0) | _ => ((4, 3, 7), 0)
      | 4 => match k.val with | 0 => ((3, 3, 0), 1) | 1 => ((3, 2, 6), 0) | _ => ((3, 2, 7), 0)
      | 5 => match k.val with | 0 => ((3, 4, 0), 1) | 1 => ((3, 6, 7), 0) | _ => ((3, 6, 5), 0)
      | 6 => match k.val with | 0 => ((4, 5, 0), 1) | 1 => ((4, 3, 4), 0) | _ => ((4, 3, 2), 0)
      | _ => match k.val with | 0 => ((4, 6, 0), 1) | 1 => ((4, 4, 7), 0) | _ => ((4, 4, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((4, 7, 0), 1) | 1 => ((4, 1, 2), 0) | _ => ((4, 1, 4), 0)
      | 1 => match k.val with | 0 => ((7, 1, 1), 1) | 1 => ((7, 7, 2), 0) | _ => ((7, 7, 4), 0)
      | 2 => match k.val with | 0 => ((7, 2, 2), 1) | 1 => ((7, 3, 6), 0) | _ => ((7, 3, 7), 0)
      | 3 => match k.val with | 0 => ((6, 3, 3), 1) | 1 => ((6, 2, 6), 0) | _ => ((6, 2, 7), 0)
      | 4 => match k.val with | 0 => ((6, 4, 4), 1) | 1 => ((6, 6, 7), 0) | _ => ((6, 6, 5), 0)
      | 5 => match k.val with | 0 => ((7, 5, 5), 1) | 1 => ((7, 3, 4), 0) | _ => ((7, 3, 2), 0)
      | 6 => match k.val with | 0 => ((7, 6, 6), 1) | 1 => ((7, 4, 7), 0) | _ => ((7, 4, 5), 0)
      | _ => match k.val with | 0 => ((7, 7, 7), 1) | 1 => ((7, 1, 2), 0) | _ => ((7, 1, 4), 0)
  | 4 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 0), 0) | 1 => ((5, 4, 0), 0) | _ => ((8, 4, 0), 0)
      | 1 => match k.val with | 0 => ((2, 4, 0), 1) | 1 => ((2, 1, 0), 0) | _ => ((2, 1, 5), 0)
      | 2 => match k.val with | 0 => ((2, 4, 0), 2) | 1 => ((2, 2, 0), 0) | _ => ((2, 2, 6), 0)
      | 3 => match k.val with | 0 => ((2, 4, 0), 3) | 1 => ((2, 3, 0), 0) | _ => ((2, 3, 7), 0)
      | 4 => match k.val with | 0 => ((2, 4, 1), 0) | 1 => ((5, 4, 1), 0) | _ => ((8, 4, 1), 0)
      | 5 => match k.val with | 0 => ((2, 4, 1), 1) | 1 => ((2, 1, 1), 0) | _ => ((2, 1, 4), 0)
      | 6 => match k.val with | 0 => ((2, 4, 1), 2) | 1 => ((2, 2, 1), 0) | _ => ((2, 2, 7), 0)
      | _ => match k.val with | 0 => ((2, 4, 1), 3) | 1 => ((2, 3, 1), 0) | _ => ((2, 3, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 0) | 1 => ((5, 4, 3), 0) | _ => ((8, 4, 3), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 0) | 1 => ((5, 4, 5), 0) | _ => ((8, 4, 5), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 0) | 1 => ((5, 4, 7), 0) | _ => ((8, 4, 7), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 2) | 1 => ((0, 4, 5), 0) | _ => ((0, 4, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 2) | 1 => ((0, 4, 6), 0) | _ => ((0, 4, 2), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 2) | 1 => ((0, 6, 5), 0) | _ => ((0, 6, 3), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 2) | 1 => ((0, 6, 2), 0) | _ => ((0, 6, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 2) | 1 => ((0, 5, 1), 0) | _ => ((0, 5, 4), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 2) | 1 => ((0, 7, 1), 0) | _ => ((0, 7, 6), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 2) | 1 => ((0, 5, 2), 0) | _ => ((0, 5, 7), 0)
      | 2 => match k.val with | 0 => ((3, 1, 0), 2) | 1 => ((3, 6, 3), 0) | _ => ((3, 6, 4), 0)
      | 3 => match k.val with | 0 => ((3, 2, 0), 2) | 1 => ((3, 5, 4), 0) | _ => ((3, 5, 3), 0)
      | 4 => match k.val with | 0 => ((3, 3, 0), 2) | 1 => ((3, 7, 5), 0) | _ => ((3, 7, 1), 0)
      | 5 => match k.val with | 0 => ((3, 4, 0), 2) | 1 => ((3, 1, 3), 0) | _ => ((3, 1, 6), 0)
      | 6 => match k.val with | 0 => ((3, 5, 0), 2) | 1 => ((3, 3, 4), 0) | _ => ((3, 3, 2), 0)
      | _ => match k.val with | 0 => ((3, 6, 0), 2) | 1 => ((3, 2, 1), 0) | _ => ((3, 2, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((3, 7, 0), 2) | 1 => ((3, 3, 5), 0) | _ => ((3, 3, 1), 0)
      | 1 => match k.val with | 0 => ((6, 1, 1), 2) | 1 => ((6, 6, 3), 0) | _ => ((6, 6, 4), 0)
      | 2 => match k.val with | 0 => ((6, 2, 2), 2) | 1 => ((6, 5, 4), 0) | _ => ((6, 5, 3), 0)
      | 3 => match k.val with | 0 => ((6, 3, 3), 2) | 1 => ((6, 7, 5), 0) | _ => ((6, 7, 1), 0)
      | 4 => match k.val with | 0 => ((6, 4, 4), 2) | 1 => ((6, 1, 3), 0) | _ => ((6, 1, 6), 0)
      | 5 => match k.val with | 0 => ((6, 5, 5), 2) | 1 => ((6, 3, 4), 0) | _ => ((6, 3, 2), 0)
      | 6 => match k.val with | 0 => ((6, 6, 6), 2) | 1 => ((6, 2, 1), 0) | _ => ((6, 2, 5), 0)
      | _ => match k.val with | 0 => ((6, 7, 7), 2) | 1 => ((6, 3, 5), 0) | _ => ((6, 3, 1), 0)
  | 5 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((8, 0, 0), 2) | 1 => ((8, 1, 0), 0) | _ => ((8, 1, 1), 0)
      | 1 => match k.val with | 0 => ((8, 0, 1), 2) | 1 => ((8, 1, 2), 0) | _ => ((8, 1, 3), 0)
      | 2 => match k.val with | 0 => ((8, 0, 2), 2) | 1 => ((8, 3, 0), 0) | _ => ((8, 3, 3), 0)
      | 3 => match k.val with | 0 => ((8, 0, 3), 2) | 1 => ((8, 3, 1), 0) | _ => ((8, 3, 2), 0)
      | 4 => match k.val with | 0 => ((8, 0, 4), 2) | 1 => ((8, 1, 4), 0) | _ => ((8, 1, 5), 0)
      | 5 => match k.val with | 0 => ((8, 0, 5), 2) | 1 => ((8, 1, 6), 0) | _ => ((8, 1, 7), 0)
      | 6 => match k.val with | 0 => ((8, 0, 6), 2) | 1 => ((8, 3, 4), 0) | _ => ((8, 3, 7), 0)
      | _ => match k.val with | 0 => ((8, 0, 7), 2) | 1 => ((8, 3, 5), 0) | _ => ((8, 3, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 1) | 1 => ((2, 2, 2), 0) | _ => ((2, 2, 4), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 1) | 1 => ((2, 2, 3), 0) | _ => ((2, 2, 5), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 1) | 1 => ((2, 5, 6), 0) | _ => ((2, 5, 7), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 2) | 1 => ((1, 4, 5), 0) | _ => ((1, 4, 1), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 2) | 1 => ((1, 4, 6), 0) | _ => ((1, 4, 2), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 2) | 1 => ((4, 0, 3), 0) | _ => ((7, 0, 3), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 2) | 1 => ((1, 4, 3), 0) | _ => ((1, 4, 7), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 2) | 1 => ((1, 1, 4), 0) | _ => ((1, 1, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 2) | 1 => ((1, 6, 7), 0) | _ => ((1, 6, 1), 0)
      | 1 => match k.val with | 0 => ((0, 0, 7), 3) | 1 => ((0, 1, 6), 0) | _ => ((0, 1, 7), 0)
      | 2 => match k.val with | 0 => ((1, 1, 0), 0) | 1 => ((4, 1, 0), 2) | _ => ((7, 1, 0), 0)
      | 3 => match k.val with | 0 => ((3, 2, 0), 3) | 1 => ((3, 3, 6), 0) | _ => ((3, 3, 7), 0)
      | 4 => match k.val with | 0 => ((4, 3, 0), 2) | 1 => ((4, 7, 5), 0) | _ => ((4, 7, 1), 0)
      | 5 => match k.val with | 0 => ((4, 4, 0), 2) | 1 => ((4, 5, 7), 0) | _ => ((4, 5, 6), 0)
      | 6 => match k.val with | 0 => ((4, 5, 0), 2) | 1 => ((4, 6, 1), 0) | _ => ((4, 6, 2), 0)
      | _ => match k.val with | 0 => ((4, 6, 0), 2) | 1 => ((4, 2, 1), 0) | _ => ((4, 2, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((4, 7, 0), 2) | 1 => ((4, 3, 5), 0) | _ => ((4, 3, 1), 0)
      | 1 => match k.val with | 0 => ((1, 1, 1), 0) | 1 => ((4, 1, 1), 0) | _ => ((7, 1, 1), 2)
      | 2 => match k.val with | 0 => ((6, 2, 2), 3) | 1 => ((6, 3, 6), 0) | _ => ((6, 3, 7), 0)
      | 3 => match k.val with | 0 => ((7, 3, 3), 2) | 1 => ((7, 7, 5), 0) | _ => ((7, 7, 1), 0)
      | 4 => match k.val with | 0 => ((7, 4, 4), 2) | 1 => ((7, 5, 7), 0) | _ => ((7, 5, 6), 0)
      | 5 => match k.val with | 0 => ((7, 5, 5), 2) | 1 => ((7, 6, 1), 0) | _ => ((7, 6, 2), 0)
      | 6 => match k.val with | 0 => ((7, 6, 6), 2) | 1 => ((7, 2, 1), 0) | _ => ((7, 2, 5), 0)
      | _ => match k.val with | 0 => ((7, 7, 7), 2) | 1 => ((7, 3, 5), 0) | _ => ((7, 3, 1), 0)
  | 6 => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 1), 2) | 1 => ((5, 5, 0), 0) | _ => ((5, 5, 5), 0)
      | 1 => match k.val with | 0 => ((8, 0, 0), 3) | 1 => ((8, 5, 0), 0) | _ => ((8, 5, 5), 0)
      | 2 => match k.val with | 0 => ((5, 0, 3), 2) | 1 => ((5, 5, 1), 0) | _ => ((5, 5, 4), 0)
      | 3 => match k.val with | 0 => ((8, 0, 2), 3) | 1 => ((8, 5, 1), 0) | _ => ((8, 5, 4), 0)
      | 4 => match k.val with | 0 => ((5, 0, 5), 2) | 1 => ((5, 5, 2), 0) | _ => ((5, 5, 7), 0)
      | 5 => match k.val with | 0 => ((8, 0, 4), 3) | 1 => ((8, 5, 2), 0) | _ => ((8, 5, 7), 0)
      | 6 => match k.val with | 0 => ((5, 0, 7), 2) | 1 => ((5, 5, 3), 0) | _ => ((5, 5, 6), 0)
      | _ => match k.val with | 0 => ((8, 0, 6), 3) | 1 => ((8, 5, 3), 0) | _ => ((8, 5, 6), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 2) | 1 => ((2, 1, 2), 0) | _ => ((2, 1, 7), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 2) | 1 => ((2, 1, 3), 0) | _ => ((2, 1, 6), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 2) | 1 => ((2, 7, 5), 0) | _ => ((2, 7, 6), 0)
      | 3 => match k.val with | 0 => ((1, 0, 1), 3) | 1 => ((4, 0, 1), 0) | _ => ((7, 0, 1), 0)
      | 4 => match k.val with | 0 => ((0, 0, 2), 3) | 1 => ((0, 3, 1), 0) | _ => ((0, 3, 2), 0)
      | 5 => match k.val with | 0 => ((0, 0, 3), 3) | 1 => ((0, 3, 6), 0) | _ => ((0, 3, 5), 0)
      | 6 => match k.val with | 0 => ((0, 0, 4), 3) | 1 => ((0, 4, 3), 0) | _ => ((0, 4, 7), 0)
      | _ => match k.val with | 0 => ((1, 0, 5), 3) | 1 => ((4, 0, 5), 0) | _ => ((7, 0, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((0, 0, 6), 3) | 1 => ((0, 5, 3), 0) | _ => ((0, 5, 6), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 2) | 1 => ((4, 0, 7), 0) | _ => ((7, 0, 7), 0)
      | 2 => match k.val with | 0 => ((3, 1, 0), 3) | 1 => ((3, 4, 3), 0) | _ => ((3, 4, 6), 0)
      | 3 => match k.val with | 0 => ((4, 2, 0), 2) | 1 => ((4, 7, 6), 0) | _ => ((4, 7, 3), 0)
      | 4 => match k.val with | 0 => ((1, 3, 0), 0) | 1 => ((4, 3, 0), 3) | _ => ((7, 3, 0), 0)
      | 5 => match k.val with | 0 => ((1, 4, 0), 0) | 1 => ((4, 4, 0), 3) | _ => ((7, 4, 0), 0)
      | 6 => match k.val with | 0 => ((3, 5, 0), 3) | 1 => ((3, 6, 1), 0) | _ => ((3, 6, 2), 0)
      | _ => match k.val with | 0 => ((3, 6, 0), 3) | 1 => ((3, 4, 7), 0) | _ => ((3, 4, 5), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((3, 7, 0), 3) | 1 => ((3, 4, 2), 0) | _ => ((3, 4, 1), 0)
      | 1 => match k.val with | 0 => ((6, 1, 1), 3) | 1 => ((6, 4, 3), 0) | _ => ((6, 4, 6), 0)
      | 2 => match k.val with | 0 => ((7, 2, 2), 2) | 1 => ((7, 7, 6), 0) | _ => ((7, 7, 3), 0)
      | 3 => match k.val with | 0 => ((1, 3, 3), 0) | 1 => ((4, 3, 3), 0) | _ => ((7, 3, 3), 3)
      | 4 => match k.val with | 0 => ((1, 4, 4), 0) | 1 => ((4, 4, 4), 0) | _ => ((7, 4, 4), 3)
      | 5 => match k.val with | 0 => ((6, 5, 5), 3) | 1 => ((6, 6, 1), 0) | _ => ((6, 6, 2), 0)
      | 6 => match k.val with | 0 => ((6, 6, 6), 3) | 1 => ((6, 4, 7), 0) | _ => ((6, 4, 5), 0)
      | _ => match k.val with | 0 => ((6, 7, 7), 3) | 1 => ((6, 4, 2), 0) | _ => ((6, 4, 1), 0)
  | _ => match shi.val with
    | 0 => match slo.val with
      | 0 => match k.val with | 0 => ((5, 0, 1), 3) | 1 => ((5, 7, 0), 0) | _ => ((5, 7, 7), 0)
      | 1 => match k.val with | 0 => ((8, 0, 1), 3) | 1 => ((8, 7, 0), 0) | _ => ((8, 7, 7), 0)
      | 2 => match k.val with | 0 => ((5, 0, 3), 3) | 1 => ((5, 7, 1), 0) | _ => ((5, 7, 6), 0)
      | 3 => match k.val with | 0 => ((8, 0, 3), 3) | 1 => ((8, 7, 1), 0) | _ => ((8, 7, 6), 0)
      | 4 => match k.val with | 0 => ((5, 0, 5), 3) | 1 => ((5, 7, 2), 0) | _ => ((5, 7, 5), 0)
      | 5 => match k.val with | 0 => ((8, 0, 5), 3) | 1 => ((8, 7, 2), 0) | _ => ((8, 7, 5), 0)
      | 6 => match k.val with | 0 => ((5, 0, 7), 3) | 1 => ((5, 7, 3), 0) | _ => ((5, 7, 4), 0)
      | _ => match k.val with | 0 => ((8, 0, 7), 3) | 1 => ((8, 7, 3), 0) | _ => ((8, 7, 4), 0)
    | 1 => match slo.val with
      | 0 => match k.val with | 0 => ((2, 4, 3), 3) | 1 => ((2, 3, 2), 0) | _ => ((2, 3, 5), 0)
      | 1 => match k.val with | 0 => ((2, 4, 5), 3) | 1 => ((2, 3, 3), 0) | _ => ((2, 3, 4), 0)
      | 2 => match k.val with | 0 => ((2, 4, 7), 3) | 1 => ((2, 6, 5), 0) | _ => ((2, 6, 7), 0)
      | 3 => match k.val with | 0 => ((0, 0, 1), 3) | 1 => ((0, 2, 3), 0) | _ => ((0, 2, 1), 0)
      | 4 => match k.val with | 0 => ((1, 0, 2), 3) | 1 => ((4, 0, 2), 0) | _ => ((7, 0, 2), 0)
      | 5 => match k.val with | 0 => ((1, 0, 3), 3) | 1 => ((1, 7, 4), 0) | _ => ((1, 7, 3), 0)
      | 6 => match k.val with | 0 => ((1, 0, 4), 3) | 1 => ((4, 0, 4), 0) | _ => ((7, 0, 4), 0)
      | _ => match k.val with | 0 => ((0, 0, 5), 3) | 1 => ((0, 1, 4), 0) | _ => ((0, 1, 5), 0)
    | 2 => match slo.val with
      | 0 => match k.val with | 0 => ((1, 0, 6), 3) | 1 => ((4, 0, 6), 0) | _ => ((7, 0, 6), 0)
      | 1 => match k.val with | 0 => ((1, 0, 7), 3) | 1 => ((1, 1, 6), 0) | _ => ((1, 1, 7), 0)
      | 2 => match k.val with | 0 => ((4, 1, 0), 3) | 1 => ((4, 6, 3), 0) | _ => ((4, 6, 4), 0)
      | 3 => match k.val with | 0 => ((1, 2, 0), 0) | 1 => ((4, 2, 0), 3) | _ => ((7, 2, 0), 0)
      | 4 => match k.val with | 0 => ((3, 3, 0), 3) | 1 => ((3, 1, 5), 0) | _ => ((3, 1, 7), 0)
      | 5 => match k.val with | 0 => ((3, 4, 0), 3) | 1 => ((3, 5, 7), 0) | _ => ((3, 5, 6), 0)
      | 6 => match k.val with | 0 => ((1, 5, 0), 0) | 1 => ((4, 5, 0), 3) | _ => ((7, 5, 0), 0)
      | _ => match k.val with | 0 => ((1, 6, 0), 0) | 1 => ((4, 6, 0), 3) | _ => ((7, 6, 0), 0)
    | _ => match slo.val with
      | 0 => match k.val with | 0 => ((1, 7, 0), 0) | 1 => ((4, 7, 0), 3) | _ => ((7, 7, 0), 0)
      | 1 => match k.val with | 0 => ((7, 1, 1), 3) | 1 => ((7, 6, 3), 0) | _ => ((7, 6, 4), 0)
      | 2 => match k.val with | 0 => ((1, 2, 2), 0) | 1 => ((4, 2, 2), 0) | _ => ((7, 2, 2), 3)
      | 3 => match k.val with | 0 => ((6, 3, 3), 3) | 1 => ((6, 1, 5), 0) | _ => ((6, 1, 7), 0)
      | 4 => match k.val with | 0 => ((6, 4, 4), 3) | 1 => ((6, 5, 7), 0) | _ => ((6, 5, 6), 0)
      | 5 => match k.val with | 0 => ((1, 5, 5), 0) | 1 => ((4, 5, 5), 0) | _ => ((7, 5, 5), 3)
      | 6 => match k.val with | 0 => ((1, 6, 6), 0) | 1 => ((4, 6, 6), 0) | _ => ((7, 6, 6), 3)
      | _ => match k.val with | 0 => ((1, 7, 7), 0) | 1 => ((4, 7, 7), 0) | _ => ((7, 7, 7), 3)

/-- Inverse map from cell slots `((r, u, b), j)` to packet slots `((τ, s), k)`. -/
def toPacketRaw (r : Fin 9) (u b : Fin 8) (j : Fin 4) : Label × Fin 6 :=
  match r.val with
  | 0 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 0) | 1 => ((0, 1), 0) | 2 => ((0, 2), 0) | _ => ((0, 3), 0)
      | 1 => match j.val with | 0 => ((0, 11), 0) | 1 => ((3, 11), 0) | 2 => ((4, 11), 0) | _ => ((7, 11), 0)
      | 2 => match j.val with | 0 => ((0, 12), 0) | 1 => ((2, 12), 0) | 2 => ((4, 12), 0) | _ => ((6, 12), 0)
      | 3 => match j.val with | 0 => ((0, 13), 0) | 1 => ((2, 13), 0) | 2 => ((4, 13), 0) | _ => ((6, 13), 0)
      | 4 => match j.val with | 0 => ((0, 14), 0) | 1 => ((2, 14), 0) | 2 => ((4, 14), 0) | _ => ((6, 14), 0)
      | 5 => match j.val with | 0 => ((0, 15), 0) | 1 => ((3, 15), 0) | 2 => ((4, 15), 0) | _ => ((7, 15), 0)
      | 6 => match j.val with | 0 => ((0, 16), 0) | 1 => ((2, 16), 0) | 2 => ((4, 16), 0) | _ => ((6, 16), 0)
      | _ => match j.val with | 0 => ((0, 17), 0) | 1 => ((1, 17), 0) | 2 => ((4, 17), 0) | _ => ((5, 17), 0)
    | 1 => match b.val with
      | 0 => ((0, 18), 0)
      | 1 => ((0, 25), 0)
      | 2 => ((3, 11), 1)
      | 3 => ((3, 11), 2)
      | 4 => ((7, 15), 1)
      | 5 => ((7, 15), 2)
      | 6 => ((5, 17), 1)
      | _ => ((5, 17), 2)
    | 2 => match b.val with
      | 0 => ((0, 19), 0)
      | 1 => ((7, 11), 2)
      | 2 => ((0, 26), 0)
      | 3 => ((7, 11), 1)
      | 4 => ((2, 12), 1)
      | 5 => ((3, 15), 2)
      | 6 => ((2, 12), 2)
      | _ => ((3, 15), 1)
    | 3 => match b.val with
      | 0 => ((0, 20), 0)
      | 1 => ((6, 12), 1)
      | 2 => ((6, 12), 2)
      | 3 => ((0, 27), 0)
      | 4 => ((2, 14), 2)
      | 5 => ((6, 13), 2)
      | 6 => ((6, 13), 1)
      | _ => ((2, 14), 1)
    | 4 => match b.val with
      | 0 => ((0, 21), 0)
      | 1 => ((4, 11), 2)
      | 2 => ((4, 12), 2)
      | 3 => ((6, 14), 1)
      | 4 => ((0, 28), 0)
      | 5 => ((4, 11), 1)
      | 6 => ((4, 12), 1)
      | _ => ((6, 14), 2)
    | 5 => match b.val with
      | 0 => ((0, 22), 0)
      | 1 => ((4, 15), 1)
      | 2 => ((4, 17), 1)
      | 3 => ((6, 16), 1)
      | 4 => ((4, 15), 2)
      | 5 => ((0, 29), 0)
      | 6 => ((6, 16), 2)
      | _ => ((4, 17), 2)
    | 6 => match b.val with
      | 0 => ((0, 23), 0)
      | 1 => ((2, 16), 2)
      | 2 => ((4, 14), 1)
      | 3 => ((4, 13), 2)
      | 4 => ((4, 14), 2)
      | 5 => ((4, 13), 1)
      | 6 => ((0, 30), 0)
      | _ => ((2, 16), 1)
    | _ => match b.val with
      | 0 => ((0, 24), 0)
      | 1 => ((4, 16), 1)
      | 2 => ((1, 17), 2)
      | 3 => ((2, 13), 2)
      | 4 => ((2, 13), 1)
      | 5 => ((1, 17), 1)
      | 6 => ((4, 16), 2)
      | _ => ((0, 31), 0)
  | 1 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 4), 0) | 1 => ((0, 5), 0) | 2 => ((0, 6), 0) | _ => ((0, 7), 0)
      | 1 => match j.val with | 0 => ((1, 11), 0) | 1 => ((2, 11), 0) | 2 => ((5, 11), 0) | _ => ((6, 11), 0)
      | 2 => match j.val with | 0 => ((1, 12), 0) | 1 => ((3, 12), 0) | 2 => ((5, 12), 0) | _ => ((7, 12), 0)
      | 3 => match j.val with | 0 => ((1, 13), 0) | 1 => ((3, 13), 0) | 2 => ((5, 13), 0) | _ => ((7, 13), 0)
      | 4 => match j.val with | 0 => ((1, 14), 0) | 1 => ((3, 14), 0) | 2 => ((5, 14), 0) | _ => ((7, 14), 0)
      | 5 => match j.val with | 0 => ((1, 15), 0) | 1 => ((2, 15), 0) | 2 => ((5, 15), 0) | _ => ((6, 15), 0)
      | 6 => match j.val with | 0 => ((1, 16), 0) | 1 => ((3, 16), 0) | 2 => ((5, 16), 0) | _ => ((7, 16), 0)
      | _ => match j.val with | 0 => ((2, 17), 0) | 1 => ((3, 17), 0) | 2 => ((6, 17), 0) | _ => ((7, 17), 0)
    | 1 => match b.val with
      | 0 => ((5, 18), 0)
      | 1 => ((5, 25), 0)
      | 2 => ((1, 11), 1)
      | 3 => ((1, 11), 2)
      | 4 => ((5, 15), 1)
      | 5 => ((5, 15), 2)
      | 6 => ((7, 17), 1)
      | _ => ((7, 17), 2)
    | 2 => match b.val with
      | 0 => ((7, 19), 0)
      | 1 => ((2, 11), 2)
      | 2 => ((7, 26), 0)
      | 3 => ((2, 11), 1)
      | 4 => ((3, 12), 1)
      | 5 => ((2, 15), 2)
      | 6 => ((3, 12), 2)
      | _ => ((2, 15), 1)
    | 3 => match b.val with
      | 0 => ((6, 20), 0)
      | 1 => ((1, 12), 1)
      | 2 => ((1, 12), 2)
      | 3 => ((6, 27), 0)
      | 4 => ((1, 14), 2)
      | 5 => ((1, 13), 2)
      | 6 => ((1, 13), 1)
      | _ => ((1, 14), 1)
    | 4 => match b.val with
      | 0 => ((6, 21), 0)
      | 1 => ((5, 11), 2)
      | 2 => ((5, 12), 2)
      | 3 => ((5, 14), 1)
      | 4 => ((6, 28), 0)
      | 5 => ((5, 11), 1)
      | 6 => ((5, 12), 1)
      | _ => ((5, 14), 2)
    | 5 => match b.val with
      | 0 => ((7, 22), 0)
      | 1 => ((1, 15), 1)
      | 2 => ((3, 17), 1)
      | 3 => ((3, 16), 1)
      | 4 => ((1, 15), 2)
      | 5 => ((7, 29), 0)
      | 6 => ((3, 16), 2)
      | _ => ((3, 17), 2)
    | 6 => match b.val with
      | 0 => ((7, 23), 0)
      | 1 => ((5, 16), 2)
      | 2 => ((3, 14), 1)
      | 3 => ((3, 13), 2)
      | 4 => ((3, 14), 2)
      | 5 => ((3, 13), 1)
      | 6 => ((7, 30), 0)
      | _ => ((5, 16), 1)
    | _ => match b.val with
      | 0 => ((7, 24), 0)
      | 1 => ((1, 16), 1)
      | 2 => ((2, 17), 2)
      | 3 => ((7, 13), 2)
      | 4 => ((7, 13), 1)
      | 5 => ((2, 17), 1)
      | 6 => ((1, 16), 2)
      | _ => ((7, 31), 0)
  | 2 => match u.val with
    | 0 => match b.val with
      | 0 => ((0, 0), 3)
      | 1 => ((0, 1), 3)
      | 2 => ((0, 2), 3)
      | 3 => ((0, 3), 3)
      | 4 => ((0, 4), 3)
      | 5 => ((0, 5), 3)
      | 6 => ((0, 6), 3)
      | _ => ((0, 7), 3)
    | 1 => match b.val with
      | 0 => ((4, 1), 1)
      | 1 => ((4, 5), 1)
      | 2 => ((6, 8), 1)
      | 3 => ((6, 9), 1)
      | 4 => ((4, 5), 2)
      | 5 => ((4, 1), 2)
      | 6 => ((6, 9), 2)
      | _ => ((6, 8), 2)
    | 2 => match b.val with
      | 0 => ((4, 2), 1)
      | 1 => ((4, 6), 1)
      | 2 => ((5, 8), 1)
      | 3 => ((5, 9), 1)
      | 4 => ((5, 8), 2)
      | 5 => ((5, 9), 2)
      | 6 => ((4, 2), 2)
      | _ => ((4, 6), 2)
    | 3 => match b.val with
      | 0 => ((4, 3), 1)
      | 1 => ((4, 7), 1)
      | 2 => ((7, 8), 1)
      | 3 => ((7, 9), 1)
      | 4 => ((7, 9), 2)
      | 5 => ((7, 8), 2)
      | 6 => ((4, 7), 2)
      | _ => ((4, 3), 2)
    | 4 => match b.val with
      | 0 => match j.val with | 0 => ((4, 0), 0) | 1 => ((4, 1), 0) | 2 => ((4, 2), 0) | _ => ((4, 3), 0)
      | 1 => match j.val with | 0 => ((4, 4), 0) | 1 => ((4, 5), 0) | 2 => ((4, 6), 0) | _ => ((4, 7), 0)
      | 2 => match j.val with | 0 => ((0, 8), 0) | 1 => ((1, 8), 0) | 2 => ((2, 8), 0) | _ => ((3, 8), 0)
      | 3 => match j.val with | 0 => ((4, 8), 0) | 1 => ((5, 8), 0) | 2 => ((6, 8), 0) | _ => ((7, 8), 0)
      | 4 => match j.val with | 0 => ((0, 9), 0) | 1 => ((1, 9), 0) | 2 => ((2, 9), 0) | _ => ((3, 9), 0)
      | 5 => match j.val with | 0 => ((4, 9), 0) | 1 => ((5, 9), 0) | 2 => ((6, 9), 0) | _ => ((7, 9), 0)
      | 6 => match j.val with | 0 => ((0, 10), 0) | 1 => ((1, 10), 0) | 2 => ((2, 10), 0) | _ => ((3, 10), 0)
      | _ => match j.val with | 0 => ((4, 10), 0) | 1 => ((5, 10), 0) | 2 => ((6, 10), 0) | _ => ((7, 10), 0)
    | 5 => match b.val with
      | 0 => ((1, 8), 1)
      | 1 => ((1, 8), 2)
      | 2 => ((1, 9), 1)
      | 3 => ((1, 9), 2)
      | 4 => ((1, 10), 1)
      | 5 => ((1, 10), 2)
      | 6 => ((5, 10), 1)
      | _ => ((5, 10), 2)
    | 6 => match b.val with
      | 0 => ((3, 8), 1)
      | 1 => ((3, 9), 1)
      | 2 => ((3, 8), 2)
      | 3 => ((3, 9), 2)
      | 4 => ((3, 10), 1)
      | 5 => ((7, 10), 1)
      | 6 => ((3, 10), 2)
      | _ => ((7, 10), 2)
    | _ => match b.val with
      | 0 => ((2, 8), 1)
      | 1 => ((2, 9), 1)
      | 2 => ((2, 9), 2)
      | 3 => ((2, 8), 2)
      | 4 => ((2, 10), 1)
      | 5 => ((6, 10), 1)
      | 6 => ((6, 10), 2)
      | _ => ((2, 10), 2)
  | 3 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 1) | 1 => ((0, 1), 1) | 2 => ((0, 2), 1) | _ => ((0, 3), 1)
      | 1 => ((0, 11), 1)
      | 2 => ((0, 12), 1)
      | 3 => ((0, 13), 1)
      | 4 => ((0, 14), 1)
      | 5 => ((0, 15), 1)
      | 6 => ((0, 16), 1)
      | _ => ((0, 17), 1)
    | 1 => match b.val with
      | 0 => match j.val with | 0 => ((0, 18), 1) | 1 => ((2, 18), 0) | 2 => ((4, 18), 0) | _ => ((6, 18), 0)
      | 1 => ((0, 25), 1)
      | 2 => ((2, 24), 1)
      | 3 => ((4, 21), 1)
      | 4 => ((2, 24), 2)
      | 5 => ((7, 20), 1)
      | 6 => ((4, 21), 2)
      | _ => ((7, 20), 2)
    | 2 => match b.val with
      | 0 => match j.val with | 0 => ((0, 19), 1) | 1 => ((1, 19), 0) | 2 => ((4, 19), 0) | _ => ((5, 19), 0)
      | 1 => ((4, 23), 1)
      | 2 => ((0, 26), 1)
      | 3 => ((2, 22), 2)
      | 4 => ((2, 22), 1)
      | 5 => ((4, 23), 2)
      | 6 => ((3, 20), 1)
      | _ => ((3, 20), 2)
    | 3 => match b.val with
      | 0 => match j.val with | 0 => ((0, 20), 1) | 1 => ((3, 20), 0) | 2 => ((4, 20), 0) | _ => ((7, 20), 0)
      | 1 => ((4, 24), 2)
      | 2 => ((4, 22), 2)
      | 3 => ((0, 27), 1)
      | 4 => ((4, 22), 1)
      | 5 => ((4, 24), 1)
      | 6 => ((5, 19), 1)
      | _ => ((5, 19), 2)
    | 4 => match b.val with
      | 0 => match j.val with | 0 => ((0, 21), 1) | 1 => ((3, 21), 0) | 2 => ((4, 21), 0) | _ => ((7, 21), 0)
      | 1 => ((6, 24), 2)
      | 2 => ((6, 24), 1)
      | 3 => ((6, 18), 1)
      | 4 => ((0, 28), 1)
      | 5 => ((6, 23), 2)
      | 6 => ((6, 18), 2)
      | _ => ((6, 23), 1)
    | 5 => match b.val with
      | 0 => match j.val with | 0 => ((0, 22), 1) | 1 => ((2, 22), 0) | 2 => ((4, 22), 0) | _ => ((6, 22), 0)
      | 1 => ((2, 23), 1)
      | 2 => ((2, 23), 2)
      | 3 => ((4, 19), 2)
      | 4 => ((4, 19), 1)
      | 5 => ((0, 29), 1)
      | 6 => ((7, 21), 2)
      | _ => ((7, 21), 1)
    | 6 => match b.val with
      | 0 => match j.val with | 0 => ((0, 23), 1) | 1 => ((2, 23), 0) | 2 => ((4, 23), 0) | _ => ((6, 23), 0)
      | 1 => ((6, 22), 1)
      | 2 => ((6, 22), 2)
      | 3 => ((4, 18), 1)
      | 4 => ((4, 18), 2)
      | 5 => ((3, 21), 2)
      | 6 => ((0, 30), 1)
      | _ => ((3, 21), 1)
    | _ => match b.val with
      | 0 => match j.val with | 0 => ((0, 24), 1) | 1 => ((2, 24), 0) | 2 => ((4, 24), 0) | _ => ((6, 24), 0)
      | 1 => ((4, 20), 2)
      | 2 => ((2, 18), 1)
      | 3 => ((1, 19), 2)
      | 4 => ((2, 18), 2)
      | 5 => ((4, 20), 1)
      | 6 => ((1, 19), 1)
      | _ => ((0, 31), 1)
  | 4 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 4), 1) | 1 => ((0, 5), 1) | 2 => ((0, 6), 1) | _ => ((0, 7), 1)
      | 1 => ((6, 11), 1)
      | 2 => ((7, 12), 1)
      | 3 => ((5, 13), 1)
      | 4 => ((7, 14), 1)
      | 5 => ((6, 15), 1)
      | 6 => ((7, 16), 1)
      | _ => ((6, 17), 1)
    | 1 => match b.val with
      | 0 => match j.val with | 0 => ((1, 18), 0) | 1 => ((3, 18), 0) | 2 => ((5, 18), 1) | _ => ((7, 18), 0)
      | 1 => ((5, 25), 1)
      | 2 => ((3, 24), 1)
      | 3 => ((1, 21), 1)
      | 4 => ((3, 24), 2)
      | 5 => ((2, 20), 1)
      | 6 => ((1, 21), 2)
      | _ => ((2, 20), 2)
    | 2 => match b.val with
      | 0 => match j.val with | 0 => ((2, 19), 0) | 1 => ((3, 19), 0) | 2 => ((6, 19), 0) | _ => ((7, 19), 1)
      | 1 => ((5, 23), 1)
      | 2 => ((7, 26), 1)
      | 3 => ((1, 22), 2)
      | 4 => ((1, 22), 1)
      | 5 => ((5, 23), 2)
      | 6 => ((1, 20), 1)
      | _ => ((1, 20), 2)
    | 3 => match b.val with
      | 0 => match j.val with | 0 => ((1, 20), 0) | 1 => ((2, 20), 0) | 2 => ((5, 20), 0) | _ => ((6, 20), 1)
      | 1 => ((5, 24), 2)
      | 2 => ((3, 22), 2)
      | 3 => ((6, 27), 1)
      | 4 => ((3, 22), 1)
      | 5 => ((5, 24), 1)
      | 6 => ((3, 19), 1)
      | _ => ((3, 19), 2)
    | 4 => match b.val with
      | 0 => match j.val with | 0 => ((1, 21), 0) | 1 => ((2, 21), 0) | 2 => ((5, 21), 0) | _ => ((6, 21), 1)
      | 1 => ((1, 24), 2)
      | 2 => ((1, 24), 1)
      | 3 => ((1, 18), 1)
      | 4 => ((6, 28), 1)
      | 5 => ((3, 23), 2)
      | 6 => ((1, 18), 2)
      | _ => ((3, 23), 1)
    | 5 => match b.val with
      | 0 => match j.val with | 0 => ((1, 22), 0) | 1 => ((3, 22), 0) | 2 => ((5, 22), 0) | _ => ((7, 22), 1)
      | 1 => ((1, 23), 1)
      | 2 => ((1, 23), 2)
      | 3 => ((2, 19), 2)
      | 4 => ((2, 19), 1)
      | 5 => ((7, 29), 1)
      | 6 => ((5, 21), 2)
      | _ => ((5, 21), 1)
    | 6 => match b.val with
      | 0 => match j.val with | 0 => ((1, 23), 0) | 1 => ((3, 23), 0) | 2 => ((5, 23), 0) | _ => ((7, 23), 1)
      | 1 => ((5, 22), 1)
      | 2 => ((5, 22), 2)
      | 3 => ((7, 18), 1)
      | 4 => ((7, 18), 2)
      | 5 => ((2, 21), 2)
      | 6 => ((7, 30), 1)
      | _ => ((2, 21), 1)
    | _ => match b.val with
      | 0 => match j.val with | 0 => ((1, 24), 0) | 1 => ((3, 24), 0) | 2 => ((5, 24), 0) | _ => ((7, 24), 1)
      | 1 => ((5, 20), 2)
      | 2 => ((3, 18), 1)
      | 3 => ((6, 19), 2)
      | 4 => ((3, 18), 2)
      | 5 => ((5, 20), 1)
      | 6 => ((6, 19), 1)
      | _ => ((7, 31), 1)
  | 5 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 4) | 1 => ((1, 0), 0) | 2 => ((2, 0), 0) | _ => ((3, 0), 0)
      | 1 => match j.val with | 0 => ((0, 1), 4) | 1 => ((1, 1), 0) | 2 => ((6, 0), 0) | _ => ((7, 0), 0)
      | 2 => match j.val with | 0 => ((0, 2), 4) | 1 => ((1, 2), 0) | 2 => ((2, 2), 0) | _ => ((3, 2), 0)
      | 3 => match j.val with | 0 => ((0, 3), 4) | 1 => ((1, 3), 0) | 2 => ((6, 2), 0) | _ => ((7, 2), 0)
      | 4 => match j.val with | 0 => ((0, 4), 4) | 1 => ((1, 4), 0) | 2 => ((2, 4), 0) | _ => ((3, 4), 0)
      | 5 => match j.val with | 0 => ((0, 5), 4) | 1 => ((1, 5), 0) | 2 => ((6, 4), 0) | _ => ((7, 4), 0)
      | 6 => match j.val with | 0 => ((0, 6), 4) | 1 => ((1, 6), 0) | 2 => ((2, 6), 0) | _ => ((3, 6), 0)
      | _ => match j.val with | 0 => ((0, 7), 4) | 1 => ((1, 7), 0) | 2 => ((6, 6), 0) | _ => ((7, 6), 0)
    | 1 => match b.val with
      | 0 => ((1, 0), 1)
      | 1 => ((1, 0), 2)
      | 2 => ((1, 1), 1)
      | 3 => ((1, 1), 2)
      | 4 => ((1, 4), 1)
      | 5 => ((1, 4), 2)
      | 6 => ((1, 5), 1)
      | _ => ((1, 5), 2)
    | 2 => match b.val with
      | 0 => ((3, 0), 1)
      | 1 => ((3, 2), 1)
      | 2 => ((3, 0), 2)
      | 3 => ((3, 2), 2)
      | 4 => ((3, 4), 1)
      | 5 => ((3, 6), 1)
      | 6 => ((3, 4), 2)
      | _ => ((3, 6), 2)
    | 3 => match b.val with
      | 0 => ((1, 2), 1)
      | 1 => ((1, 3), 1)
      | 2 => ((1, 3), 2)
      | 3 => ((1, 2), 2)
      | 4 => ((1, 6), 1)
      | 5 => ((1, 7), 1)
      | 6 => ((1, 7), 2)
      | _ => ((1, 6), 2)
    | 4 => match b.val with
      | 0 => ((4, 0), 1)
      | 1 => ((4, 4), 1)
      | 2 => ((0, 8), 1)
      | 3 => ((4, 8), 1)
      | 4 => ((0, 9), 1)
      | 5 => ((4, 9), 1)
      | 6 => ((0, 10), 1)
      | _ => ((4, 10), 1)
    | 5 => match b.val with
      | 0 => ((6, 0), 1)
      | 1 => ((6, 2), 1)
      | 2 => ((6, 4), 1)
      | 3 => ((6, 6), 1)
      | 4 => ((6, 2), 2)
      | 5 => ((6, 0), 2)
      | 6 => ((6, 6), 2)
      | _ => ((6, 4), 2)
    | 6 => match b.val with
      | 0 => ((2, 0), 1)
      | 1 => ((2, 2), 1)
      | 2 => ((2, 4), 1)
      | 3 => ((2, 6), 1)
      | 4 => ((2, 4), 2)
      | 5 => ((2, 6), 2)
      | 6 => ((2, 0), 2)
      | _ => ((2, 2), 2)
    | _ => match b.val with
      | 0 => ((7, 0), 1)
      | 1 => ((7, 2), 1)
      | 2 => ((7, 4), 1)
      | 3 => ((7, 6), 1)
      | 4 => ((7, 6), 2)
      | 5 => ((7, 4), 2)
      | 6 => ((7, 2), 2)
      | _ => ((7, 0), 2)
  | 6 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 2) | 1 => ((0, 1), 2) | 2 => ((0, 2), 2) | _ => ((0, 3), 2)
      | 1 => ((0, 11), 2)
      | 2 => ((0, 12), 2)
      | 3 => ((0, 13), 2)
      | 4 => ((0, 14), 2)
      | 5 => ((0, 15), 2)
      | 6 => ((0, 16), 2)
      | _ => ((0, 17), 2)
    | 1 => match b.val with
      | 0 => ((0, 18), 2)
      | 1 => match j.val with | 0 => ((0, 25), 2) | 1 => ((2, 25), 0) | 2 => ((4, 25), 0) | _ => ((6, 25), 0)
      | 2 => ((2, 31), 1)
      | 3 => ((4, 28), 1)
      | 4 => ((2, 31), 2)
      | 5 => ((7, 27), 1)
      | 6 => ((4, 28), 2)
      | _ => ((7, 27), 2)
    | 2 => match b.val with
      | 0 => ((0, 19), 2)
      | 1 => ((4, 30), 1)
      | 2 => match j.val with | 0 => ((0, 26), 2) | 1 => ((1, 26), 0) | 2 => ((4, 26), 0) | _ => ((5, 26), 0)
      | 3 => ((2, 29), 2)
      | 4 => ((2, 29), 1)
      | 5 => ((4, 30), 2)
      | 6 => ((3, 27), 1)
      | _ => ((3, 27), 2)
    | 3 => match b.val with
      | 0 => ((0, 20), 2)
      | 1 => ((4, 31), 2)
      | 2 => ((4, 29), 2)
      | 3 => match j.val with | 0 => ((0, 27), 2) | 1 => ((3, 27), 0) | 2 => ((4, 27), 0) | _ => ((7, 27), 0)
      | 4 => ((4, 29), 1)
      | 5 => ((4, 31), 1)
      | 6 => ((5, 26), 1)
      | _ => ((5, 26), 2)
    | 4 => match b.val with
      | 0 => ((0, 21), 2)
      | 1 => ((6, 31), 2)
      | 2 => ((6, 31), 1)
      | 3 => ((6, 25), 1)
      | 4 => match j.val with | 0 => ((0, 28), 2) | 1 => ((3, 28), 0) | 2 => ((4, 28), 0) | _ => ((7, 28), 0)
      | 5 => ((6, 30), 2)
      | 6 => ((6, 25), 2)
      | _ => ((6, 30), 1)
    | 5 => match b.val with
      | 0 => ((0, 22), 2)
      | 1 => ((2, 30), 1)
      | 2 => ((2, 30), 2)
      | 3 => ((4, 26), 2)
      | 4 => ((4, 26), 1)
      | 5 => match j.val with | 0 => ((0, 29), 2) | 1 => ((2, 29), 0) | 2 => ((4, 29), 0) | _ => ((6, 29), 0)
      | 6 => ((7, 28), 2)
      | _ => ((7, 28), 1)
    | 6 => match b.val with
      | 0 => ((0, 23), 2)
      | 1 => ((6, 29), 1)
      | 2 => ((6, 29), 2)
      | 3 => ((4, 25), 1)
      | 4 => ((4, 25), 2)
      | 5 => ((3, 28), 2)
      | 6 => match j.val with | 0 => ((0, 30), 2) | 1 => ((2, 30), 0) | 2 => ((4, 30), 0) | _ => ((6, 30), 0)
      | _ => ((3, 28), 1)
    | _ => match b.val with
      | 0 => ((0, 24), 2)
      | 1 => ((4, 27), 2)
      | 2 => ((2, 25), 1)
      | 3 => ((1, 26), 2)
      | 4 => ((2, 25), 2)
      | 5 => ((4, 27), 1)
      | 6 => ((1, 26), 1)
      | _ => match j.val with | 0 => ((0, 31), 2) | 1 => ((2, 31), 0) | 2 => ((4, 31), 0) | _ => ((6, 31), 0)
  | 7 => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 4), 2) | 1 => ((0, 5), 2) | 2 => ((0, 6), 2) | _ => ((0, 7), 2)
      | 1 => ((6, 11), 2)
      | 2 => ((7, 12), 2)
      | 3 => ((5, 13), 2)
      | 4 => ((7, 14), 2)
      | 5 => ((6, 15), 2)
      | 6 => ((7, 16), 2)
      | _ => ((6, 17), 2)
    | 1 => match b.val with
      | 0 => ((5, 18), 2)
      | 1 => match j.val with | 0 => ((1, 25), 0) | 1 => ((3, 25), 0) | 2 => ((5, 25), 2) | _ => ((7, 25), 0)
      | 2 => ((3, 31), 1)
      | 3 => ((1, 28), 1)
      | 4 => ((3, 31), 2)
      | 5 => ((2, 27), 1)
      | 6 => ((1, 28), 2)
      | _ => ((2, 27), 2)
    | 2 => match b.val with
      | 0 => ((7, 19), 2)
      | 1 => ((5, 30), 1)
      | 2 => match j.val with | 0 => ((2, 26), 0) | 1 => ((3, 26), 0) | 2 => ((6, 26), 0) | _ => ((7, 26), 2)
      | 3 => ((1, 29), 2)
      | 4 => ((1, 29), 1)
      | 5 => ((5, 30), 2)
      | 6 => ((1, 27), 1)
      | _ => ((1, 27), 2)
    | 3 => match b.val with
      | 0 => ((6, 20), 2)
      | 1 => ((5, 31), 2)
      | 2 => ((3, 29), 2)
      | 3 => match j.val with | 0 => ((1, 27), 0) | 1 => ((2, 27), 0) | 2 => ((5, 27), 0) | _ => ((6, 27), 2)
      | 4 => ((3, 29), 1)
      | 5 => ((5, 31), 1)
      | 6 => ((3, 26), 1)
      | _ => ((3, 26), 2)
    | 4 => match b.val with
      | 0 => ((6, 21), 2)
      | 1 => ((1, 31), 2)
      | 2 => ((1, 31), 1)
      | 3 => ((1, 25), 1)
      | 4 => match j.val with | 0 => ((1, 28), 0) | 1 => ((2, 28), 0) | 2 => ((5, 28), 0) | _ => ((6, 28), 2)
      | 5 => ((3, 30), 2)
      | 6 => ((1, 25), 2)
      | _ => ((3, 30), 1)
    | 5 => match b.val with
      | 0 => ((7, 22), 2)
      | 1 => ((1, 30), 1)
      | 2 => ((1, 30), 2)
      | 3 => ((2, 26), 2)
      | 4 => ((2, 26), 1)
      | 5 => match j.val with | 0 => ((1, 29), 0) | 1 => ((3, 29), 0) | 2 => ((5, 29), 0) | _ => ((7, 29), 2)
      | 6 => ((5, 28), 2)
      | _ => ((5, 28), 1)
    | 6 => match b.val with
      | 0 => ((7, 23), 2)
      | 1 => ((5, 29), 1)
      | 2 => ((5, 29), 2)
      | 3 => ((7, 25), 1)
      | 4 => ((7, 25), 2)
      | 5 => ((2, 28), 2)
      | 6 => match j.val with | 0 => ((1, 30), 0) | 1 => ((3, 30), 0) | 2 => ((5, 30), 0) | _ => ((7, 30), 2)
      | _ => ((2, 28), 1)
    | _ => match b.val with
      | 0 => ((7, 24), 2)
      | 1 => ((5, 27), 2)
      | 2 => ((3, 25), 1)
      | 3 => ((6, 26), 2)
      | 4 => ((3, 25), 2)
      | 5 => ((5, 27), 1)
      | 6 => ((6, 26), 1)
      | _ => match j.val with | 0 => ((1, 31), 0) | 1 => ((3, 31), 0) | 2 => ((5, 31), 0) | _ => ((7, 31), 2)
  | _ => match u.val with
    | 0 => match b.val with
      | 0 => match j.val with | 0 => ((0, 0), 5) | 1 => ((3, 1), 0) | 2 => ((5, 0), 0) | _ => ((6, 1), 0)
      | 1 => match j.val with | 0 => ((0, 1), 5) | 1 => ((2, 1), 0) | 2 => ((5, 1), 0) | _ => ((7, 1), 0)
      | 2 => match j.val with | 0 => ((0, 2), 5) | 1 => ((3, 3), 0) | 2 => ((5, 2), 0) | _ => ((6, 3), 0)
      | 3 => match j.val with | 0 => ((0, 3), 5) | 1 => ((2, 3), 0) | 2 => ((5, 3), 0) | _ => ((7, 3), 0)
      | 4 => match j.val with | 0 => ((0, 4), 5) | 1 => ((3, 5), 0) | 2 => ((5, 4), 0) | _ => ((6, 5), 0)
      | 5 => match j.val with | 0 => ((0, 5), 5) | 1 => ((2, 5), 0) | 2 => ((5, 5), 0) | _ => ((7, 5), 0)
      | 6 => match j.val with | 0 => ((0, 6), 5) | 1 => ((3, 7), 0) | 2 => ((5, 6), 0) | _ => ((6, 7), 0)
      | _ => match j.val with | 0 => ((0, 7), 5) | 1 => ((2, 7), 0) | 2 => ((5, 7), 0) | _ => ((7, 7), 0)
    | 1 => match b.val with
      | 0 => ((5, 0), 1)
      | 1 => ((5, 0), 2)
      | 2 => ((5, 1), 1)
      | 3 => ((5, 1), 2)
      | 4 => ((5, 4), 1)
      | 5 => ((5, 4), 2)
      | 6 => ((5, 5), 1)
      | _ => ((5, 5), 2)
    | 2 => match b.val with
      | 0 => ((3, 1), 1)
      | 1 => ((3, 3), 1)
      | 2 => ((3, 1), 2)
      | 3 => ((3, 3), 2)
      | 4 => ((3, 5), 1)
      | 5 => ((3, 7), 1)
      | 6 => ((3, 5), 2)
      | _ => ((3, 7), 2)
    | 3 => match b.val with
      | 0 => ((5, 2), 1)
      | 1 => ((5, 3), 1)
      | 2 => ((5, 3), 2)
      | 3 => ((5, 2), 2)
      | 4 => ((5, 6), 1)
      | 5 => ((5, 7), 1)
      | 6 => ((5, 7), 2)
      | _ => ((5, 6), 2)
    | 4 => match b.val with
      | 0 => ((4, 0), 2)
      | 1 => ((4, 4), 2)
      | 2 => ((0, 8), 2)
      | 3 => ((4, 8), 2)
      | 4 => ((0, 9), 2)
      | 5 => ((4, 9), 2)
      | 6 => ((0, 10), 2)
      | _ => ((4, 10), 2)
    | 5 => match b.val with
      | 0 => ((6, 1), 1)
      | 1 => ((6, 3), 1)
      | 2 => ((6, 5), 1)
      | 3 => ((6, 7), 1)
      | 4 => ((6, 3), 2)
      | 5 => ((6, 1), 2)
      | 6 => ((6, 7), 2)
      | _ => ((6, 5), 2)
    | 6 => match b.val with
      | 0 => ((2, 1), 1)
      | 1 => ((2, 3), 1)
      | 2 => ((2, 5), 1)
      | 3 => ((2, 7), 1)
      | 4 => ((2, 5), 2)
      | 5 => ((2, 7), 2)
      | 6 => ((2, 1), 2)
      | _ => ((2, 3), 2)
    | _ => match b.val with
      | 0 => ((7, 1), 1)
      | 1 => ((7, 3), 1)
      | 2 => ((7, 5), 1)
      | 3 => ((7, 7), 1)
      | 4 => ((7, 7), 2)
      | 5 => ((7, 5), 2)
      | 6 => ((7, 3), 2)
      | _ => ((7, 1), 2)

def mkS (shi : Fin 4) (slo : Fin 8) : Fin 32 :=
  ⟨8 * shi.val + slo.val, by omega⟩

def sHi (s : Fin 32) : Fin 4 := ⟨s.val / 8, by omega⟩
def sLo (s : Fin 32) : Fin 8 := ⟨s.val % 8, by omega⟩

lemma mkS_sHi_sLo (s : Fin 32) : mkS (sHi s) (sLo s) = s := by
  ext; simp [mkS, sHi, sLo]; omega

/-- `pktFast` agrees with the Section 3–4 closed-form `pktFormula` on all 256 labels. -/
theorem pktFast_eq_formula : ∀ (τ : Fin 8) (shi : Fin 4) (slo : Fin 8),
    pktFast τ shi slo = pktFormula (τ, mkS shi slo) := by
  decide

theorem pkt_eq_formula (μ : Label) : pktFast μ.1 (sHi μ.2) (sLo μ.2) = pktFormula μ := by
  simpa [mkS_sHi_sLo] using pktFast_eq_formula μ.1 (sHi μ.2) (sLo μ.2)

/-- Every packet satisfies its Section 2 validity condition (for `Q`: `τ · (u ⊕ w) = 1`). -/
theorem pktFast_valid : ∀ (τ : Fin 8) (shi : Fin 4) (slo : Fin 8),
    packetValid (τ, mkS shi slo) (pktFast τ shi slo) = true := by
  decide

theorem pktFormula_valid (μ : Label) : packetValid μ (pktFormula μ) = true := by
  rw [← pkt_eq_formula μ]
  simpa [mkS_sHi_sLo] using pktFast_valid μ.1 (sHi μ.2) (sLo μ.2)

/-- Every one of the 576 cells satisfies the Section 2 pointwise `±2` condition. -/
theorem cellSpec_valid : ∀ (r : Fin 9) (u b : Fin 8),
    cellValid (cellSpec r u b) = true := by
  decide

/-- Forward bijection checks (bounds, left inverse, atom equality) for each `τ : Fin 8`. -/
def checkPktTau (τ : Fin 8) : Bool :=
  (List.finRange 4).all fun shi =>
    (List.finRange 8).all fun slo =>
      let s := mkS shi slo
      let p := pktFast τ shi slo
      (List.finRange (packetArity p)).all fun k =>
        let (c, j) := toCellRaw τ shi slo ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le p)⟩
        let d := cellSpec c.1 c.2.1 c.2.2
        if hj : j.val < cellArity d then
          let (μ', k') := toPacketRaw c.1 c.2.1 c.2.2 j
          (μ' == (τ, s)) && (k'.val == k.val) &&
          (packetAtom (τ, s) p k == cellAtom c d ⟨j.val, hj⟩)
        else false

private theorem checkPktTau_0 : checkPktTau 0 = true := by decide
private theorem checkPktTau_1 : checkPktTau 1 = true := by decide
private theorem checkPktTau_2 : checkPktTau 2 = true := by decide
private theorem checkPktTau_3 : checkPktTau 3 = true := by decide
private theorem checkPktTau_4 : checkPktTau 4 = true := by decide
private theorem checkPktTau_5 : checkPktTau 5 = true := by decide
private theorem checkPktTau_6 : checkPktTau 6 = true := by decide
private theorem checkPktTau_7 : checkPktTau 7 = true := by decide

theorem checkPktTau_all : ∀ τ : Fin 8, checkPktTau τ = true := by
  intro τ; fin_cases τ
  · exact checkPktTau_0
  · exact checkPktTau_1
  · exact checkPktTau_2
  · exact checkPktTau_3
  · exact checkPktTau_4
  · exact checkPktTau_5
  · exact checkPktTau_6
  · exact checkPktTau_7

/-- Backward bijection checks (bounds, right inverse) for each `r : Fin 9`. -/
def checkCellRow (r : Fin 9) : Bool :=
  (List.finRange 8).all fun u =>
    (List.finRange 8).all fun b =>
      let d := cellSpec r u b
      (List.finRange (cellArity d)).all fun j =>
        let (μ, k) := toPacketRaw r u b ⟨j.val, Nat.lt_of_lt_of_le j.isLt (cellArity_le d)⟩
        let p := pktFast μ.1 (sHi μ.2) (sLo μ.2)
        if _hk : k.val < packetArity p then
          let (c', j') := toCellRaw μ.1 (sHi μ.2) (sLo μ.2) k
          (c' == (r, u, b)) && (j'.val == j.val)
        else false

private theorem checkCellRow_0 : checkCellRow 0 = true := by decide
private theorem checkCellRow_1 : checkCellRow 1 = true := by decide
private theorem checkCellRow_2 : checkCellRow 2 = true := by decide
private theorem checkCellRow_3 : checkCellRow 3 = true := by decide
private theorem checkCellRow_4 : checkCellRow 4 = true := by decide
private theorem checkCellRow_5 : checkCellRow 5 = true := by decide
private theorem checkCellRow_6 : checkCellRow 6 = true := by decide
private theorem checkCellRow_7 : checkCellRow 7 = true := by decide
private theorem checkCellRow_8 : checkCellRow 8 = true := by decide

theorem checkCellRow_all : ∀ r : Fin 9, checkCellRow r = true := by
  intro r; fin_cases r
  · exact checkCellRow_0
  · exact checkCellRow_1
  · exact checkCellRow_2
  · exact checkCellRow_3
  · exact checkCellRow_4
  · exact checkCellRow_5
  · exact checkCellRow_6
  · exact checkCellRow_7
  · exact checkCellRow_8

end Lander

-- ===== Lander.Statement =====
/-!
# Statements: Difference Sets, Lander's Conjecture, and FLSS Question 6.8

This module gives the standalone mathematical definitions and theorem statements:
- `IsDifferenceSet` (multiplicative groups) and `IsAddDifferenceSet` (additive groups);
- `IsHadamardDifferenceSet`;
- `LanderConjecture` (and its stronger nontrivial and universe-polymorphic variants);
- `FLSSQuestion6_8` (Feng–Leung–Schmidt–Smith 2014, Question 6.8).
-/

namespace Lander

/-- A subset `D` of a finite group `G` is a `(v, k, λ)`-difference set (where `v = |G|`) if
`|D| = k` and every non-identity element `g ∈ G` has exactly `λ` representations `x * y⁻¹ = g`
with `x, y ∈ D`. -/
def IsDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 1 → ((D ×ˢ D).filter (fun p => p.1 * p.2⁻¹ = g)).card = lam

/-- Additive version of `IsDifferenceSet`: `|D| = k` and every nonzero `g ∈ G` has exactly `λ`
representations `x - y = g` with `x, y ∈ D`. -/
def IsAddDifferenceSet {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam : ℕ) : Prop :=
  D.card = k ∧ ∀ g : G, g ≠ 0 → ((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card = lam

/-- A Hadamard (Menon) difference set with parameter `u` has parameters
`(4u², 2u² - u, u² - u)` and order `n = u²`. -/
def IsHadamardDifferenceSet {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (D : Finset G) (u : ℕ) : Prop :=
  Fintype.card G = 4 * u ^ 2 ∧ IsDifferenceSet D (2 * u ^ 2 - u) (u ^ 2 - u)

/-- Transport an additive difference set on `G` to a multiplicative difference set on
`Multiplicative G`. -/
theorem isDifferenceSet_map_ofAdd {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]
    {D : Finset G} {k lam : ℕ} (hD : IsAddDifferenceSet D k lam) :
    IsDifferenceSet (D.map Multiplicative.ofAdd.toEmbedding) k lam := by
  classical
  refine ⟨by simpa using hD.1, ?_⟩
  intro g hg
  have hne : Multiplicative.toAdd g ≠ 0 := by
    intro h0
    apply hg
    simpa using congrArg Multiplicative.ofAdd h0
  have hcard := hD.2 (Multiplicative.toAdd g) hne
  rw [← hcard]
  refine Finset.card_bij (fun p _ => (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding] at hp ⊢
    rcases hp with ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hmul⟩
    refine ⟨⟨ha, hb⟩, ?_⟩
    have hmul' := congrArg Multiplicative.toAdd hmul
    simpa [sub_eq_add_neg] using hmul'
  · intro p₁ _ p₂ _ h
    ext
    · exact Multiplicative.toAdd.injective (congrArg Prod.fst h)
    · exact Multiplicative.toAdd.injective (congrArg Prod.snd h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(Multiplicative.ofAdd q.1, Multiplicative.ofAdd q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, ?_⟩
    apply Multiplicative.toAdd.injective
    simpa [sub_eq_add_neg] using hq.2

/-- Transport a difference set along a group isomorphism `e : G₁ ≃* G₂`. -/
theorem isDifferenceSet_map_mulEquiv {G₁ G₂ : Type*}
    [Group G₁] [Fintype G₁] [DecidableEq G₁]
    [Group G₂] [Fintype G₂] [DecidableEq G₂]
    (e : G₁ ≃* G₂) {D : Finset G₁} {k lam : ℕ} (hD : IsDifferenceSet D k lam) :
    IsDifferenceSet (D.map e.toEquiv.toEmbedding) k lam := by
  classical
  refine ⟨by simpa using hD.1, ?_⟩
  intro g hg
  have hne : e.symm g ≠ 1 := by
    intro h1
    apply hg
    simpa using congrArg e h1
  have hcard := hD.2 (e.symm g) hne
  rw [← hcard]
  refine Finset.card_bij (fun p _ => (e.symm p.1, e.symm p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding] at hp ⊢
    rcases hp with ⟨⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩, hmul⟩
    have ha'' : e.symm p.1 = a := by rw [← ha']; exact e.symm_apply_apply a
    have hb'' : e.symm p.2 = b := by rw [← hb']; exact e.symm_apply_apply b
    refine ⟨⟨ha'' ▸ ha, hb'' ▸ hb⟩, ?_⟩
    have hmul' := congrArg e.symm hmul
    simpa [map_mul, map_inv] using hmul'
  · intro p₁ _ p₂ _ h
    ext
    · exact e.symm.injective (congrArg Prod.fst h)
    · exact e.symm.injective (congrArg Prod.snd h)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    refine ⟨(e q.1, e q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨q.2, hq.1.2, rfl⟩⟩, ?_⟩
    rw [← map_inv, ← map_mul, hq.2, e.apply_symm_apply]

/-- **Lander's Conjecture** (Lander 1983, *Symmetric Designs*, p. 224):
if a finite abelian group `G` of order `v` contains a difference set of positive order
`n = k - λ`, and a prime `p` divides both `v` and `n`, then the Sylow `p`-subgroup of `G`
is not cyclic. -/
def LanderConjecture : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam p : ℕ),
    IsDifferenceSet D k lam →
    lam < k →
    Nat.Prime p →
    p ∣ Fintype.card G →
    p ∣ (k - lam) →
    ∀ P : Sylow p G, ¬ IsCyclic P

/-- Stronger-hypothesis form of Lander's conjecture additionally requiring `1 < k < |G| / 2`
and `0 < lam`. Refuting this form immediately refutes `LanderConjecture`. -/
def LanderConjectureNontrivial : Prop :=
  ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam p : ℕ),
    IsDifferenceSet D k lam →
    1 < k →
    k < Fintype.card G / 2 →
    0 < lam →
    lam < k →
    Nat.Prime p →
    p ∣ Fintype.card G →
    p ∣ (k - lam) →
    ∀ P : Sylow p G, ¬ IsCyclic P

/-- Universe-polymorphic form of Lander's conjecture. -/
def LanderConjectureUniv.{u} : Prop :=
  ∀ (G : Type u) [CommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (k lam p : ℕ),
    IsDifferenceSet D k lam →
    lam < k →
    Nat.Prime p →
    p ∣ Fintype.card G →
    p ∣ (k - lam) →
    ∀ P : Sylow p G, ¬ IsCyclic P

/-- **Feng–Leung–Schmidt–Smith (2014), Question 6.8**:
Does there exist a Hadamard difference set in any group `C₉ × H`, where `H` is an abelian
group of order `2^(2a)` with `a ≥ 4`? -/
def FLSSQuestion6_8 : Prop :=
  ∃ (a : ℕ) (H : Type) (_ : CommGroup H) (_ : Fintype H) (_ : DecidableEq H)
    (D : Finset (Multiplicative (ZMod 9) × H)),
    4 ≤ a ∧
    Fintype.card H = 2 ^ (2 * a) ∧
    IsHadamardDifferenceSet D (3 * 2 ^ (a - 1))

end Lander

-- ===== Lander.Fourier =====
/-!
# Fourier Analysis on `G = C₉ × C₈³ × C₂⁵`

This module develops explicit character theory and Fourier inversion on `GAdd`:
- characters `charG : DualG → GAdd → ℂ` built from `ζ₉`, `ζ₈`, and `-1`;
- orthogonality (`sum_charG_right`, `sum_charG_left`) and restriction to `A` (`restrictA`);
- Formula (1): `fourier_canonicalPulse`;
- Section 2 spectral norm lemmas for the `L`, `N`, and `Q` packets;
- Section 5 difference-set criterion (`difference_set_of_flat_spectrum`).
-/

namespace Lander

noncomputable section

/-- Dual character index group `DualG = ZMod 9 × (Fin 3 → ZMod 8) × (Fin 5 → ZMod 2)`. -/
abbrev DualG : Type := GAdd

/-- Primitive 9th root of unity `ζ₉ = exp(2πi / 9)`. -/
def ζ₉ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 9)

/-- Primitive 8th root of unity `ζ₈ = exp(2πi / 8)`. -/
def ζ₈ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 8)

lemma isPrimitiveRoot_ζ₉ : IsPrimitiveRoot ζ₉ 9 :=
  Complex.isPrimitiveRoot_exp 9 (by norm_num)

lemma isPrimitiveRoot_ζ₈ : IsPrimitiveRoot ζ₈ 8 :=
  Complex.isPrimitiveRoot_exp 8 (by norm_num)

lemma isPrimitiveRoot_neg_one : IsPrimitiveRoot (-1 : ℂ) 2 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by norm_num, ?_⟩
  intro l hl
  by_contra hndvd
  have hmod : l % 2 = 1 := by omega
  have hl' : l = 2 * (l / 2) + 1 := by omega
  rw [hl', pow_add, pow_mul] at hl
  norm_num at hl

lemma normSq_ζ₉ : Complex.normSq ζ₉ = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : ζ₉ = Complex.exp (((2 * Real.pi / 9 : ℝ) : ℂ) * Complex.I) := by
    simp only [ζ₉]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma normSq_ζ₈ : Complex.normSq ζ₈ = 1 := by
  rw [Complex.normSq_eq_norm_sq]
  have h : ζ₈ = Complex.exp (((2 * Real.pi / 8 : ℝ) : ℂ) * Complex.I) := by
    simp only [ζ₈]; congr 1; push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]
  norm_num

lemma normSq_neg_one : Complex.normSq (-1 : ℂ) = 1 := by
  simp

lemma ζ₈_pow_four : ζ₈ ^ 4 = -1 := by
  have h8 : (ζ₈ ^ 4) ^ 2 = 1 := by
    rw [← pow_mul]
    exact isPrimitiveRoot_ζ₈.pow_eq_one
  rcases sq_eq_one_iff.mp h8 with h1 | hneg
  · exfalso
    have hdvd : 8 ∣ 4 := (isPrimitiveRoot_ζ₈.pow_eq_one_iff_dvd 4).mp h1
    omega
  · exact hneg

lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  simpa [Complex.star_def] using Complex.mul_conj z

lemma star_mul_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, mul_star_eq_normSq]

/-! ### Characters on `ZMod n` via a primitive `n`-th root of unity -/

/-- Value `ζ^(a.val)` for `a : ZMod n`. -/
def zmodPow {n : ℕ} (ζ : ℂ) (a : ZMod n) : ℂ := ζ ^ a.val

lemma pow_mod_eq {n : ℕ} {ζ : ℂ} (hζ : ζ ^ n = 1) (m : ℕ) : ζ ^ (m % n) = ζ ^ m := by
  conv_rhs => rw [← Nat.div_add_mod m n, pow_add, pow_mul, hζ, one_pow, one_mul]

lemma zmodPow_zero {n : ℕ} [NeZero n] (ζ : ℂ) : zmodPow ζ (0 : ZMod n) = 1 := by
  simp [zmodPow]

lemma zmodPow_add {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (a b : ZMod n) :
    zmodPow ζ (a + b) = zmodPow ζ a * zmodPow ζ b := by
  simp only [zmodPow, ZMod.val_add, pow_mod_eq hζ, pow_add]

lemma zmodPow_nsmul {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (k : ℕ) (a : ZMod n) :
    zmodPow ζ (k • a) = (zmodPow ζ a) ^ k := by
  induction k with
  | zero => simp [zmodPow_zero]
  | succ k ih =>
    rw [succ_nsmul, zmodPow_add hζ, ih, pow_succ]

lemma normSq_zmodPow {n : ℕ} {ζ : ℂ} (hζn : Complex.normSq ζ = 1) (a : ZMod n) :
    Complex.normSq (zmodPow ζ a) = 1 := by
  simp [zmodPow, map_pow, hζn]

lemma star_zmodPow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : ζ ^ n = 1) (hζn : Complex.normSq ζ = 1)
    (a : ZMod n) : star (zmodPow ζ a) = zmodPow ζ (-a) := by
  have h1 : star (zmodPow ζ a) * zmodPow ζ a = 1 := by
    rw [star_mul_eq_normSq, normSq_zmodPow hζn]
    simp
  have h2 : zmodPow ζ (-a) * zmodPow ζ a = 1 := by
    rw [← zmodPow_add hζ, neg_add_cancel, zmodPow_zero]
  have hne : zmodPow ζ a ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  exact mul_right_cancel₀ hne (h1.trans h2.symm)

lemma sum_zmodPow {n : ℕ} [NeZero n] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (k : ZMod n) :
    (∑ a : ZMod n, zmodPow ζ (k * a)) = if k = 0 then (n : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [zmodPow, ZMod.card]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    have hval_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).mp h))
    have hval_lt : k.val < n := ZMod.val_lt k
    have hne1 : zmodPow ζ k ≠ 1 := by
      intro h1
      have hdvd : n ∣ k.val := (hζ.pow_eq_one_iff_dvd k.val).mp h1
      exact absurd (Nat.le_of_dvd hval_pos hdvd) (not_le.mpr hval_lt)
    have hshift :
        zmodPow ζ k * (∑ a : ZMod n, zmodPow ζ (k * a)) = ∑ a : ZMod n, zmodPow ζ (k * a) := by
      rw [Finset.mul_sum]
      have h1 : ∀ a : ZMod n, zmodPow ζ k * zmodPow ζ (k * a) = zmodPow ζ (k * (a + 1)) := by
        intro a
        rw [← zmodPow_add hζ.pow_eq_one, mul_add, mul_one, add_comm]
      simp_rw [h1]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) (fun a => zmodPow ζ (k * a))
    have hmul : (zmodPow ζ k - 1) * (∑ a : ZMod n, zmodPow ζ (k * a)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)

/-! ### Characters on `GAdd` -/

/-- Explicit additive character `ψ ∈ DualG` evaluated at `x ∈ GAdd`. -/
def charG (ψ : DualG) (x : GAdd) : ℂ :=
  zmodPow ζ₉ (ψ.1 * x.1) *
  (∏ k : Fin 3, zmodPow ζ₈ (ψ.2.1 k * x.2.1 k)) *
  (∏ m : Fin 5, zmodPow (-1) (ψ.2.2 m * x.2.2 m))

lemma charG_comm (ψ x : GAdd) : charG ψ x = charG x ψ := by
  simp only [charG, mul_comm]

lemma charG_zero_right (ψ : DualG) : charG ψ 0 = 1 := by
  simp [charG, zmodPow_zero]

lemma charG_zero_left (x : GAdd) : charG 0 x = 1 := by
  rw [charG_comm, charG_zero_right]

lemma charG_add (ψ x y : GAdd) : charG ψ (x + y) = charG ψ x * charG ψ y := by
  simp only [charG, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    zmodPow_add isPrimitiveRoot_ζ₉.pow_eq_one,
    zmodPow_add isPrimitiveRoot_ζ₈.pow_eq_one,
    zmodPow_add isPrimitiveRoot_neg_one.pow_eq_one,
    Finset.prod_mul_distrib]
  ring

lemma charG_nsmul (ψ x : GAdd) (k : ℕ) : charG ψ (k • x) = (charG ψ x) ^ k := by
  induction k with
  | zero => simp [charG_zero_right]
  | succ k ih => rw [succ_nsmul, charG_add, ih, pow_succ]

lemma normSq_charG (ψ x : GAdd) : Complex.normSq (charG ψ x) = 1 := by
  simp only [charG, map_mul, map_prod,
    normSq_zmodPow normSq_ζ₉, normSq_zmodPow normSq_ζ₈, normSq_zmodPow normSq_neg_one,
    Finset.prod_const_one, mul_one]

lemma star_charG (ψ x : GAdd) : star (charG ψ x) = charG ψ (-x) := by
  simp only [charG, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, mul_neg, star_mul', star_prod,
    star_zmodPow isPrimitiveRoot_ζ₉.pow_eq_one normSq_ζ₉,
    star_zmodPow isPrimitiveRoot_ζ₈.pow_eq_one normSq_ζ₈,
    star_zmodPow isPrimitiveRoot_neg_one.pow_eq_one normSq_neg_one]

lemma charG_sub (ψ x y : GAdd) : charG ψ (x - y) = charG ψ x * star (charG ψ y) := by
  rw [sub_eq_add_neg, charG_add, star_charG]

lemma sum_charG_right (ψ : DualG) :
    (∑ x : GAdd, charG ψ x) = if ψ = 0 then (147456 : ℂ) else 0 := by
  have hfactor :
      (∑ x : GAdd, charG ψ x) =
        (∑ r : ZMod 9, zmodPow ζ₉ (ψ.1 * r)) *
        (∏ k : Fin 3, ∑ x : ZMod 8, zmodPow ζ₈ (ψ.2.1 k * x)) *
        (∏ m : Fin 5, ∑ y : ZMod 2, zmodPow (-1) (ψ.2.2 m * y)) := by
    simp only [charG]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hstep1 : ∀ (a : ZMod 9),
        (∑ b : Fin 3 → ZMod 8, ∑ c : Fin 5 → ZMod 2,
          zmodPow ζ₉ (ψ.1 * a) * (∏ k : Fin 3, zmodPow ζ₈ (ψ.2.1 k * b k)) *
            (∏ m : Fin 5, zmodPow (-1) (ψ.2.2 m * c m))) =
        zmodPow ζ₉ (ψ.1 * a) *
          (∑ b : Fin 3 → ZMod 8, ∏ k : Fin 3, zmodPow ζ₈ (ψ.2.1 k * b k)) *
          (∑ c : Fin 5 → ZMod 2, ∏ m : Fin 5, zmodPow (-1) (ψ.2.2 m * c m)) := by
      intro a
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
    simp_rw [hstep1, ← Finset.sum_mul]
    rw [Fintype.prod_sum, Fintype.prod_sum]
  rw [hfactor]
  simp_rw [sum_zmodPow isPrimitiveRoot_ζ₉, sum_zmodPow isPrimitiveRoot_ζ₈,
    sum_zmodPow isPrimitiveRoot_neg_one]
  by_cases hψ : ψ = 0
  · subst hψ
    simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ↓reduceIte,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hψ)]
    by_cases h1 : ψ.1 = 0
    · by_cases h2 : ∀ k : Fin 3, ψ.2.1 k = 0
      · have h3 : ∃ m : Fin 5, ψ.2.2 m ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hψ
          exact Prod.ext h1 (Prod.ext (funext h2) (funext hall))
        rcases h3 with ⟨m, hm⟩
        have hp : (∏ i : Fin 5, if ψ.2.2 i = 0 then ((2 : ℕ) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m) (by simp [hm])
        rw [hp, mul_zero]
      · push Not at h2
        rcases h2 with ⟨k, hk⟩
        have hp : (∏ i : Fin 3, if ψ.2.1 i = 0 then ((8 : ℕ) : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
        rw [hp, mul_zero, zero_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul, zero_mul]

lemma sum_charG_left (x : GAdd) :
    (∑ ψ : DualG, charG ψ x) = if x = 0 then (147456 : ℂ) else 0 := by
  simp_rw [charG_comm]
  exact sum_charG_right x

/-! ### Restriction of `charG` to `A` and Formula (1) -/

/-- Restriction `χ|_A` as a label `(τ, s) ∈ Fin 8 × Fin 32`. -/
def restrictA (ψ : DualG) : Label :=
  (uOfVec ψ.2.1, yOfVec ψ.2.2)

private lemma zmodPow_ζ₈_four (a : ZMod 8) (bh : Bool) :
    zmodPow ζ₈ (a * (if bh then 4 else 0)) =
      (signBool (a.val.testBit 0 && bh) : ℂ) := by
  cases bh
  · simp [zmodPow_zero, signBool]
  · simp only [↓reduceIte, Bool.and_true]
    have hmul : a * (4 : ZMod 8) = a.val • (4 : ZMod 8) := by
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
    rw [hmul, zmodPow_nsmul isPrimitiveRoot_ζ₈.pow_eq_one]
    have h4 : zmodPow ζ₈ (4 : ZMod 8) = -1 := by
      change ζ₈ ^ (4 : ZMod 8).val = -1
      have hv : (4 : ZMod 8).val = 4 := rfl
      rw [hv]
      exact ζ₈_pow_four
    rw [h4]
    have hodd : a.val.testBit 0 = decide (a.val % 2 = 1) := by
      simp [Nat.testBit_zero]
    rw [hodd]
    by_cases h : a.val % 2 = 1
    · have ha : a.val = 2 * (a.val / 2) + 1 := by omega
      rw [decide_eq_true h, ha, pow_add, pow_mul]
      simp [signBool]
    · have ha : a.val = 2 * (a.val / 2) := by omega
      rw [decide_eq_false h, ha, pow_mul]
      simp [signBool]

private lemma zmodPow_neg_one_y (a : ZMod 2) (by_ : Bool) :
    zmodPow (-1) (a * (if by_ then 1 else 0)) =
      (signBool (decide (a = 1) && by_) : ℂ) := by
  cases by_
  · simp [zmodPow_zero, signBool]
  · fin_cases a
    · change (-1 : ℂ) ^ ((0 : ZMod 2) * 1).val = (signBool (decide ((0 : ZMod 2) = 1) && true) : ℂ)
      have hv : ((0 : ZMod 2) * 1).val = 0 := rfl
      rw [hv]; norm_num [signBool]
    · change (-1 : ℂ) ^ ((1 : ZMod 2) * 1).val = (signBool (decide ((1 : ZMod 2) = 1) && true) : ℂ)
      have hv : ((1 : ZMod 2) * 1).val = 1 := rfl
      rw [hv]; norm_num [signBool]

private lemma fin8_uOfVec_testBit (x : Fin 3 → ZMod 8) :
    (uOfVec x).val.testBit 0 = (x 0).val.testBit 0 ∧
    (uOfVec x).val.testBit 1 = (x 1).val.testBit 0 ∧
    (uOfVec x).val.testBit 2 = (x 2).val.testBit 0 := by
  dsimp only [uOfVec]
  generalize (x 0).val.testBit 0 = b0
  generalize (x 1).val.testBit 0 = b1
  generalize (x 2).val.testBit 0 = b2
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private lemma fin32_yOfVec_testBit (y : Fin 5 → ZMod 2) :
    (yOfVec y).val.testBit 0 = decide (y 0 = 1) ∧
    (yOfVec y).val.testBit 1 = decide (y 1 = 1) ∧
    (yOfVec y).val.testBit 2 = decide (y 2 = 1) ∧
    (yOfVec y).val.testBit 3 = decide (y 3 = 1) ∧
    (yOfVec y).val.testBit 4 = decide (y 4 = 1) := by
  dsimp only [yOfVec]
  generalize decide (y 0 = 1) = b0
  generalize decide (y 1 = 1) = b1
  generalize decide (y 2 = 1) = b2
  generalize decide (y 3 = 1) = b3
  generalize decide (y 4 = 1) = b4
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- Evaluating `charG ψ` on an element `(0, 4h, y) ∈ A` recovers `charA (restrictA ψ) (h, y)`. -/
lemma charG_offset (ψ : DualG) (a : Offset) :
    charG ψ (0, offsetVec a.1, yVec a.2) = (charA (restrictA ψ) a : ℂ) := by
  rcases a with ⟨h, y⟩
  have hu := fin8_uOfVec_testBit ψ.2.1
  have hy := fin32_yOfVec_testBit ψ.2.2
  simp only [charG, mul_zero, zmodPow_zero, one_mul, offsetVec, yVec]
  simp_rw [zmodPow_ζ₈_four, zmodPow_neg_one_y]
  simp only [Fin.prod_univ_three, Fin.prod_univ_five, Fin.val_zero, Fin.val_one, Fin.val_two]
  change ((signBool ((ψ.2.1 0).val.testBit 0 && h.val.testBit 0) : ℂ) *
      (signBool ((ψ.2.1 1).val.testBit 0 && h.val.testBit 1) : ℂ) *
      (signBool ((ψ.2.1 2).val.testBit 0 && h.val.testBit 2) : ℂ)) *
      ((signBool (decide (ψ.2.2 0 = 1) && y.val.testBit 0) : ℂ) *
      (signBool (decide (ψ.2.2 1 = 1) && y.val.testBit 1) : ℂ) *
      (signBool (decide (ψ.2.2 2 = 1) && y.val.testBit 2) : ℂ) *
      (signBool (decide (ψ.2.2 3 = 1) && y.val.testBit 3) : ℂ) *
      (signBool (decide (ψ.2.2 4 = 1) && y.val.testBit 4) : ℂ)) =
      (charA (restrictA ψ) (h, y) : ℂ)
  rw [← hu.1, ← hu.2.1, ← hu.2.2, ← hy.1, ← hy.2.1, ← hy.2.2.1, ← hy.2.2.2.1, ← hy.2.2.2.2]
  norm_cast
  simp only [charA, restrictA, dot3, dot5, signBool_xor]
  ring

lemma charG_offsetVec (ψ : DualG) (h : Fin 8) :
    charG ψ (0, offsetVec h, 0) = (signBool (dot3 (restrictA ψ).1 h) : ℂ) := by
  have h1 := charG_offset ψ (h, 0)
  rw [yVec_zero] at h1
  rw [h1]
  simp [charA, dot5, signBool]

private lemma exists_dot3_true : ∀ τ : Fin 8, τ ≠ 0 → ∃ h : Fin 8, dot3 τ h = true := by
  decide

private lemma exists_dot5_true : ∀ s : Fin 32, s ≠ 0 → ∃ y : Fin 32, dot5 s y = true := by
  decide

private lemma exists_offset_neg_of_ne_zero {μ : Label} (hμ : μ ≠ (0, 0)) :
    ∃ a : Offset, charA μ a = -1 := by
  rcases μ with ⟨τ, s⟩
  by_cases hτ : τ ≠ 0
  · rcases exists_dot3_true τ hτ with ⟨h, hh⟩
    exact ⟨(h, 0), by simp [charA, hh, dot5, signBool]⟩
  · push Not at hτ
    have hs : s ≠ 0 := fun hs0 => hμ (Prod.ext hτ hs0)
    rcases exists_dot5_true s hs with ⟨y, hy⟩
    exact ⟨(0, y), by simp [charA, hτ, dot3_zero_left, hy, signBool]⟩

private lemma eq_of_nat_xor_eq_zero {a b : ℕ} (h : a ^^^ b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi : (a ^^^ b).testBit i = false := by rw [h]; simp
  rw [Nat.testBit_xor] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

/-- Orthogonality of characters on `A` (size 256). -/
lemma sum_charA_mul (μ ν : Label) :
    (∑ a : Offset, (charA μ a : ℂ) * (charA ν a : ℂ)) = if ν = μ then 256 else 0 := by
  have hmul : ∀ a : Offset, (charA μ a : ℂ) * (charA ν a : ℂ) = (charA (xorLabel μ ν) a : ℂ) := by
    intro a; norm_cast; exact (charA_xor_left μ ν a).symm
  simp_rw [hmul]
  by_cases h : ν = μ
  · subst h
    have h0 : xorLabel ν ν = (0, 0) := by
      ext <;> simp [xorLabel, xor8, xor32]
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), h0]
    simp only [charA_zero_left, Int.cast_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h' => absurd h' h)]
    have hne : xorLabel μ ν ≠ (0, 0) := by
      intro h0
      apply h
      rcases μ with ⟨τ₁, s₁⟩; rcases ν with ⟨τ₂, s₂⟩
      have h1 : τ₁.val ^^^ τ₂.val = 0 := congrArg (fun p : Label => p.1.val) h0
      have h2 : s₁.val ^^^ s₂.val = 0 := congrArg (fun p : Label => p.2.val) h0
      exact Prod.ext (Fin.ext (eq_of_nat_xor_eq_zero h1).symm)
        (Fin.ext (eq_of_nat_xor_eq_zero h2).symm)
    obtain ⟨a₀, ha₀⟩ := exists_offset_neg_of_ne_zero hne
    let e : Offset ≃ Offset :=
      { toFun := fun a => xorLabel a a₀
        invFun := fun a => xorLabel a a₀
        left_inv := fun a => by
          rcases a with ⟨h, y⟩
          ext <;> simp [xorLabel, xor8, xor32, Nat.xor_assoc]
        right_inv := fun a => by
          rcases a with ⟨h, y⟩
          ext <;> simp [xorLabel, xor8, xor32, Nat.xor_assoc] }
    have hneg :
        (∑ a : Offset, (charA (xorLabel μ ν) a : ℂ)) =
          -(∑ a : Offset, (charA (xorLabel μ ν) a : ℂ)) := by
      conv_lhs => rw [← Equiv.sum_comp e (fun a => (charA (xorLabel μ ν) a : ℂ))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      change (charA (xorLabel μ ν) (xorLabel a a₀) : ℂ) = -(charA (xorLabel μ ν) a : ℂ)
      rw [charA_xor_right, ha₀]
      push_cast
      ring
    exact CharZero.eq_neg_self_iff.mp hneg

/-- Discrete Fourier transform on `GAdd`. -/
def fourier (f : GAdd → ℂ) (ψ : DualG) : ℂ :=
  ∑ x : GAdd, f x * charG ψ x

/-- Canonical pulse supported on coset `c = (r, u, b)` with character `μ` on `A`. -/
def canonicalPulse (c : Cell) (μ : Label) (x : GAdd) : ℤ :=
  if (cellOffsetEquiv.symm x).1 = c then charA μ (cellOffsetEquiv.symm x).2 else 0

/-- **Formula (1)**: Fourier transform of a canonical pulse on coset `c = (r, u, b)`. -/
theorem fourier_canonicalPulse (c : Cell) (μ : Label) (ψ : DualG) :
    fourier (fun x => (canonicalPulse c μ x : ℂ)) ψ =
      if restrictA ψ = μ then
        256 * charG ψ ((c.1.val : ZMod 9), liftVec c.2.1 c.2.2, 0)
      else 0 := by
  unfold fourier
  rw [← Equiv.sum_comp cellOffsetEquiv]
  simp only [canonicalPulse, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have hcell : ∀ c' : Cell,
      (∑ a : Offset, ((if c' = c then charA μ a else 0 : ℤ) : ℂ) * charG ψ (cellOffsetEquiv (c', a))) =
        if c' = c then
          charG ψ ((c.1.val : ZMod 9), liftVec c.2.1 c.2.2, 0) *
            ∑ a : Offset, (charA μ a : ℂ) * (charA (restrictA ψ) a : ℂ)
        else 0 := by
    intro c'
    by_cases hc : c' = c
    · subst hc
      simp only [↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hdecomp : cellOffsetEquiv (c', a) =
          ((c'.1.val : ZMod 9), liftVec c'.2.1 c'.2.2, 0) + (0, offsetVec a.1, yVec a.2) := by
        simp [cellOffsetEquiv]
      rw [hdecomp, charG_add, charG_offset]
      ring
    · simp [hc]
  simp only [hcell, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_charA_mul]
  by_cases h : restrictA ψ = μ
  · simp [h, mul_comm]
  · simp [h]

/-! ### Section 2 Spectral Norm Lemmas (`L`, `N`, `Q`) -/

/-- Spectral factor for an `L`-packet: `|θ^j - 2 ∑_{l ≠ j} θ^l|^2 = 9` whenever `θ^3 = 1`. -/
lemma normSq_L_factor (θ : ℂ) (hθ3 : θ ^ 3 = 1) (hθn : Complex.normSq θ = 1) (j : Fin 3) :
    Complex.normSq (∑ l : Fin 3, (if l = j then (1 : ℂ) else -2) * θ ^ l.val) = 9 := by
  rw [Fin.sum_univ_three]
  by_cases h1 : θ = 1
  · subst h1
    fin_cases j <;> norm_num [Fin.ext_iff]
  · have hsum : 1 + θ + θ ^ 2 = 0 := by
      have hfac : (θ - 1) * (1 + θ + θ ^ 2) = 0 := by
        linear_combination hθ3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
    fin_cases j
    · have heq : (1 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + (-2) * θ ^ 2 = 3 := by
        linear_combination -2 * hsum
      have hval : Complex.normSq ((1 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + (-2) * θ ^ 2) = 9 := by
        rw [heq]; norm_num
      simpa using hval
    · have heq : (-2 : ℂ) * θ ^ 0 + 1 * θ ^ 1 + (-2) * θ ^ 2 = 3 * θ := by
        linear_combination -2 * hsum
      have hval : Complex.normSq ((-2 : ℂ) * θ ^ 0 + 1 * θ ^ 1 + (-2) * θ ^ 2) = 9 := by
        rw [heq, map_mul, hθn]; norm_num
      simpa using hval
    · have heq : (-2 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + 1 * θ ^ 2 = 3 * θ ^ 2 := by
        linear_combination -2 * hsum
      have hval : Complex.normSq ((-2 : ℂ) * θ ^ 0 + (-2) * θ ^ 1 + 1 * θ ^ 2) = 9 := by
        rw [heq, map_mul, map_pow, hθn]; norm_num
      simpa using hval

/-- Spectral factor for an `N`-packet: `|±u₁(1+θ+θ²) + u₂(-2+θ+θ²)|^2 = 9` when `θ^3 = 1`. -/
lemma normSq_N_factor (θ u₁ u₂ sgn : ℂ) (hθ3 : θ ^ 3 = 1)
    (hu₁ : Complex.normSq u₁ = 1) (hu₂ : Complex.normSq u₂ = 1)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    Complex.normSq (sgn * u₁ * (1 + θ + θ ^ 2) + u₂ * (-2 + θ + θ ^ 2)) = 9 := by
  by_cases h1 : θ = 1
  · subst h1
    have hval : sgn * u₁ * (1 + 1 + 1 ^ 2) + u₂ * (-2 + 1 + 1 ^ 2) = 3 * sgn * u₁ := by ring
    rw [hval, map_mul, map_mul, hu₁]
    rcases hsgn with rfl | rfl <;> norm_num
  · have hsum : 1 + θ + θ ^ 2 = 0 := by
      have hfac : (θ - 1) * (1 + θ + θ ^ 2) = 0 := by linear_combination hθ3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h1)
    have hval : sgn * u₁ * (1 + θ + θ ^ 2) + u₂ * (-2 + θ + θ ^ 2) = -3 * u₂ := by
      linear_combination (sgn * u₁ + u₂) * hsum
    rw [hval, map_mul, hu₂]
    norm_num

/-- Spectral factor for a `Q`-packet: `|-1 + 2ξ + 2ξ³|^2 = 9` whenever `ξ^4 = -1` and `|ξ| = 1`. -/
lemma normSq_Q_factor (ξ : ℂ) (hξ4 : ξ ^ 4 = -1) (hξn : Complex.normSq ξ = 1) :
    Complex.normSq (-1 + 2 * ξ + 2 * ξ ^ 3) = 9 := by
  have hstar_mul : star ξ * ξ = 1 := by
    rw [star_mul_eq_normSq, hξn]; simp
  have hne : ξ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hstar_mul; exact zero_ne_one hstar_mul
  have hstar : star ξ = -ξ ^ 3 := by
    apply mul_right_cancel₀ hne
    rw [hstar_mul]
    linear_combination hξ4
  have hstar3 : star (ξ ^ 3) = -ξ := by
    rw [star_pow, hstar]
    linear_combination (-ξ ^ 5 + ξ) * hξ4
  have hconj : star (-1 + 2 * ξ + 2 * ξ ^ 3) = -1 - 2 * ξ - 2 * ξ ^ 3 := by
    simp only [star_add, star_neg, star_one, star_mul', star_ofNat, hstar, hstar3]
    ring
  have hprod :
      (-1 + 2 * ξ + 2 * ξ ^ 3) * star (-1 + 2 * ξ + 2 * ξ ^ 3) = (9 : ℂ) := by
    rw [hconj]
    linear_combination -4 * (ξ ^ 2 + 2) * hξ4
  rw [mul_star_eq_normSq] at hprod
  exact Complex.ofReal_inj.mp (by simpa using hprod)

/-! ### Section 5: Difference Set Identity from Flat Spectrum -/

private theorem difference_set_of_flat_spectrum_aux
    (F : GAdd → ℤ) (D : Finset GAdd)
    (hD : ∀ x : GAdd, x ∈ D ↔ F x = -2)
    (hF_pm2 : ∀ x : GAdd, F x = 2 ∨ F x = -2)
    (hF_zero : fourier (fun x => (F x : ℂ)) 0 = 768)
    (hF_norm : ∀ ψ : DualG, Complex.normSq (fourier (fun x => (F x : ℂ)) ψ) = 768 ^ 2) :
    IsAddDifferenceSet D 73536 36672 := by
  classical
  let ind : GAdd → ℂ := fun x => if x ∈ D then 1 else 0
  have hind_eq : ∀ x : GAdd, ind x = (1 : ℂ) / 2 - (F x : ℂ) / 4 := by
    intro x
    rcases hF_pm2 x with h2 | hm2
    · have hx : x ∉ D := fun hmem => by have := (hD x).mp hmem; omega
      simp only [ind, ite_eq_right_iff.mpr (fun h => absurd h hx), h2]
      norm_num
    · have hx : x ∈ D := (hD x).mpr hm2
      simp only [ind, ite_eq_left_iff.mpr (fun h => absurd hx h), hm2]
      norm_num
  have hhat_eq : ∀ ψ : DualG,
      fourier ind ψ = (1 / 2 : ℂ) * (∑ x : GAdd, charG ψ x) - fourier (fun x => (F x : ℂ)) ψ / 4 := by
    intro ψ
    unfold fourier
    have hsplit :
        (∑ x : GAdd, ind x * charG ψ x) =
          (∑ x : GAdd, (1 : ℂ) / 2 * charG ψ x) - (∑ x : GAdd, (F x : ℂ) / 4 * charG ψ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hind_eq x, sub_mul]
    have h1 : (∑ x : GAdd, (1 : ℂ) / 2 * charG ψ x) = (1 / 2 : ℂ) * ∑ x : GAdd, charG ψ x := by
      rw [Finset.mul_sum]
    have h2 : (∑ x : GAdd, (F x : ℂ) / 4 * charG ψ x) = (∑ x : GAdd, (F x : ℂ) * charG ψ x) / 4 := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsplit, h1, h2]
  have hhat_zero : fourier ind 0 = 73536 := by
    rw [hhat_eq 0, sum_charG_right 0, ite_eq_left_iff.mpr (fun h => absurd rfl h), hF_zero]
    norm_num
  have hcard_complex : (D.card : ℂ) = 73536 := by
    have h1 : fourier ind 0 = (D.card : ℂ) := by
      unfold fourier
      simp_rw [charG_zero_left, mul_one]
      simp only [ind, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [← h1, hhat_zero]
  have hcard : D.card = 73536 := by
    exact_mod_cast hcard_complex
  refine ⟨hcard, ?_⟩
  intro g hg
  have hhat_ne : ∀ ψ : DualG, ψ ≠ 0 → Complex.normSq (fourier ind ψ) = 36864 := by
    intro ψ hψ
    rw [hhat_eq ψ, sum_charG_right ψ, ite_eq_right_iff.mpr (fun h => absurd h hψ),
      mul_zero, zero_sub, Complex.normSq_neg, map_div₀, hF_norm ψ]
    norm_num
  have hstar_ind : ∀ x : GAdd, star (ind x) = ind x := by
    intro x; by_cases hx : x ∈ D <;> simp [ind, hx]
  -- Way 1: expand |1̂_D(ψ)|^2 · conj(ψ(g)) and apply orthogonality in ψ
  have hway1 :
      (∑ ψ : DualG, (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g)) =
        (147456 : ℂ) * (((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card : ℂ) := by
    have hterm : ∀ ψ : DualG,
        (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g) =
          ∑ x : GAdd, ∑ y : GAdd, ind x * ind y * charG ψ (x - y - g) := by
      intro ψ
      rw [← mul_star_eq_normSq]
      unfold fourier
      rw [star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [star_mul', hstar_ind, charG_sub, charG_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hswap :
        (∑ x : GAdd, ∑ ψ : DualG, ∑ y : GAdd, ind x * ind y * charG ψ (x - y - g)) =
          ∑ x : GAdd, ∑ y : GAdd, ∑ ψ : DualG, ind x * ind y * charG ψ (x - y - g) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ x y : GAdd,
        (∑ ψ : DualG, ind x * ind y * charG ψ (x - y - g)) =
          ind x * ind y * (if x - y = g then (147456 : ℂ) else 0) := by
      intro x y
      rw [← Finset.mul_sum, sum_charG_left]
      simp only [sub_eq_zero]
    simp_rw [hinner]
    rw [← Fintype.sum_prod_type']
    let S : Finset (GAdd × GAdd) := (D ×ˢ D).filter (fun q : GAdd × GAdd => q.1 - q.2 = g)
    have hprod :
        (∑ p : GAdd × GAdd, ind p.1 * ind p.2 * (if p.1 - p.2 = g then (147456 : ℂ) else 0)) =
          (147456 : ℂ) * ∑ p : GAdd × GAdd, if p ∈ S then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      have hmem : p ∈ S ↔ p.1 ∈ D ∧ p.2 ∈ D ∧ p.1 - p.2 = g := by
        simp only [S, Finset.mem_filter, Finset.mem_product, and_assoc]
      by_cases h1 : p.1 ∈ D <;> by_cases h2 : p.2 ∈ D <;> by_cases h3 : p.1 - p.2 = g <;>
        simp [ind, hmem, h1, h2, h3]
    rw [hprod]
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rfl
  -- Way 2: evaluate using flat spectrum (without constructing Finset.univ.erase)
  have hway2 :
      (∑ ψ : DualG, (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g)) =
        (147456 : ℂ) * 36672 := by
    have hpt : ∀ ψ : DualG,
        (Complex.normSq (fourier ind ψ) : ℂ) * star (charG ψ g) =
          (if ψ = 0 then ((73536 : ℂ) ^ 2 - 36864) else 0) + 36864 * star (charG ψ g) := by
      intro ψ
      by_cases hψ : ψ = 0
      · subst hψ
        rw [hhat_zero, charG_zero_left, star_one, mul_one,
          ite_eq_left_iff.mpr (fun h => absurd rfl h)]
        norm_num
      · rw [hhat_ne ψ hψ, ite_eq_right_iff.mpr (fun h => absurd h hψ), zero_add]
        norm_num
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ (0 : DualG)) h),
      ← Finset.mul_sum]
    have hall : (∑ ψ : DualG, star (charG ψ g)) = 0 := by
      simp_rw [star_charG]
      rw [sum_charG_left (-g), ite_eq_right_iff.mpr (fun h => absurd h (neg_ne_zero.mpr hg))]
    rw [hall, mul_zero, add_zero]
    norm_num
  have hEq :
      (147456 : ℂ) * (((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card : ℂ) =
        (147456 : ℂ) * 36672 :=
    hway1.symm.trans hway2
  have hcard_eq : (((D ×ˢ D).filter (fun p => p.1 - p.2 = g)).card : ℂ) = 36672 :=
    mul_left_cancel₀ (by norm_num : (147456 : ℂ) ≠ 0) hEq
  exact_mod_cast hcard_eq

/-- **Section 5 Theorem**: If `F : GAdd → ℤ` takes values in `{-2, 2}`, has `F̂(0) = 768`,
and `|F̂(ψ)|^2 = 768^2` for every character `ψ`, then `D = {x | F x = -2}` is a
`(147456, 73536, 36672)` additive difference set in `GAdd`. -/
theorem difference_set_of_flat_spectrum
    (F : GAdd → ℤ)
    (hF_pm2 : ∀ x : GAdd, F x = 2 ∨ F x = -2)
    (hF_zero : fourier (fun x => (F x : ℂ)) 0 = 768)
    (hF_norm : ∀ ψ : DualG, Complex.normSq (fourier (fun x => (F x : ℂ)) ψ) = 768 ^ 2) :
    IsAddDifferenceSet (Finset.univ.filter (fun x : GAdd => F x = -2)) 73536 36672 :=
  difference_set_of_flat_spectrum_aux F _ (fun x => by simp) hF_pm2 hF_zero hF_norm

end

end Lander

-- ===== Lander.MainProof =====
/-!
# Main Proof: Pointwise `±2` Property, Flat Spectrum, and Difference Set

This module combines:
- the closed-form 256-packet construction `pktFormula` (`Lander.Construction`),
- the kernel-verified 792-atom bijection (`Lander.CellTable`), and
- the Fourier inversion machinery (`Lander.Fourier`)

to define `F : GAdd → ℤ`, prove `∀ x, F x = 2 ∨ F x = -2`, `F̂(0) = 768`, and
`|F̂(ψ)|² = 768²` for every character `ψ`, and deduce that `D = {x | F x = -2}` is a
`(147456, 73536, 36672)` difference set in `G = C₉ × C₈³ × C₂⁵`.
-/

namespace Lander

/-! ### Unpacking the 792-atom bijection -/

/-- Fast radix packet lookup (equal to `pktFormula` on all 256 labels). -/
abbrev pkt (μ : Label) : Packet := pktFast μ.1 (sHi μ.2) (sLo μ.2)

/-- Packet-side atom index (792 elements total). -/
abbrev PacketSlot : Type := Σ μ : Label, Fin (packetArity (pkt μ))

/-- Cell-side atom index (792 elements total). -/
abbrev CellSlot : Type := Σ c : Cell, Fin (cellArity (cellSpec c.1 c.2.1 c.2.2))

private lemma checkPkt_spec (μ : Label) (k : Fin (packetArity (pkt μ))) :
    let res := toCellRaw μ.1 (sHi μ.2) (sLo μ.2) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le _)⟩
    let c := res.1
    let j := res.2
    let d := cellSpec c.1 c.2.1 c.2.2
    ∃ hj : j.val < cellArity d,
      (toPacketRaw c.1 c.2.1 c.2.2 j).1 = μ ∧
      (toPacketRaw c.1 c.2.1 c.2.2 j).2.val = k.val ∧
      packetAtom μ (pkt μ) k = cellAtom c d ⟨j.val, hj⟩ := by
  have hall := checkPktTau_all μ.1
  unfold checkPktTau at hall
  rw [List.all_eq_true] at hall
  have h1 := hall (sHi μ.2) (List.mem_finRange _)
  rw [List.all_eq_true] at h1
  have h2 := h1 (sLo μ.2) (List.mem_finRange _)
  rw [List.all_eq_true] at h2
  have h3 := h2 k (List.mem_finRange _)
  dsimp only at h3
  set res := toCellRaw μ.1 (sHi μ.2) (sLo μ.2) ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le _)⟩
  have hmk : (μ.1, mkS (sHi μ.2) (sLo μ.2)) = μ := Prod.ext rfl (mkS_sHi_sLo μ.2)
  rw [hmk] at h3
  split_ifs at h3 with hj
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨hj, h3.1.1, h3.1.2, h3.2⟩

private lemma checkCell_spec (c : Cell) (j : Fin (cellArity (cellSpec c.1 c.2.1 c.2.2))) :
    let res := toPacketRaw c.1 c.2.1 c.2.2 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (cellArity_le _)⟩
    let μ := res.1
    let k := res.2
    ∃ _hk : k.val < packetArity (pkt μ),
      (toCellRaw μ.1 (sHi μ.2) (sLo μ.2) k).1 = c ∧
      (toCellRaw μ.1 (sHi μ.2) (sLo μ.2) k).2.val = j.val := by
  have hall := checkCellRow_all c.1
  unfold checkCellRow at hall
  rw [List.all_eq_true] at hall
  have h1 := hall c.2.1 (List.mem_finRange _)
  rw [List.all_eq_true] at h1
  have h2 := h1 c.2.2 (List.mem_finRange _)
  rw [List.all_eq_true] at h2
  have h3 := h2 j (List.mem_finRange _)
  dsimp only at h3
  split_ifs at h3 with hk
  simp only [Bool.and_eq_true, beq_iff_eq] at h3
  exact ⟨hk, h3.1, h3.2⟩

private lemma sigma_fin_ext {α : Type} {n : α → ℕ} {a₁ a₂ : α} {k₁ : Fin (n a₁)} {k₂ : Fin (n a₂)}
    (ha : a₁ = a₂) (hk : k₁.val = k₂.val) : (⟨a₁, k₁⟩ : Σ a, Fin (n a)) = ⟨a₂, k₂⟩ := by
  subst ha
  congr 1
  exact Fin.ext hk

/-- Explicit bijection between the 792 packet slots and the 792 cell slots. -/
noncomputable def slotEquiv : PacketSlot ≃ CellSlot where
  toFun s :=
    let res := toCellRaw s.1.1 (sHi s.1.2) (sLo s.1.2)
      ⟨s.2.val, Nat.lt_of_lt_of_le s.2.isLt (packetArity_le _)⟩
    ⟨res.1, ⟨res.2.val, (checkPkt_spec s.1 s.2).choose⟩⟩
  invFun t :=
    let res := toPacketRaw t.1.1 t.1.2.1 t.1.2.2
      ⟨t.2.val, Nat.lt_of_lt_of_le t.2.isLt (cellArity_le _)⟩
    ⟨res.1, ⟨res.2.val, (checkCell_spec t.1 t.2).choose⟩⟩
  left_inv := by
    rintro ⟨μ, k⟩
    have h := (checkPkt_spec μ k).choose_spec
    dsimp only
    set res := toCellRaw μ.1 (sHi μ.2) (sLo μ.2)
      ⟨k.val, Nat.lt_of_lt_of_le k.isLt (packetArity_le _)⟩
    have hfin : (⟨res.2.val, Nat.lt_of_lt_of_le (checkPkt_spec μ k).choose (cellArity_le _)⟩ : Fin 4) = res.2 :=
      Fin.ext rfl
    refine @sigma_fin_ext Label (fun μ => packetArity (pkt μ)) _ _ _ _ ?_ ?_
    · rw [hfin]; exact h.1
    · dsimp only; rw [hfin]; exact h.2.1
  right_inv := by
    rintro ⟨c, j⟩
    have h := (checkCell_spec c j).choose_spec
    dsimp only
    set res := toPacketRaw c.1 c.2.1 c.2.2
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (cellArity_le _)⟩
    have hfin : (⟨res.2.val, Nat.lt_of_lt_of_le (checkCell_spec c j).choose (packetArity_le _)⟩ : Fin 6) = res.2 :=
      Fin.ext rfl
    refine @sigma_fin_ext Cell (fun c => cellArity (cellSpec c.1 c.2.1 c.2.2)) _ _ _ _ ?_ ?_
    · rw [hfin]; exact h.1
    · dsimp only; rw [hfin]; exact h.2

lemma atom_slotEquiv (s : PacketSlot) :
    packetAtom s.1 (pkt s.1) s.2 =
      cellAtom (slotEquiv s).1 (cellSpec (slotEquiv s).1.1 (slotEquiv s).1.2.1 (slotEquiv s).1.2.2)
        (slotEquiv s).2 :=
  (checkPkt_spec s.1 s.2).choose_spec.2.2

/-! ### Definition of `F : GAdd → ℤ` and pointwise `±2` proof -/

/-- Evaluate a single atomic pulse entry at `x ∈ GAdd`. -/
def evalAtom (a : Atom) (x : GAdd) : ℤ :=
  a.coeff * canonicalPulse a.cell a.label x

/-- Evaluate a packet `p` with label `μ` at `x ∈ GAdd`. -/
def evalPacket (μ : Label) (p : Packet) (x : GAdd) : ℤ :=
  ∑ k : Fin (packetArity p), evalAtom (packetAtom μ p k) x

/-- The constructed `±2`-valued function `F : GAdd → ℤ` (Sections 1–4). -/
def F (x : GAdd) : ℤ :=
  ∑ μ : Label, evalPacket μ (pktFormula μ) x

private lemma cellAtom_cell (c : Cell) (d : CellData) (k : Fin (cellArity d)) :
    (cellAtom c d k).cell = c := by
  cases d <;> cases k <;> simp [cellAtom]
  rename_i v _
  match v with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => rfl

private lemma packetAtom_label (μ : Label) (p : Packet) (k : Fin (packetArity p)) :
    (packetAtom μ p k).label = μ := by
  cases p with
  | L i j u b => cases k; rfl
  | N i neg b2 =>
    rcases k with ⟨k, hk⟩
    dsimp only [packetAtom]
    split_ifs <;> rfl
  | Q r u b w y =>
    rcases k with ⟨k, hk⟩
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

lemma F_eq_cell (x : GAdd) :
    F x = ∑ k : Fin (cellArity (cellSpec (cellOffsetEquiv.symm x).1.1
      (cellOffsetEquiv.symm x).1.2.1 (cellOffsetEquiv.symm x).1.2.2)),
      evalAtom (cellAtom (cellOffsetEquiv.symm x).1
        (cellSpec (cellOffsetEquiv.symm x).1.1
          (cellOffsetEquiv.symm x).1.2.1 (cellOffsetEquiv.symm x).1.2.2) k) x := by
  have h1 : F x = ∑ μ : Label, evalPacket μ (pkt μ) x := by
    unfold F
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← pkt_eq_formula]
  rw [h1]
  unfold evalPacket
  have hsig1 :
      (∑ s : PacketSlot, evalAtom (packetAtom s.1 (pkt s.1) s.2) x) =
        ∑ μ : Label, ∑ k : Fin (packetArity (pkt μ)), evalAtom (packetAtom μ (pkt μ) k) x :=
    Fintype.sum_sigma _
  have hsig2 :
      (∑ t : CellSlot, evalAtom (cellAtom t.1 (cellSpec t.1.1 t.1.2.1 t.1.2.2) t.2) x) =
        ∑ c : Cell, ∑ k : Fin (cellArity (cellSpec c.1 c.2.1 c.2.2)),
          evalAtom (cellAtom c (cellSpec c.1 c.2.1 c.2.2) k) x :=
    Fintype.sum_sigma _
  rw [← hsig1, Fintype.sum_equiv slotEquiv _
    (fun t => evalAtom (cellAtom t.1 (cellSpec t.1.1 t.1.2.1 t.1.2.2) t.2) x)
    (fun s => by rw [atom_slotEquiv s]), hsig2]
  set c₀ := (cellOffsetEquiv.symm x).1
  rw [Finset.sum_eq_single c₀]
  · intro c _ hc
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [evalAtom, cellAtom_cell, canonicalPulse]
    rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hc), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ c₀) hmem

private lemma four_pm1_sum_pm2 {t₀ t₁ t₂ t₃ : ℤ}
    (h0 : t₀ = 1 ∨ t₀ = -1) (h1 : t₁ = 1 ∨ t₁ = -1)
    (h2 : t₂ = 1 ∨ t₂ = -1) (h3 : t₃ = 1 ∨ t₃ = -1)
    (hprod : t₀ * t₁ * t₂ * t₃ = -1) :
    t₀ + t₁ + t₂ + t₃ = 2 ∨ t₀ + t₁ + t₂ + t₃ = -2 := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;>
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> omega

/-- **Pointwise `±2` Theorem (Section 2)**: `F(x) ∈ {-2, 2}` for all `x ∈ GAdd`. -/
theorem F_pm2 (x : GAdd) : F x = 2 ∨ F x = -2 := by
  rw [F_eq_cell x]
  set c₀ := (cellOffsetEquiv.symm x).1
  set a₀ := (cellOffsetEquiv.symm x).2
  have hv := cellSpec_valid c₀.1 c₀.2.1 c₀.2.2
  generalize hd : cellSpec c₀.1 c₀.2.1 c₀.2.2 = d at hv ⊢
  cases d with
  | one μ neg =>
    have hsum : (∑ k : Fin (cellArity (.one μ neg)), evalAtom (cellAtom c₀ (.one μ neg) k) x) =
        (if neg then -2 else 2) * charA μ a₀ := by
      change (∑ k : Fin 1, evalAtom (cellAtom c₀ (.one μ neg) k) x) = _
      rw [Fin.sum_univ_one]
      simp [evalAtom, cellAtom, canonicalPulse, c₀, a₀]
    rw [hsum]
    rcases charA_eq_one_or_neg_one μ a₀ with h | h <;> cases neg <;> simp [h]
  | four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃ =>
    have hsum :
        (∑ k : Fin (cellArity (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃)),
          evalAtom (cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) k) x) =
        signBool s₀ * charA μ₀ a₀ + signBool s₁ * charA μ₁ a₀ +
        signBool s₂ * charA μ₂ a₀ + signBool s₃ * charA μ₃ a₀ := by
      change (∑ k : Fin 4, evalAtom (cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) k) x) = _
      rw [Fin.sum_univ_four]
      have ha0 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (0 : Fin 4) =
          ⟨c₀, μ₀, signBool s₀⟩ := rfl
      have ha1 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (1 : Fin 4) =
          ⟨c₀, μ₁, signBool s₁⟩ := rfl
      have ha2 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (2 : Fin 4) =
          ⟨c₀, μ₂, signBool s₂⟩ := rfl
      have ha3 : cellAtom c₀ (.four μ₀ s₀ μ₁ s₁ μ₂ s₂ μ₃ s₃) (3 : Fin 4) =
          ⟨c₀, μ₃, signBool s₃⟩ := rfl
      rw [ha0, ha1, ha2, ha3]
      simp only [evalAtom, canonicalPulse, c₀, a₀, ↓reduceIte]
    rw [hsum]
    simp only [cellValid, Bool.and_eq_true, beq_iff_eq] at hv
    rcases hv with ⟨hxor, hsgn⟩
    have hpm : ∀ (s : Bool) (μ : Label),
        signBool s * charA μ a₀ = 1 ∨ signBool s * charA μ a₀ = -1 := by
      intro s μ
      rcases signBool_eq_one_or_neg_one s with hs | hs <;>
      rcases charA_eq_one_or_neg_one μ a₀ with hc | hc <;> simp [hs, hc]
    have hprod :
        (signBool s₀ * charA μ₀ a₀) * (signBool s₁ * charA μ₁ a₀) *
        (signBool s₂ * charA μ₂ a₀) * (signBool s₃ * charA μ₃ a₀) = -1 := by
      have hrearr :
          (signBool s₀ * charA μ₀ a₀) * (signBool s₁ * charA μ₁ a₀) *
          (signBool s₂ * charA μ₂ a₀) * (signBool s₃ * charA μ₃ a₀) =
          (signBool s₀ * signBool s₁ * signBool s₂ * signBool s₃) *
          (charA μ₀ a₀ * charA μ₁ a₀ * charA μ₂ a₀ * charA μ₃ a₀) := by ring
      rw [hrearr]
      have h1 : signBool s₀ * signBool s₁ * signBool s₂ * signBool s₃ = -1 := by
        calc signBool s₀ * signBool s₁ * signBool s₂ * signBool s₃
            = signBool (xor s₀ s₁) * signBool (xor s₂ s₃) := by rw [signBool_xor, signBool_xor]; ring
          _ = signBool (xor (xor s₀ s₁) (xor s₂ s₃)) := (signBool_xor _ _).symm
          _ = signBool true := by rw [hsgn]
          _ = -1 := rfl
      have h2 : charA μ₀ a₀ * charA μ₁ a₀ * charA μ₂ a₀ * charA μ₃ a₀ = 1 := by
        calc charA μ₀ a₀ * charA μ₁ a₀ * charA μ₂ a₀ * charA μ₃ a₀
            = charA (xorLabel μ₀ μ₁) a₀ * charA (xorLabel μ₂ μ₃) a₀ := by
                rw [charA_xor_left, charA_xor_left]; ring
          _ = charA (xorLabel (xorLabel μ₀ μ₁) (xorLabel μ₂ μ₃)) a₀ := (charA_xor_left _ _ _).symm
          _ = charA (0, 0) a₀ := by rw [hxor]
          _ = 1 := charA_zero_left a₀
      rw [h1, h2, mul_one]
    exact four_pm1_sum_pm2 (hpm s₀ μ₀) (hpm s₁ μ₁) (hpm s₂ μ₂) (hpm s₃ μ₃) hprod

/-! ### Flat Fourier Spectrum (Section 2) -/

noncomputable section

private lemma fourier_evalAtom (a : Atom) (ψ : DualG) :
    fourier (fun x => (evalAtom a x : ℂ)) ψ =
      (a.coeff : ℂ) * fourier (fun x => (canonicalPulse a.cell a.label x : ℂ)) ψ := by
  unfold fourier evalAtom
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  ring

private lemma fourier_evalPacket (μ : Label) (p : Packet) (ψ : DualG) :
    fourier (fun x => (evalPacket μ p x : ℂ)) ψ =
      ∑ k : Fin (packetArity p), fourier (fun x => (evalAtom (packetAtom μ p k) x : ℂ)) ψ := by
  unfold fourier evalPacket
  simp_rw [Int.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- Only the single packet with label `μ = restrictA ψ` contributes to `F̂(ψ)`. -/
lemma fourier_F_eq_single (ψ : DualG) :
    fourier (fun x => (F x : ℂ)) ψ =
      fourier (fun x => (evalPacket (restrictA ψ) (pktFormula (restrictA ψ)) x : ℂ)) ψ := by
  unfold fourier F
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (restrictA ψ)]
  · intro μ _ hμ
    change fourier (fun x => (evalPacket μ (pktFormula μ) x : ℂ)) ψ = 0
    rw [fourier_evalPacket]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [fourier_evalAtom, fourier_canonicalPulse, packetAtom_label,
      ite_eq_right_iff.mpr (fun h => absurd h.symm hμ), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ (restrictA ψ)) hmem

private lemma charG_shift_three (ψ : DualG) (r₀ : ZMod 9) (v : Fin 3 → ZMod 8) (l : ℕ) :
    charG ψ (r₀ + (3 * l : ℕ), v, 0) =
      charG ψ (r₀, v, 0) * (zmodPow ζ₉ (ψ.1 * 3)) ^ l := by
  have hdecomp : (r₀ + (3 * l : ℕ), v, (0 : Fin 5 → ZMod 2)) =
      (r₀, v, 0) + l • ((3 : ZMod 9), 0, 0) := by
    refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
    simp [nsmul_eq_mul, mul_comm]
  rw [hdecomp, charG_add, charG_nsmul]
  congr 1
  simp [charG, zmodPow_zero]

private lemma theta3_pow_three (ψ : DualG) : (zmodPow ζ₉ (ψ.1 * 3)) ^ 3 = 1 := by
  rw [← zmodPow_nsmul isPrimitiveRoot_ζ₉.pow_eq_one]
  have h9 : (3 : ℕ) • (ψ.1 * (3 : ZMod 9)) = 0 := by
    rw [nsmul_eq_mul]
    have h0 : ((3 : ℕ) : ZMod 9) * 3 = 0 := by decide
    calc ((3 : ℕ) : ZMod 9) * (ψ.1 * 3) = ψ.1 * (((3 : ℕ) : ZMod 9) * 3) := by ring
      _ = 0 := by rw [h0, mul_zero]
  rw [h9, zmodPow_zero]

/-- Each valid packet `L`, `N`, or `Q` at its matching character `restrictA ψ = μ` has
Fourier transform of squared modulus `768² = 256² · 9`. -/
theorem fourier_evalPacket_normSq (ψ : DualG) (p : Packet)
    (hvalid : packetValid (restrictA ψ) p = true) :
    Complex.normSq (fourier (fun x => (evalPacket (restrictA ψ) p x : ℂ)) ψ) = 768 ^ 2 := by
  set μ := restrictA ψ
  rw [fourier_evalPacket]
  cases p with
  | L i j u b =>
    set θ := zmodPow ζ₉ (ψ.1 * 3)
    have hsum :
        (∑ k : Fin (packetArity (.L i j u b)),
          fourier (fun x => (evalAtom (packetAtom μ (.L i j u b) k) x : ℂ)) ψ) =
        256 * charG ψ ((i.val : ZMod 9), liftVec u b, 0) *
          ∑ l : Fin 3, (if l = j then (1 : ℂ) else -2) * θ ^ l.val := by
      change (∑ k : Fin 3, fourier (fun x => (evalAtom (packetAtom μ (.L i j u b) k) x : ℂ)) ψ) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [fourier_evalAtom, fourier_canonicalPulse]
      simp only [packetAtom]
      have hcast : ((i.val + 3 * l.val : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * l.val : ℕ) := by
        push_cast; rfl
      rw [hcast, charG_shift_three]
      have hiff : (l.val = j.val) ↔ (l = j) := Fin.ext_iff.symm
      by_cases hlj : l = j
      · simp only [hlj, ↓reduceIte, Int.cast_one, μ, θ]
        ring
      · have hlv : l.val ≠ j.val := fun h => hlj (hiff.mp h)
        simp only [hlj, hlv, ↓reduceIte, Int.cast_neg, Int.cast_ofNat, μ, θ]
        ring
    rw [hsum, map_mul, map_mul, normSq_charG,
      normSq_L_factor θ (theta3_pow_three ψ) (normSq_zmodPow normSq_ζ₉ _) j]
    norm_num
  | N i neg b2 =>
    set θ := zmodPow ζ₉ (ψ.1 * 3)
    have hsum :
        (∑ k : Fin (packetArity (.N i neg b2)),
          fourier (fun x => (evalAtom (packetAtom μ (.N i neg b2) k) x : ℂ)) ψ) =
        256 * ((signBool neg : ℂ) * charG ψ ((i.val : ZMod 9), 0, 0) * (1 + θ + θ ^ 2) +
          charG ψ ((2 : ZMod 9), liftVec 0 b2, 0) * (-2 + θ + θ ^ 2)) := by
      change (∑ k : Fin 6, fourier (fun x => (evalAtom (packetAtom μ (.N i neg b2) k) x : ℂ)) ψ) = _
      rw [Fin.sum_univ_six]
      have hp0 : packetAtom μ (.N i neg b2) (0 : Fin 6) =
          ⟨(⟨i.val + 3 * 0, by omega⟩, 0, 0), μ, signBool neg⟩ := rfl
      have hp1 : packetAtom μ (.N i neg b2) (1 : Fin 6) =
          ⟨(⟨i.val + 3 * 1, by omega⟩, 0, 0), μ, signBool neg⟩ := rfl
      have hp2 : packetAtom μ (.N i neg b2) (2 : Fin 6) =
          ⟨(⟨i.val + 3 * 2, by omega⟩, 0, 0), μ, signBool neg⟩ := rfl
      have hp3 : packetAtom μ (.N i neg b2) (3 : Fin 6) =
          ⟨(⟨2 + 3 * 0, by omega⟩, 0, b2), μ, -2⟩ := rfl
      have hp4 : packetAtom μ (.N i neg b2) (4 : Fin 6) =
          ⟨(⟨2 + 3 * 1, by omega⟩, 0, b2), μ, 1⟩ := rfl
      have hp5 : packetAtom μ (.N i neg b2) (5 : Fin 6) =
          ⟨(⟨2 + 3 * 2, by omega⟩, 0, b2), μ, 1⟩ := rfl
      rw [hp0, hp1, hp2, hp3, hp4, hp5]
      simp only [fourier_evalAtom, fourier_canonicalPulse, μ, ↓reduceIte, liftVec_zero]
      have h0 : ((i.val + 3 * 0 : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * 0 : ℕ) := by push_cast; rfl
      have h1 : ((i.val + 3 * 1 : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * 1 : ℕ) := by push_cast; rfl
      have h2 : ((i.val + 3 * 2 : ℕ) : ZMod 9) = (i.val : ZMod 9) + (3 * 2 : ℕ) := by push_cast; rfl
      have h3 : ((2 + 3 * 0 : ℕ) : ZMod 9) = (2 : ZMod 9) + (3 * 0 : ℕ) := by push_cast; rfl
      have h4 : ((2 + 3 * 1 : ℕ) : ZMod 9) = (2 : ZMod 9) + (3 * 1 : ℕ) := by push_cast; rfl
      have h5 : ((2 + 3 * 2 : ℕ) : ZMod 9) = (2 : ZMod 9) + (3 * 2 : ℕ) := by push_cast; rfl
      rw [h0, h1, h2, h3, h4, h5]
      rw [charG_shift_three, charG_shift_three, charG_shift_three,
        charG_shift_three, charG_shift_three, charG_shift_three]
      dsimp only [θ]
      push_cast
      ring
    rw [hsum, map_mul,
      normSq_N_factor θ (charG ψ ((i.val : ZMod 9), 0, 0))
        (charG ψ ((2 : ZMod 9), liftVec 0 b2, 0)) (signBool neg : ℂ)
        (theta3_pow_three ψ) (normSq_charG _ _) (normSq_charG _ _)
        (by cases neg <;> simp [signBool])]
    norm_num
  | Q r u b w y =>
    simp only [packetValid] at hvalid
    set g := liftVec u b
    set e := liftVec w y
    set z := e - g
    set ξ := charG ψ (0, z, 0)
    have hterm1 : charG ψ ((r.val : ZMod 9), e, 0) =
        charG ψ ((r.val : ZMod 9), g, 0) * ξ := by
      have hadd : ((r.val : ZMod 9), e, (0 : Fin 5 → ZMod 2)) =
          ((r.val : ZMod 9), g, 0) + (0, z, 0) := by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simp [z]
      rw [hadd, charG_add]
    have hterm2 :
        (signBool (dot3 μ.1 (highOther u b w y)) : ℂ) *
          charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) =
        charG ψ ((r.val : ZMod 9), g, 0) * ξ ^ 3 := by
      have hoth : liftVec w (xor8 y (xor8 u w)) + offsetVec (highOther u b w y) =
          g + (3 : ℕ) • z := by
        rw [liftVec_other_eq u b w y]
        change (3 : ℕ) • e - (2 : ℕ) • g = g + (3 : ℕ) • (e - g)
        rw [smul_sub]
        abel
      have hadd1 :
          ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)) + offsetVec (highOther u b w y),
            (0 : Fin 5 → ZMod 2)) =
          ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) + (0, offsetVec (highOther u b w y), 0) := by
        simp
      have hadd2 :
          ((r.val : ZMod 9), g + (3 : ℕ) • z, (0 : Fin 5 → ZMod 2)) =
          ((r.val : ZMod 9), g, 0) + (3 : ℕ) • (0, z, 0) := by
        simp
      have hchar :
          charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) *
            (signBool (dot3 μ.1 (highOther u b w y)) : ℂ) =
          charG ψ ((r.val : ZMod 9), g, 0) * ξ ^ 3 := by
        rw [← charG_offsetVec ψ (highOther u b w y), ← charG_add, ← hadd1, hoth, hadd2,
          charG_add, charG_nsmul]
      calc (signBool (dot3 μ.1 (highOther u b w y)) : ℂ) *
              charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0)
          = (charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0) *
              (signBool (dot3 μ.1 (highOther u b w y)) : ℂ)) := by ring
        _ = charG ψ ((r.val : ZMod 9), g, 0) * ξ ^ 3 := hchar
    have hξ4 : ξ ^ 4 = -1 := by
      have h4 : (4 : ℕ) • ((0 : ZMod 9), z, (0 : Fin 5 → ZMod 2)) =
          (0, offsetVec (xor8 u w), 0) := by
        refine Prod.ext (by simp) (Prod.ext ?_ (by simp))
        simpa [z, e, g] using four_nsmul_sub_liftVec u b w y
      rw [show ξ ^ 4 = charG ψ ((4 : ℕ) • ((0 : ZMod 9), z, 0)) from (charG_nsmul _ _ 4).symm,
        h4, charG_offsetVec, hvalid]
      simp [signBool]
    have hsum :
        (∑ k : Fin (packetArity (.Q r u b w y)),
          fourier (fun x => (evalAtom (packetAtom μ (.Q r u b w y) k) x : ℂ)) ψ) =
        256 * charG ψ ((r.val : ZMod 9), g, 0) * (-1 + 2 * ξ + 2 * ξ ^ 3) := by
      change (∑ k : Fin 3, fourier (fun x => (evalAtom (packetAtom μ (.Q r u b w y) k) x : ℂ)) ψ) = _
      rw [Fin.sum_univ_three]
      have hq0 : packetAtom μ (.Q r u b w y) (0 : Fin 3) = ⟨(r, u, b), μ, -1⟩ := rfl
      have hq1 : packetAtom μ (.Q r u b w y) (1 : Fin 3) = ⟨(r, w, y), μ, 2⟩ := rfl
      have hq2 : packetAtom μ (.Q r u b w y) (2 : Fin 3) =
          ⟨(r, w, xor8 y (xor8 u w)), μ, 2 * signBool (dot3 μ.1 (highOther u b w y))⟩ := rfl
      rw [hq0, hq1, hq2]
      simp only [fourier_evalAtom, fourier_canonicalPulse, μ, ↓reduceIte]
      have h1' : ((2 : ℤ) : ℂ) * (256 * charG ψ ((r.val : ZMod 9), e, 0)) =
          256 * charG ψ ((r.val : ZMod 9), g, 0) * (2 * ξ) := by
        rw [hterm1]; push_cast; ring
      have h2' : ((2 * signBool (dot3 (restrictA ψ).1 (highOther u b w y)) : ℤ) : ℂ) *
          (256 * charG ψ ((r.val : ZMod 9), liftVec w (xor8 y (xor8 u w)), 0)) =
          256 * charG ψ ((r.val : ZMod 9), g, 0) * (2 * ξ ^ 3) := by
        push_cast
        have := congrArg (fun t : ℂ => 512 * t) hterm2
        linear_combination this
      have h0' : ((-1 : ℤ) : ℂ) * (256 * charG ψ ((r.val : ZMod 9), g, 0)) =
          256 * charG ψ ((r.val : ZMod 9), g, 0) * (-1) := by
        push_cast; ring
      rw [h0', h1', h2']
      ring
    rw [hsum, map_mul, map_mul, normSq_charG, normSq_Q_factor ξ hξ4 (normSq_charG _ _)]
    norm_num

/-- **Flat Spectrum Theorem**: `|F̂(ψ)|² = 768²` for every character `ψ ∈ DualG`. -/
theorem fourier_F_norm (ψ : DualG) :
    Complex.normSq (fourier (fun x => (F x : ℂ)) ψ) = 768 ^ 2 := by
  rw [fourier_F_eq_single]
  exact fourier_evalPacket_normSq ψ (pktFormula (restrictA ψ)) (pktFormula_valid (restrictA ψ))

/-- Principal Fourier coefficient: `F̂(0) = 768`. -/
theorem fourier_F_zero : fourier (fun x => (F x : ℂ)) 0 = 768 := by
  rw [fourier_F_eq_single]
  have hres : restrictA (0 : DualG) = (0, 0) := by
    ext <;> decide
  have hpkt : pktFormula (0, 0) = Packet.N 0 false 0 := by decide
  rw [hres, hpkt, fourier_evalPacket]
  change (∑ k : Fin 6, fourier (fun x => (evalAtom (packetAtom (0, 0) (.N 0 false 0) k) x : ℂ)) 0) = 768
  rw [Fin.sum_univ_six]
  have hp0 : packetAtom (0, 0) (.N 0 false 0) (0 : Fin 6) = ⟨(0, 0, 0), (0, 0), 1⟩ := rfl
  have hp1 : packetAtom (0, 0) (.N 0 false 0) (1 : Fin 6) = ⟨(3, 0, 0), (0, 0), 1⟩ := rfl
  have hp2 : packetAtom (0, 0) (.N 0 false 0) (2 : Fin 6) = ⟨(6, 0, 0), (0, 0), 1⟩ := rfl
  have hp3 : packetAtom (0, 0) (.N 0 false 0) (3 : Fin 6) = ⟨(2, 0, 0), (0, 0), -2⟩ := rfl
  have hp4 : packetAtom (0, 0) (.N 0 false 0) (4 : Fin 6) = ⟨(5, 0, 0), (0, 0), 1⟩ := rfl
  have hp5 : packetAtom (0, 0) (.N 0 false 0) (5 : Fin 6) = ⟨(8, 0, 0), (0, 0), 1⟩ := rfl
  rw [hp0, hp1, hp2, hp3, hp4, hp5]
  simp only [fourier_evalAtom, fourier_canonicalPulse, hres, ↓reduceIte, charG_zero_left, mul_one]
  norm_num

/-! ### The Constructed Difference Set in `GAdd` and `G` -/

/-- The additive difference set `D = {x ∈ GAdd | F(x) = -2}`. -/
def DAdd : Finset GAdd :=
  Finset.univ.filter (fun x : GAdd => F x = -2)

theorem DAdd_isAddDifferenceSet : IsAddDifferenceSet DAdd 73536 36672 :=
  difference_set_of_flat_spectrum F F_pm2 fourier_F_zero fourier_F_norm

/-- The multiplicative difference set `D ⊆ G = C₉ × C₈³ × C₂⁵`. -/
def D : Finset G :=
  DAdd.map Multiplicative.ofAdd.toEmbedding

theorem D_isDifferenceSet : IsDifferenceSet D 73536 36672 :=
  isDifferenceSet_map_ofAdd DAdd_isAddDifferenceSet

end

end Lander

-- ===== Lander (root module) =====

/-!
# Counterexample to Lander's Conjecture and Affirmative Answer to FLSS Question 6.8

This root module assembles the complete machine-checked proof that **Lander's conjecture is false**:

- In the finite abelian group `G = C₉ × C₈³ × C₂⁵` of order `v = 147456 = 3² · 2¹⁴`,
  there exists a `(147456, 73536, 36672)` Hadamard difference set `D` of order
  `n = 73536 - 36672 = 36864 = 3² · 2¹²`.
- The prime `p = 3` divides both `v` and `n`, while every Sylow `3`-subgroup of `G`
  is cyclic (isomorphic to `C₉`).
- This simultaneously gives an affirmative answer to Question 6.8 of
  Feng–Leung–Schmidt–Smith (2014), with `a = 7` and `|H| = 2¹⁴`.

## Module Architecture

1. `Lander.Statement`: Definitions of `IsDifferenceSet`, `IsHadamardDifferenceSet`,
   `LanderConjecture`, `LanderConjectureNontrivial`, `LanderConjectureUniv`, and `FLSSQuestion6_8`.
2. `Lander.Group`: The group `G = C₉ × C₈³ × C₂⁵`, `sylow3_cyclic`, coset decomposition
   `Cell × Offset ≃ GAdd`, character algebra on `A = 4C₈³ × C₂⁵`, and bit identities for `Q`-shifts.
3. `Lander.Fourier`: Explicit characters on `GAdd`, orthogonality, Formula (1),
   the `L`/`N`/`Q` spectral norm lemmas, and the Section 5 Fourier difference-set criterion.
4. `Lander.Construction`: Closed-form 256-packet construction (`pktFormula`) over `𝔽₈` and row 2.
5. `Lander.CellTable`: Radix-indexed cell grouping (504 single `±2` cells, 72 four-term `±1` cells)
   and the 792-atom bijection verified in Lean's kernel via `decide`.
6. `Lander.MainProof`: Pointwise `±2` theorem (`F_pm2`), flat spectrum (`fourier_F_norm`,
   `fourier_F_zero`), and the resulting difference set `D`.
-/

namespace Lander

/-- **Main Counterexample Theorem.**
In the finite abelian group `G = C₉ × C₈³ × C₂⁵`, the subset `D` is a
`(147456, 73536, 36672)` Hadamard difference set of order `n = 36864 = 3² · 2¹²`,
`3` divides both `|G|` and `n`, and every Sylow `3`-subgroup of `G` is cyclic. -/
theorem lander_counterexample :
    Fintype.card G = 147456 ∧
    IsDifferenceSet D 73536 36672 ∧
    IsHadamardDifferenceSet D 192 ∧
    Nat.Prime 3 ∧
    3 ∣ Fintype.card G ∧
    3 ∣ (73536 - 36672) ∧
    (∀ P : Sylow 3 G, IsCyclic P) := by
  refine ⟨card_G, D_isDifferenceSet, ?_, by decide, ?_, by decide, sylow3_cyclic⟩
  · refine ⟨by rw [card_G]; decide, ?_⟩
    simpa using D_isDifferenceSet
  · rw [card_G]; decide

/-- **Disproof of Lander's Conjecture (nontrivial form with `1 < k < |G|/2` and `0 < λ < k`).** -/
theorem not_lander_conjecture_nontrivial : ¬ LanderConjectureNontrivial := by
  intro hLander
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
  have hnot := hLander G D 73536 36672 3 D_isDifferenceSet
    (by decide)
    (by rw [card_G]; decide)
    (by decide)
    (by decide)
    (by decide)
    (by rw [card_G]; decide)
    (by decide)
    P
  exact hnot (sylow3_cyclic P)

/-- **Disproof of Lander's Conjecture** (Lander 1983, *Symmetric Designs*, p. 224). -/
theorem not_lander_conjecture : ¬ LanderConjecture := by
  intro hLander
  apply not_lander_conjecture_nontrivial
  intro G' _ _ _ D' k lam p hD _ _ _ hlt hp hdv hdn P
  exact hLander G' D' k lam p hD hlt hp hdv hdn P

/-- **Universe-polymorphic disproof of Lander's Conjecture.** -/
theorem not_lander_conjecture_univ.{u} : ¬ LanderConjectureUniv.{u} := by
  intro hLander
  let e : G ≃* ULift.{u} G :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have hcard : Fintype.card (ULift.{u} G) = 147456 := by
    rw [Fintype.card_ulift, card_G]
  have hD : IsDifferenceSet (D.map e.toEquiv.toEmbedding) 73536 36672 :=
    isDifferenceSet_map_mulEquiv e D_isDifferenceSet
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 (ULift.{u} G)))
  have hcyc : IsCyclic P := by
    let Q : Subgroup G := P.toSubgroup.map e.symm.toMonoidHom
    have hQ : IsPGroup 3 Q := P.isPGroup'.map e.symm.toMonoidHom
    obtain ⟨S, hQS⟩ := hQ.exists_le_sylow
    have hS : IsCyclic S := sylow3_cyclic S
    let f : P →* S :=
      { toFun := fun g => ⟨e.symm g.1, hQS ⟨g.1, g.2, rfl⟩⟩
        map_one' := Subtype.ext (map_one e.symm)
        map_mul' := fun a b => Subtype.ext (map_mul e.symm a.1 b.1) }
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact e.symm.injective (congrArg Subtype.val hab)
    exact isCyclic_of_injective f hf
  exact hLander (ULift.{u} G) (D.map e.toEquiv.toEmbedding) 73536 36672 3 hD
    (by decide) (by decide) (by rw [hcard]; decide) (by decide) P hcyc

/-- **Affirmative Answer to Feng–Leung–Schmidt–Smith (2014), Question 6.8.**
There exists a Hadamard difference set in `C₉ × H` where `H = C₈³ × C₂⁵` is an abelian group
of order `2^(2·7)` (`a = 7 ≥ 4`). -/
theorem flss_question_6_8 : FLSSQuestion6_8 := by
  refine ⟨7, H, inferInstance, inferInstance, inferInstance,
    D.map G_mulEquiv_prod.toEquiv.toEmbedding, by decide, ?_, ?_⟩
  · rw [card_H]; decide
  · refine ⟨?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_multiplicative, ZMod.card, card_H]; decide
    · simpa using isDifferenceSet_map_mulEquiv G_mulEquiv_prod D_isDifferenceSet

end Lander

theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_lander_s_conjecture.main) := by
  intro h
  apply Lander.not_lander_conjecture_univ
  intro G _ _ _ D k lam p hD hlt hp hdv hdn P
  obtain ⟨hk, hmul⟩ := hD
  subst hk
  exact h G D lam p (fun g hg => hmul g hg) hlt hp hdv hdn P
