import OMAStatements.S_mo_280126
import Mathlib

/-!
Disproof of `mo-280126` (stronger representation-theoretic form of Kenneth Brown's problem).

Counterexample: `G = PGL(2, 7)` (order 336) and `H = ⟨s⟩` (order 2, `s : x ↦ -1/x` in `PSL(2, 7)`).
The 10 maximal subgroups of `G` containing `H` (`PSL(2, 7)`, four `D_12` pair stabilizers, and
five `D_16` centralizers) generate a 25-subgroup crosscut closure `I(M_H)`. By Rota's dual
crosscut lemma, `μ(K, G) = 0` outside `I(M_H)`. Evaluating on the 1-dimensional sign representation
`sgnRep` and the 7-dimensional Steinberg representation `stRep` gives
`chiRep sgnRep H = -4` and `chiRep stRep H = 4`, so `chiRep sgnRep H * chiRep stRep H = -16 < 0`.
-/

namespace MO280126

/-! ## MO280126/Group.lean -/

abbrev P1 := Option (ZMod 7)

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Fast computable inverse on `ZMod 7` (`inv7 x = x⁻¹`). -/
def inv7 (x : ZMod 7) : ZMod 7 :=
  match x.val with
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | _ => 0

lemma inv7_mul (x : ZMod 7) (hx : x ≠ 0) : inv7 x * x = 1 := by
  revert x hx; decide

lemma mul_inv7 (x : ZMod 7) (hx : x ≠ 0) : x * inv7 x = 1 := by
  revert x hx; decide

lemma inv7_ne_zero {x : ZMod 7} (hx : x ≠ 0) : inv7 x ≠ 0 := by
  revert x hx; decide

lemma inv7_mul_eq (x y : ZMod 7) : inv7 (x * y) = inv7 x * inv7 y := by
  revert x y; decide

lemma inv7_one : inv7 1 = 1 := by decide

lemma inv7_inv7 (x : ZMod 7) : inv7 (inv7 x) = x := by
  revert x; decide

/-- Canonical fractional linear transformation on `P1 = Option (ZMod 7)`. -/
def flt (a b c d : ZMod 7) : P1 → P1
  | none => if c = 0 then none else some (a * inv7 c)
  | some z => if c * z + d = 0 then none else some ((a * z + b) * inv7 (c * z + d))

lemma flt_scale {k : ZMod 7} (hk : k ≠ 0) (a b c d : ZMod 7) (x : P1) :
    flt (k * a) (k * b) (k * c) (k * d) x = flt a b c d x := by
  cases x with
  | none =>
    simp only [flt, mul_eq_zero, hk, false_or]
    split_ifs with hc
    · rfl
    · congr 1
      rw [inv7_mul_eq]
      have h1 : k * inv7 k = 1 := mul_inv7 k hk
      calc k * a * (inv7 k * inv7 c) = a * inv7 c * (k * inv7 k) := by ring
        _ = a * inv7 c := by rw [h1, mul_one]
  | some z =>
    have hmul : k * c * z + k * d = k * (c * z + d) := by ring
    simp only [flt, hmul, mul_eq_zero, hk, false_or]
    split_ifs with hd
    · rfl
    · congr 1
      have hnum : k * a * z + k * b = k * (a * z + b) := by ring
      rw [hnum, inv7_mul_eq]
      have h1 : k * inv7 k = 1 := mul_inv7 k hk
      calc k * (a * z + b) * (inv7 k * inv7 (c * z + d))
          = (a * z + b) * inv7 (c * z + d) * (k * inv7 k) := by ring
        _ = (a * z + b) * inv7 (c * z + d) := by rw [h1, mul_one]

lemma flt_one (x : P1) : flt 1 0 0 1 x = x := by
  cases x with
  | none => simp [flt]
  | some z => simp [flt, inv7_one]

lemma flt_comp {a1 b1 c1 d1 a2 b2 c2 d2 : ZMod 7}
    (h2 : a2 * d2 - b2 * c2 ≠ 0) (x : P1) :
    flt a1 b1 c1 d1 (flt a2 b2 c2 d2 x) =
      flt (a1 * a2 + b1 * c2) (a1 * b2 + b1 * d2) (c1 * a2 + d1 * c2) (c1 * b2 + d1 * d2) x := by
  cases x with
  | none =>
    simp only [flt]
    by_cases hc2 : c2 = 0
    · have ha2 : a2 ≠ 0 := by intro h; apply h2; simp [h, hc2]
      simp only [hc2, ↓reduceIte, mul_zero, add_zero, mul_eq_zero, ha2, or_false]
      split_ifs with hc1
      · rfl
      · congr 1
        rw [inv7_mul_eq]
        have hka : a2 * inv7 a2 = 1 := mul_inv7 a2 ha2
        calc a1 * inv7 c1 = a1 * inv7 c1 * (a2 * inv7 a2) := by rw [hka, mul_one]
          _ = a1 * a2 * (inv7 c1 * inv7 a2) := by ring
    · simp only [hc2, ↓reduceIte]
      have hkc : c2 * inv7 c2 = 1 := mul_inv7 c2 hc2
      have hden : c1 * (a2 * inv7 c2) + d1 = (c1 * a2 + d1 * c2) * inv7 c2 := by
        calc c1 * (a2 * inv7 c2) + d1 = c1 * (a2 * inv7 c2) + d1 * (c2 * inv7 c2) := by
              rw [hkc, mul_one]
          _ = (c1 * a2 + d1 * c2) * inv7 c2 := by ring
      have hnum : a1 * (a2 * inv7 c2) + b1 = (a1 * a2 + b1 * c2) * inv7 c2 := by
        calc a1 * (a2 * inv7 c2) + b1 = a1 * (a2 * inv7 c2) + b1 * (c2 * inv7 c2) := by
              rw [hkc, mul_one]
          _ = (a1 * a2 + b1 * c2) * inv7 c2 := by ring
      rw [hden, hnum]
      simp only [mul_eq_zero, inv7_ne_zero hc2, or_false]
      split_ifs with hden0
      · rfl
      · congr 1
        rw [inv7_mul_eq, inv7_inv7]
        have hkc' : inv7 c2 * c2 = 1 := inv7_mul c2 hc2
        calc (a1 * a2 + b1 * c2) * inv7 c2 * (inv7 (c1 * a2 + d1 * c2) * c2)
            = (a1 * a2 + b1 * c2) * inv7 (c1 * a2 + d1 * c2) * (inv7 c2 * c2) := by ring
          _ = (a1 * a2 + b1 * c2) * inv7 (c1 * a2 + d1 * c2) := by rw [hkc', mul_one]
  | some z =>
    simp only [flt]
    by_cases hcz : c2 * z + d2 = 0
    · simp only [hcz, ↓reduceIte]
      have hnum_ne : a2 * z + b2 ≠ 0 := by
        intro h0
        apply h2
        have hcalc : (a2 * d2 - b2 * c2) * z = (a2 * z + b2) * d2 - b2 * (c2 * z + d2) := by ring
        by_cases hz : z = 0
        · rw [hz, mul_zero, zero_add] at hcz h0
          simp [hcz, h0]
        · have : (a2 * d2 - b2 * c2) * z = 0 := by rw [hcalc, h0, hcz]; ring
          exact (mul_eq_zero.mp this).resolve_right hz
      have hden_eq : (c1 * a2 + d1 * c2) * z + (c1 * b2 + d1 * d2) =
          c1 * (a2 * z + b2) + d1 * (c2 * z + d2) := by ring
      have hnum_eq : (a1 * a2 + b1 * c2) * z + (a1 * b2 + b1 * d2) =
          a1 * (a2 * z + b2) + b1 * (c2 * z + d2) := by ring
      rw [hden_eq, hnum_eq, hcz, mul_zero, add_zero, mul_zero, add_zero]
      simp only [mul_eq_zero, hnum_ne, or_false]
      split_ifs with hc1
      · rfl
      · congr 1
        rw [inv7_mul_eq]
        have hkn : (a2 * z + b2) * inv7 (a2 * z + b2) = 1 := mul_inv7 _ hnum_ne
        calc a1 * inv7 c1 = a1 * inv7 c1 * ((a2 * z + b2) * inv7 (a2 * z + b2)) := by
              rw [hkn, mul_one]
          _ = a1 * (a2 * z + b2) * (inv7 c1 * inv7 (a2 * z + b2)) := by ring
    · simp only [hcz, ↓reduceIte]
      have hkc : (c2 * z + d2) * inv7 (c2 * z + d2) = 1 := mul_inv7 _ hcz
      have hden : c1 * ((a2 * z + b2) * inv7 (c2 * z + d2)) + d1 =
          ((c1 * a2 + d1 * c2) * z + (c1 * b2 + d1 * d2)) * inv7 (c2 * z + d2) := by
        calc c1 * ((a2 * z + b2) * inv7 (c2 * z + d2)) + d1
            = c1 * ((a2 * z + b2) * inv7 (c2 * z + d2)) +
              d1 * ((c2 * z + d2) * inv7 (c2 * z + d2)) := by rw [hkc, mul_one]
          _ = ((c1 * a2 + d1 * c2) * z + (c1 * b2 + d1 * d2)) * inv7 (c2 * z + d2) := by ring
      have hnum : a1 * ((a2 * z + b2) * inv7 (c2 * z + d2)) + b1 =
          ((a1 * a2 + b1 * c2) * z + (a1 * b2 + b1 * d2)) * inv7 (c2 * z + d2) := by
        calc a1 * ((a2 * z + b2) * inv7 (c2 * z + d2)) + b1
            = a1 * ((a2 * z + b2) * inv7 (c2 * z + d2)) +
              b1 * ((c2 * z + d2) * inv7 (c2 * z + d2)) := by rw [hkc, mul_one]
          _ = ((a1 * a2 + b1 * c2) * z + (a1 * b2 + b1 * d2)) * inv7 (c2 * z + d2) := by ring
      rw [hden, hnum]
      simp only [mul_eq_zero, inv7_ne_zero hcz, or_false]
      split_ifs with hden0
      · rfl
      · congr 1
        rw [inv7_mul_eq, inv7_inv7]
        have hkc' : inv7 (c2 * z + d2) * (c2 * z + d2) = 1 := inv7_mul _ hcz
        calc ((a1 * a2 + b1 * c2) * z + (a1 * b2 + b1 * d2)) * inv7 (c2 * z + d2) *
              (inv7 ((c1 * a2 + d1 * c2) * z + (c1 * b2 + d1 * d2)) * (c2 * z + d2))
            = ((a1 * a2 + b1 * c2) * z + (a1 * b2 + b1 * d2)) *
              inv7 ((c1 * a2 + d1 * c2) * z + (c1 * b2 + d1 * d2)) *
              (inv7 (c2 * z + d2) * (c2 * z + d2)) := by ring
          _ = ((a1 * a2 + b1 * c2) * z + (a1 * b2 + b1 * d2)) *
              inv7 ((c1 * a2 + d1 * c2) * z + (c1 * b2 + d1 * d2)) := by rw [hkc', mul_one]

/-- Canonical representatives of elements of `PGL(2, 7)`. -/
structure PGL27 where
  a : ZMod 7
  b : ZMod 7
  c : ZMod 7
  d : ZMod 7
  det_ne : a * d - b * c ≠ 0
  norm : (c = 0 ∧ d = 1) ∨ c = 1
deriving DecidableEq

namespace PGL27

lemma ext {x y : PGL27} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp only [mk.injEq]; exact ⟨ha, hb, hc, hd⟩

def det (g : PGL27) : ZMod 7 := g.a * g.d - g.b * g.c

def mkNorm (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) : PGL27 :=
  if hc : c = 0 then
    have hd : d ≠ 0 := by intro h; apply hdet; simp [h, hc]
    { a := a * inv7 d
      b := b * inv7 d
      c := 0
      d := 1
      det_ne := by
        simp only [mul_one, mul_zero, sub_zero, ne_eq, mul_eq_zero, inv7_ne_zero hd, or_false]
        intro ha; apply hdet; simp [ha, hc]
      norm := Or.inl ⟨rfl, rfl⟩ }
  else
    { a := a * inv7 c
      b := b * inv7 c
      c := 1
      d := d * inv7 c
      det_ne := by
        have h : a * inv7 c * (d * inv7 c) - b * inv7 c * 1 =
            (a * d - b * c) * (inv7 c * inv7 c) := by
          have hkc : c * inv7 c = 1 := mul_inv7 c hc
          calc a * inv7 c * (d * inv7 c) - b * inv7 c * 1
              = a * inv7 c * (d * inv7 c) - b * inv7 c * (c * inv7 c) := by rw [hkc]
            _ = (a * d - b * c) * (inv7 c * inv7 c) := by ring
        rw [h]
        exact mul_ne_zero hdet (mul_ne_zero (inv7_ne_zero hc) (inv7_ne_zero hc))
      norm := Or.inr rfl }

lemma flt_mkNorm (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) (x : P1) :
    flt (mkNorm a b c d hdet).a (mkNorm a b c d hdet).b
        (mkNorm a b c d hdet).c (mkNorm a b c d hdet).d x = flt a b c d x := by
  unfold mkNorm
  split_ifs with hc
  · have hd : d ≠ 0 := by intro h; apply hdet; simp [h, hc]
    have h1 : inv7 d * a = a * inv7 d := mul_comm _ _
    have h2 : inv7 d * b = b * inv7 d := mul_comm _ _
    have h3 : inv7 d * c = 0 := by simp [hc]
    have h4 : inv7 d * d = 1 := inv7_mul d hd
    dsimp only
    rw [← h1, ← h2, ← h3, ← h4]
    exact flt_scale (inv7_ne_zero hd) a b c d x
  · have h1 : inv7 c * a = a * inv7 c := mul_comm _ _
    have h2 : inv7 c * b = b * inv7 c := mul_comm _ _
    have h3 : inv7 c * c = 1 := inv7_mul c hc
    have h4 : inv7 c * d = d * inv7 c := mul_comm _ _
    dsimp only
    rw [← h1, ← h2, ← h3, ← h4]
    exact flt_scale (inv7_ne_zero hc) a b c d x

instance : One PGL27 where
  one := ⟨1, 0, 0, 1, by decide, Or.inl ⟨rfl, rfl⟩⟩

def mulG (x y : PGL27) : PGL27 :=
  mkNorm
    (x.a * y.a + x.b * y.c) (x.a * y.b + x.b * y.d)
    (x.c * y.a + x.d * y.c) (x.c * y.b + x.d * y.d)
    (by
      have h : (x.a * y.a + x.b * y.c) * (x.c * y.b + x.d * y.d) -
          (x.a * y.b + x.b * y.d) * (x.c * y.a + x.d * y.c) =
          (x.a * x.d - x.b * x.c) * (y.a * y.d - y.b * y.c) := by ring
      rw [h]
      exact mul_ne_zero x.det_ne y.det_ne)

def invG (x : PGL27) : PGL27 :=
  mkNorm x.d (-x.b) (-x.c) x.a (by
    have h : x.d * x.a - -x.b * -x.c = x.a * x.d - x.b * x.c := by ring
    rw [h]; exact x.det_ne)

instance : Mul PGL27 where
  mul := mulG

instance : Inv PGL27 where
  inv := invG

def act (g : PGL27) (x : P1) : P1 := flt g.a g.b g.c g.d x

lemma act_one (x : P1) : act 1 x = x := flt_one x

lemma act_mul (g h : PGL27) (x : P1) : act (g * h) x = act g (act h x) := by
  show flt (mulG g h).a (mulG g h).b (mulG g h).c (mulG g h).d x =
    flt g.a g.b g.c g.d (flt h.a h.b h.c h.d x)
  unfold mulG
  rw [flt_mkNorm, flt_comp h.det_ne]

lemma act_inv_left (g : PGL27) (x : P1) : act g⁻¹ (act g x) = x := by
  show flt (invG g).a (invG g).b (invG g).c (invG g).d (flt g.a g.b g.c g.d x) = x
  unfold invG
  rw [flt_mkNorm, flt_comp g.det_ne]
  have h11 : g.d * g.a + -g.b * g.c = (g.a * g.d - g.b * g.c) * 1 := by ring
  have h12 : g.d * g.b + -g.b * g.d = (g.a * g.d - g.b * g.c) * 0 := by ring
  have h21 : -g.c * g.a + g.a * g.c = (g.a * g.d - g.b * g.c) * 0 := by ring
  have h22 : -g.c * g.b + g.a * g.d = (g.a * g.d - g.b * g.c) * 1 := by ring
  rw [h11, h12, h21, h22, flt_scale g.det_ne, flt_one]

lemma act_inv_right (g : PGL27) (x : P1) : act g (act g⁻¹ x) = x := by
  show flt g.a g.b g.c g.d (flt (invG g).a (invG g).b (invG g).c (invG g).d x) = x
  unfold invG
  have hdet' : g.d * g.a - -g.b * -g.c ≠ 0 := by
    have h : g.d * g.a - -g.b * -g.c = g.a * g.d - g.b * g.c := by ring
    rw [h]; exact g.det_ne
  rw [flt_mkNorm, flt_comp hdet']
  have h11 : g.a * g.d + g.b * -g.c = (g.a * g.d - g.b * g.c) * 1 := by ring
  have h12 : g.a * -g.b + g.b * g.a = (g.a * g.d - g.b * g.c) * 0 := by ring
  have h21 : g.c * g.d + g.d * -g.c = (g.a * g.d - g.b * g.c) * 0 := by ring
  have h22 : g.c * -g.b + g.d * g.a = (g.a * g.d - g.b * g.c) * 1 := by ring
  rw [h11, h12, h21, h22, flt_scale g.det_ne, flt_one]

def toPerm (g : PGL27) : Equiv.Perm P1 where
  toFun := act g
  invFun := act g⁻¹
  left_inv := act_inv_left g
  right_inv := act_inv_right g

lemma toPerm_one : toPerm 1 = 1 :=
  Equiv.ext fun x => act_one x

lemma toPerm_mul (g h : PGL27) : toPerm (g * h) = toPerm g * toPerm h :=
  Equiv.ext fun x => act_mul g h x

lemma toPerm_injective : Function.Injective toPerm := by
  intro x y hxy
  have hact : ∀ p : P1, act x p = act y p := fun p => congrArg (fun e => e p) hxy
  have hnone := hact none
  rcases x.norm with ⟨hxc, hxd⟩ | hxc <;> rcases y.norm with ⟨hyc, hyd⟩ | hyc
  · have h0 := hact (some 0)
    have h1 := hact (some 1)
    simp only [act, flt, hxc, hxd, hyc, hyd, mul_zero, zero_add, one_ne_zero, ↓reduceIte,
      inv7_one, mul_one, Option.some.injEq] at h0 h1
    apply ext _ h0 (by rw [hxc, hyc]) (by rw [hxd, hyd])
    calc x.a = x.a + x.b - x.b := by ring
      _ = y.a + y.b - y.b := by rw [h1, h0]
      _ = y.a := by ring
  · simp only [act, flt, hxc, hyc, ↓reduceIte, one_ne_zero] at hnone
    exact absurd hnone (by simp)
  · simp only [act, flt, hxc, hyc, ↓reduceIte, one_ne_zero] at hnone
    exact absurd hnone (by simp)
  · simp only [act, flt, hxc, hyc, one_ne_zero, ↓reduceIte, inv7_one, mul_one,
      Option.some.injEq] at hnone
    have hpole := hact (some (-x.d))
    have hzero : (1 : ZMod 7) * -x.d + x.d = 0 := by ring
    simp only [act, flt, hxc, hyc, hzero, ↓reduceIte] at hpole
    have hyd : (1 : ZMod 7) * -x.d + y.d = 0 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at hpole
      exact absurd hpole (by simp)
    have hd : x.d = y.d := by
      calc x.d = x.d + ((1 : ZMod 7) * -x.d + y.d) := by rw [hyd, add_zero]
        _ = y.d := by ring
    have h1 := hact (some (1 - x.d))
    have h1x : (1 : ZMod 7) * (1 - x.d) + x.d = 1 := by ring
    have h1y : (1 : ZMod 7) * (1 - x.d) + y.d = 1 := by rw [← hd]; ring
    simp only [act, flt, hxc, hyc, h1x, h1y, one_ne_zero, ↓reduceIte, inv7_one, mul_one,
      Option.some.injEq] at h1
    apply ext hnone _ (by rw [hxc, hyc]) hd
    calc x.b = (x.a * (1 - x.d) + x.b) - x.a * (1 - x.d) := by ring
      _ = (y.a * (1 - x.d) + y.b) - y.a * (1 - x.d) := by rw [h1, hnone]
      _ = y.b := by ring

instance : Group PGL27 where
  mul := (· * ·)
  one := 1
  inv := Inv.inv
  mul_assoc a b c := toPerm_injective (by simp only [toPerm_mul, mul_assoc])
  one_mul a := toPerm_injective (by simp only [toPerm_mul, toPerm_one, one_mul])
  mul_one a := toPerm_injective (by simp only [toPerm_mul, toPerm_one, mul_one])
  inv_mul_cancel a := toPerm_injective (Equiv.ext fun x => by
    simp only [toPerm_mul, toPerm_one, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_one,
      id_eq]
    exact act_inv_left a x)

def toPermHom : PGL27 →* Equiv.Perm P1 where
  toFun := toPerm
  map_one' := toPerm_one
  map_mul' := toPerm_mul

instance : MulAction PGL27 P1 := MulAction.compHom P1 toPermHom

/-- Explicit 336-element `Fintype` via `42 + 294` canonical coordinates. -/
abbrev Coord :=
  { p : ZMod 7 × ZMod 7 // p.1 ≠ 0 } ⊕
  { t : ZMod 7 × ZMod 7 × ZMod 7 // t.1 * t.2.2 - t.2.1 ≠ 0 }

def toCoord (g : PGL27) : Coord :=
  if hc : g.c = 0 then
    Sum.inl ⟨(g.a, g.b), by
      dsimp only
      intro ha; apply g.det_ne; simp [ha, hc]⟩
  else
    Sum.inr ⟨(g.a, g.b, g.d), by
      have hc1 : g.c = 1 := g.norm.resolve_left (fun h => hc h.1)
      simpa [hc1] using g.det_ne⟩

def ofCoord : Coord → PGL27
  | Sum.inl ⟨(a, b), ha⟩ =>
      ⟨a, b, 0, 1, by simpa using ha, Or.inl ⟨rfl, rfl⟩⟩
  | Sum.inr ⟨(a, b, d), hd⟩ =>
      ⟨a, b, 1, d, by simpa using hd, Or.inr rfl⟩

def equivCoord : PGL27 ≃ Coord where
  toFun := toCoord
  invFun := ofCoord
  left_inv g := by
    unfold toCoord
    split_ifs with hc
    · have hd : g.d = 1 := (g.norm.resolve_right (by simp [hc])).2
      exact ext rfl rfl hc.symm hd.symm
    · have hc1 : g.c = 1 := g.norm.resolve_left (fun h => hc h.1)
      exact ext rfl rfl hc1.symm rfl
  right_inv c := by
    rcases c with ⟨⟨a, b⟩, ha⟩ | ⟨⟨a, b, d⟩, hd⟩
    · simp [toCoord, ofCoord]
    · simp [toCoord, ofCoord]

instance : Fintype PGL27 := Fintype.ofEquiv Coord equivCoord.symm

/-! ### Ultra-fast depth-1 boolean and sum evaluators over `ZMod 7` and `PGL27` -/

def all7 (f : ZMod 7 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6

lemma all7_iff (f : ZMod 7 → Bool) : all7 f = true ↔ ∀ x : ZMod 7, f x = true := by
  constructor
  · intro h x
    simp only [all7, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    fin_cases x <;> assumption
  · intro h
    simp [all7, h]

def sum7 (f : ZMod 7 → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

lemma sum7_eq (f : ZMod 7 → ℕ) : ∑ x : ZMod 7, f x = sum7 f := by
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) = sum7 f
  unfold sum7; omega

lemma sum_subtype_ite {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : {x : α // p x} → ℕ) :
    ∑ x : {x : α // p x}, f x = ∑ x : α, if h : p x then f ⟨x, h⟩ else 0 := by
  have h1 : ∑ x : {x : α // p x}, f x =
      ∑ x ∈ Finset.univ.filter p, if h : p x then f ⟨x, h⟩ else 0 := by
    refine Finset.sum_nbij (fun x => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun x _ y _ hxy => Subtype.ext hxy)
      (fun x hx => ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
      (fun x _ => by simp [x.2])
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> rfl

def allPGL (f : PGL27 → Bool) : Bool :=
  all7 (fun a => all7 (fun b =>
    if ha : a ≠ 0 then f ⟨a, b, 0, 1, by simpa using ha, Or.inl ⟨rfl, rfl⟩⟩ else true)) &&
  all7 (fun a => all7 (fun b => all7 (fun d =>
    if hd : a * d - b ≠ 0 then f ⟨a, b, 1, d, by simpa using hd, Or.inr rfl⟩ else true)))

lemma allPGL_iff (f : PGL27 → Bool) : allPGL f = true ↔ ∀ g : PGL27, f g = true := by
  constructor
  · intro h g
    have h12 := Bool.and_eq_true_iff.mp h
    have heq : ofCoord (toCoord g) = g := equivCoord.left_inv g
    rw [← heq]
    rcases toCoord g with ⟨⟨a, b⟩, ha⟩ | ⟨⟨a, b, d⟩, hd⟩
    · have h1 := ((all7_iff _).mp ((all7_iff _).mp h12.1 a) b)
      simpa [ofCoord, ha] using h1
    · have h2 := ((all7_iff _).mp ((all7_iff _).mp ((all7_iff _).mp h12.2 a) b) d)
      simpa [ofCoord, hd] using h2
  · intro h
    apply Bool.and_eq_true_iff.mpr
    constructor
    · rw [all7_iff]; intro a; rw [all7_iff]; intro b
      split_ifs with ha
      · exact h _
      · rfl
    · rw [all7_iff]; intro a; rw [all7_iff]; intro b; rw [all7_iff]; intro d
      split_ifs with hd
      · exact h _
      · rfl

def sumPGL (f : PGL27 → ℕ) : ℕ :=
  sum7 (fun a => sum7 (fun b =>
    if ha : a ≠ 0 then f ⟨a, b, 0, 1, by simpa using ha, Or.inl ⟨rfl, rfl⟩⟩ else 0)) +
  sum7 (fun a => sum7 (fun b => sum7 (fun d =>
    if hd : a * d - b ≠ 0 then f ⟨a, b, 1, d, by simpa using hd, Or.inr rfl⟩ else 0)))

lemma sum_PGL27 (f : PGL27 → ℕ) : ∑ g : PGL27, f g = sumPGL f := by
  have heq : ∑ g : PGL27, f g = ∑ c : Coord, f (ofCoord c) :=
    Fintype.sum_equiv equivCoord f (fun c => f (ofCoord c)) (fun g => by
      have h : ofCoord (equivCoord g) = g := equivCoord.left_inv g
      rw [h])
  rw [heq, Fintype.sum_sum_type]
  unfold sumPGL
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_subtype_ite (fun p : ZMod 7 × ZMod 7 => p.1 ≠ 0) (fun p => f (ofCoord (Sum.inl p)))]
    rw [Fintype.sum_prod_type, sum7_eq]
    refine congrArg sum7 (funext fun a => ?_)
    exact sum7_eq _
  · rw [sum_subtype_ite (fun t : ZMod 7 × ZMod 7 × ZMod 7 => t.1 * t.2.2 - t.2.1 ≠ 0)
      (fun t => f (ofCoord (Sum.inr t)))]
    rw [Fintype.sum_prod_type, sum7_eq]
    refine congrArg sum7 (funext fun a => ?_)
    rw [Fintype.sum_prod_type, sum7_eq]
    refine congrArg sum7 (funext fun b => ?_)
    exact sum7_eq _

lemma card_filter_PGL27 (p : PGL27 → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = sumPGL (fun g => if p g then 1 else 0) := by
  rw [Finset.card_filter, sum_PGL27]

lemma card_PGL27 : Fintype.card PGL27 = 336 := by
  have h : Fintype.card PGL27 = ∑ _g : PGL27, 1 := by simp
  rw [h, sum_PGL27]
  decide

/-- Quadratic character on `ZMod 7 \ {0}`: `true` iff `d ∈ {1, 2, 4}`. -/
def isSq7 (d : ZMod 7) : Bool := d == 1 || d == 2 || d == 4

lemma isSq7_mul {x y : ZMod 7} (hx : x ≠ 0) (hy : y ≠ 0) :
    isSq7 (x * y) = (isSq7 x == isSq7 y) := by
  revert x y hx hy; decide

lemma isSq7_sq_mul {k x : ZMod 7} (hk : k ≠ 0) :
    isSq7 (k * k * x) = isSq7 x := by
  revert k x hk; decide

def isPSL (g : PGL27) : Bool := isSq7 g.det

lemma isPSL_mkNorm (a b c d : ZMod 7) (hdet : a * d - b * c ≠ 0) :
    isPSL (mkNorm a b c d hdet) = isSq7 (a * d - b * c) := by
  unfold isPSL det mkNorm
  split_ifs with hc
  · have hd : d ≠ 0 := by intro h; apply hdet; simp [h, hc]
    dsimp only
    have h : a * inv7 d * 1 - b * inv7 d * 0 = (inv7 d * inv7 d) * (a * d - b * c) := by
      have hkd : inv7 d * d = 1 := inv7_mul d hd
      calc a * inv7 d * 1 - b * inv7 d * 0 = a * inv7 d * (inv7 d * d) := by
            rw [hkd, mul_one, mul_zero, sub_zero]
        _ = inv7 d * inv7 d * (a * d - b * c) := by rw [hc]; ring
    rw [h]
    exact isSq7_sq_mul (inv7_ne_zero hd)
  · dsimp only
    have h : a * inv7 c * (d * inv7 c) - b * inv7 c * 1 =
        (inv7 c * inv7 c) * (a * d - b * c) := by
      have hkc : c * inv7 c = 1 := mul_inv7 c hc
      calc a * inv7 c * (d * inv7 c) - b * inv7 c * 1
          = a * inv7 c * (d * inv7 c) - b * inv7 c * (c * inv7 c) := by rw [hkc]
        _ = inv7 c * inv7 c * (a * d - b * c) := by ring
    rw [h]
    exact isSq7_sq_mul (inv7_ne_zero hc)

lemma isPSL_mul (x y : PGL27) : isPSL (x * y) = (isPSL x == isPSL y) := by
  show isPSL (mulG x y) = _
  unfold mulG
  rw [isPSL_mkNorm]
  have h : (x.a * y.a + x.b * y.c) * (x.c * y.b + x.d * y.d) -
      (x.a * y.b + x.b * y.d) * (x.c * y.a + x.d * y.c) = x.det * y.det := by
    unfold det; ring
  rw [h]
  exact isSq7_mul x.det_ne y.det_ne

/-- Sign homomorphism `PGL(2, 7) →* ℤˣ` with kernel `PSL(2, 7)`. -/
def detSign : PGL27 →* ℤˣ where
  toFun g := if isPSL g then 1 else -1
  map_one' := by decide
  map_mul' x y := by
    simp only [isPSL_mul]
    cases isPSL x <;> cases isPSL y <;> decide

/-- `PSL(2, 7)` as the kernel of `detSign`. -/
def PSL : Subgroup PGL27 := detSign.ker

lemma mem_PSL_iff (g : PGL27) : g ∈ PSL ↔ isPSL g = true := by
  simp only [PSL, MonoidHom.mem_ker, detSign, MonoidHom.coe_mk, OneHom.coe_mk]
  cases isPSL g <;> decide

instance (g : PGL27) : Decidable (g ∈ PSL) :=
  decidable_of_iff (isPSL g = true) (mem_PSL_iff g).symm

lemma card_PSL : Fintype.card PSL = 168 := by
  rw [Fintype.card_subtype, card_filter_PGL27]
  decide

lemma PSL_ne_top : PSL ≠ ⊤ := by
  intro h
  have hmem : (⟨3, 0, 0, 1, by decide, Or.inl ⟨rfl, rfl⟩⟩ : PGL27) ∈ PSL := by
    rw [h]; trivial
  exact absurd hmem (by decide)

/-- The chosen involution `s : x ↦ -1/x` in `PSL(2, 7)`. -/
def sElem : PGL27 := ⟨0, 6, 1, 0, by decide, Or.inr rfl⟩

lemma sElem_ne_one : sElem ≠ 1 := by decide
lemma sElem_sq : sElem * sElem = 1 := by decide
lemma sElem_mem_PSL : sElem ∈ PSL := by decide

/-- The 2-element subgroup `H = ⟨s⟩ ≤ PSL(2, 7)`. -/
def HSub : Subgroup PGL27 where
  carrier := {g | g = 1 ∨ g = sElem}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (mul_one 1)
    · exact Or.inr (one_mul sElem)
    · exact Or.inr (mul_one sElem)
    · exact Or.inl sElem_sq
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · refine Or.inr ?_
      have h : sElem⁻¹ * sElem = sElem * sElem := by rw [inv_mul_cancel, sElem_sq]
      exact mul_right_cancel h

lemma mem_HSub_iff (g : PGL27) : g ∈ HSub ↔ g = 1 ∨ g = sElem := Iff.rfl

instance (g : PGL27) : Decidable (g ∈ HSub) :=
  decidable_of_iff (g = 1 ∨ g = sElem) (mem_HSub_iff g).symm

lemma sElem_mem_HSub : sElem ∈ HSub := Or.inr rfl

lemma HSub_le_iff (K : Subgroup PGL27) : HSub ≤ K ↔ sElem ∈ K := by
  constructor
  · intro h; exact h sElem_mem_HSub
  · rintro hs g (rfl | rfl)
    · exact K.one_mem
    · exact hs

/-- `PGL(2, 7)` acts 2-transitively on `P1 = Option (ZMod 7)`. -/
lemma two_transitive (x1 x2 y1 y2 : P1) (hx : x1 ≠ x2) (hy : y1 ≠ y2) :
    ∃ g : PGL27, g • x1 = y1 ∧ g • x2 = y2 := by
  suffices h : ∀ (u v : P1), u ≠ v → ∃ g : PGL27, g • none = u ∧ g • some 0 = v by
    obtain ⟨g1, hg1a, hg1b⟩ := h x1 x2 hx
    obtain ⟨g2, hg2a, hg2b⟩ := h y1 y2 hy
    refine ⟨g2 * g1⁻¹, ?_, ?_⟩
    · rw [mul_smul, ← hg1a, inv_smul_smul, hg2a]
    · rw [mul_smul, ← hg1b, inv_smul_smul, hg2b]
  intro u v huv
  cases u with
  | none =>
    cases v with
    | none => exact absurd rfl huv
    | some b =>
      refine ⟨⟨1, b, 0, 1, by simp, Or.inl ⟨rfl, rfl⟩⟩, ?_, ?_⟩ <;>
        simp [HSMul.hSMul, SMul.smul, toPermHom, toPerm, act, flt, inv7_one]
  | some a =>
    cases v with
    | none =>
      refine ⟨⟨a, 1, 1, 0, by simp, Or.inr rfl⟩, ?_, ?_⟩ <;>
        simp [HSMul.hSMul, SMul.smul, toPermHom, toPerm, act, flt, inv7_one]
    | some b =>
      have hab : a - b ≠ 0 := sub_ne_zero.mpr (fun h => huv (congrArg some h))
      refine ⟨⟨a, b, 1, 1, by simpa using hab, Or.inr rfl⟩, ?_, ?_⟩ <;>
        simp [HSMul.hSMul, SMul.smul, toPermHom, toPerm, act, flt, inv7_one]

/-! ### Finite element-order & centralizer facts on `PGL27` (fast `allPGL` / `sumPGL`) -/

def isInvTr (g : PGL27) : Bool := g.a + g.d == 0
def isOrd3Tr (g : PGL27) : Bool := let t := g.a + g.d; t * t == g.det
def isOrd7Tr (g : PGL27) : Bool := let t := g.a + g.d; g != 1 && (t * t == 4 * g.det)

lemma pow2_eq (g : PGL27) : g ^ 2 = g * g := sq g
lemma pow3_eq (g : PGL27) : g ^ 3 = g * g * g := by rw [pow_succ, pow_two]
lemma pow4_eq (g : PGL27) : g ^ 4 = (g * g) * (g * g) := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two]
lemma pow7_eq (g : PGL27) : g ^ 7 = (g * g * g) * (g * g * g) * g := by
  rw [show (7 : ℕ) = 3 + 3 + 1 from rfl, pow_add, pow_add, pow_one, pow3_eq]

lemma isInvTr_iff (g : PGL27) : isInvTr g = true ↔ g ≠ 1 ∧ g * g = 1 := by
  have hall : allPGL (fun x => isInvTr x == (x != 1 && x * x == 1)) = true := by decide
  have hg := (allPGL_iff _).mp hall g
  simp only [beq_iff_eq] at hg
  rw [hg]; simp

lemma isOrd3Tr_iff (g : PGL27) : isOrd3Tr g = true ↔ g ≠ 1 ∧ g ^ 3 = 1 := by
  have hall : allPGL (fun x => isOrd3Tr x == (x != 1 && x * x * x == 1)) = true := by decide
  have hg := (allPGL_iff _).mp hall g
  simp only [beq_iff_eq] at hg
  rw [hg, pow3_eq]; simp

lemma isOrd7Tr_iff (g : PGL27) : isOrd7Tr g = true ↔ g ≠ 1 ∧ g ^ 7 = 1 := by
  have hall : allPGL (fun x =>
      let x3 := x * x * x
      isOrd7Tr x == (x != 1 && x3 * x3 * x == 1)) = true := by decide
  have hg := (allPGL_iff _).mp hall g
  simp only [beq_iff_eq] at hg
  rw [hg, pow7_eq]; simp

lemma sElem_no_fixed (x : P1) : sElem • x ≠ x := by
  revert x; decide

lemma no_ord4_outside_PSL : ∀ g : PGL27, g ^ 4 = 1 → g ^ 2 ≠ 1 → g ∈ PSL := by
  have hall : allPGL (fun g =>
      let g2 := g * g
      !(g2 * g2 == 1 && g2 != 1) || isPSL g) = true := by decide
  intro g h4 h2
  have hg := (allPGL_iff _).mp hall g
  rw [pow4_eq] at h4; rw [pow2_eq] at h2
  rw [mem_PSL_iff]
  simpa [h4, h2] using hg

set_option maxHeartbeats 1600000 in
lemma cent_ord7_pow7 : ∀ x : PGL27, x ^ 7 = 1 → x ≠ 1 →
    ∀ g : PGL27, g * x = x * g → g ^ 7 = 1 := by
  have hall : allPGL (fun x =>
      !isOrd7Tr x || allPGL (fun g =>
        !(g * x == x * g) || (g == 1 || isOrd7Tr g))) = true := by
    decide
  intro x hx7 hx1 g hgx
  have hx := (allPGL_iff _).mp hall x
  have hord : isOrd7Tr x = true := (isOrd7Tr_iff x).mpr ⟨hx1, hx7⟩
  simp only [hord, Bool.not_true, Bool.false_or] at hx
  have hg := (allPGL_iff _).mp hx g
  simp only [hgx, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
    beq_iff_eq] at hg
  rcases hg with rfl | hg7
  · exact one_pow 7
  · exact ((isOrd7Tr_iff g).mp hg7).2

lemma card_cent_PSL_inv_s :
    (Finset.univ.filter (fun g : PGL27 => g ∈ PSL ∧ g * sElem = sElem * g ∧ g * g = 1)).card = 6 := by
  rw [card_filter_PGL27]
  decide

set_option maxHeartbeats 1200000 in
lemma outer_inv_cent_card : ∀ z : PGL27, z ∉ PSL → z * z = 1 →
    (Finset.univ.filter (fun g : PGL27 => g * z = z * g)).card = 12 := by
  have hall : allPGL (fun z =>
      !(!isPSL z && isInvTr z) ||
      (sumPGL (fun g => if g * z == z * g then 1 else 0) == 12)) = true := by
    decide
  intro z hz1 hz2
  have hzne : z ≠ 1 := by intro h; exact hz1 (h ▸ PSL.one_mem)
  have hz := (allPGL_iff _).mp hall z
  have hcond : (!isPSL z && isInvTr z) = true := by
    have hf : isPSL z = false := Bool.eq_false_iff.mpr (fun h => hz1 ((mem_PSL_iff z).mpr h))
    simp [hf, (isInvTr_iff z).mpr ⟨hzne, hz2⟩]
  simp only [hcond, Bool.not_true, Bool.false_or, beq_iff_eq] at hz
  rw [card_filter_PGL27]
  convert hz using 1

lemma ord3_mem_PSL : ∀ x : PGL27, x ^ 3 = 1 → x ∈ PSL := by
  have hall : allPGL (fun x => !isOrd3Tr x || isPSL x) = true := by decide
  intro x hx3
  by_cases hx1 : x = 1
  · rw [hx1]; exact PSL.one_mem
  · have hx := (allPGL_iff _).mp hall x
    have hord : isOrd3Tr x = true := (isOrd3Tr_iff x).mpr ⟨hx1, hx3⟩
    rw [mem_PSL_iff]
    simpa [hord] using hx

set_option maxHeartbeats 1200000 in
lemma no_PSL_inv_comm_ord3 : ∀ z : PGL27, z ∈ PSL → z ≠ 1 → z * z = 1 →
    ∀ x : PGL27, x ^ 3 = 1 → x ≠ 1 → z * x ≠ x * z := by
  have hall : allPGL (fun z =>
      !(isPSL z && isInvTr z) ||
      allPGL (fun x => !isOrd3Tr x || (z * x != x * z))) = true := by
    decide
  intro z hz1 hz2 hz3 x hx3 hx1
  have hz := (allPGL_iff _).mp hall z
  have hcond : (isPSL z && isInvTr z) = true := by
    simp [(mem_PSL_iff z).mp hz1, (isInvTr_iff z).mpr ⟨hz2, hz3⟩]
  simp only [hcond, Bool.not_true, Bool.false_or] at hz
  have hx := (allPGL_iff _).mp hz x
  have hord : isOrd3Tr x = true := (isOrd3Tr_iff x).mpr ⟨hx1, hx3⟩
  simpa [hord] using hx

set_option maxHeartbeats 1200000 in
lemma cent_ord3_le_two_inv : ∀ z : PGL27, z ≠ 1 → z * z = 1 →
    (Finset.univ.filter (fun x : PGL27 => x ^ 3 = 1 ∧ x ≠ 1 ∧ x * z = z * x)).card ≤ 2 := by
  have hall : allPGL (fun z =>
      !isInvTr z ||
      (sumPGL (fun x => if isOrd3Tr x && (x * z == z * x) then 1 else 0) <= 2)) = true := by
    decide
  intro z hz1 hz2
  have hz := (allPGL_iff _).mp hall z
  have hcond : isInvTr z = true := (isInvTr_iff z).mpr ⟨hz1, hz2⟩
  simp only [hcond, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hz
  rw [card_filter_PGL27]
  convert hz using 1
  congr 1; ext x
  simp [isOrd3Tr_iff, and_left_comm, and_comm]

set_option maxHeartbeats 1200000 in
lemma ord3_norm_ord3 : ∀ x y : PGL27, x ^ 3 = 1 → x ≠ 1 → y ^ 3 = 1 → y ≠ 1 →
    (x * y * x⁻¹ = y ∨ x * y * x⁻¹ = y⁻¹) → (x = y ∨ x = y⁻¹) := by
  have hall : allPGL (fun x =>
      !isOrd3Tr x || allPGL (fun y =>
        !isOrd3Tr y ||
        let y2 := y * y
        !((x * y == y * x) || (x * y == y2 * x)) ||
        ((x == y) || (x == y2)))) = true := by
    decide
  intro x y hx3 hx1 hy3 hy1 hnorm
  have hx := (allPGL_iff _).mp hall x
  have hox : isOrd3Tr x = true := (isOrd3Tr_iff x).mpr ⟨hx1, hx3⟩
  simp only [hox, Bool.not_true, Bool.false_or] at hx
  have hy := (allPGL_iff _).mp hx y
  have hoy : isOrd3Tr y = true := (isOrd3Tr_iff y).mpr ⟨hy1, hy3⟩
  simp only [hoy, Bool.not_true, Bool.false_or] at hy
  have hyinv : y⁻¹ = y * y := by
    apply mul_right_cancel (b := y)
    rw [inv_mul_cancel, ← pow3_eq, hy3]
  have hxy : x * y = y * x ∨ x * y = y * y * x := by
    rcases hnorm with h | h
    · left
      calc x * y = (x * y * x⁻¹) * x := by group
        _ = y * x := by rw [h]
    · right
      calc x * y = (x * y * x⁻¹) * x := by group
        _ = y⁻¹ * x := by rw [h]
        _ = y * y * x := by rw [hyinv]
  have hres : x = y ∨ x = y * y := by
    rcases hxy with h | h <;> simpa [h] using hy
  rw [hyinv]; exact hres

def fixCount (g : PGL27) : ℕ :=
  (if act g none == none then 1 else 0) +
  sum7 (fun z => if act g (some z) == some z then 1 else 0)

lemma card_fixedBy_eq_fixCount (g : PGL27) :
    (Finset.univ.filter (fun p : P1 => g • p = p)).card = fixCount g := by
  have h : (Finset.univ.filter (fun p : P1 => g • p = p)).card =
      ∑ p : P1, if g • p = p then 1 else 0 := Finset.card_filter _ _
  rw [h, Fintype.sum_option, sum7_eq]
  unfold fixCount
  congr 1
  · simp only [HSMul.hSMul, SMul.smul, toPermHom, MonoidHom.coe_mk, OneHom.coe_mk, beq_iff_eq]
    split_ifs <;> rfl
  · congr 1; ext z
    simp only [HSMul.hSMul, SMul.smul, toPermHom, MonoidHom.coe_mk, OneHom.coe_mk, beq_iff_eq]
    split_ifs <;> rfl

lemma ord7_unique_fix : ∀ x : PGL27, x ^ 7 = 1 → x ≠ 1 →
    (Finset.univ.filter (fun p : P1 => x • p = p)).card = 1 := by
  have hall : allPGL (fun x => !isOrd7Tr x || (fixCount x == 1)) = true := by decide
  intro x hx7 hx1
  rw [card_fixedBy_eq_fixCount]
  have hx := (allPGL_iff _).mp hall x
  have hord : isOrd7Tr x = true := (isOrd7Tr_iff x).mpr ⟨hx1, hx7⟩
  simpa [hord] using hx

end PGL27

/-! ## MO280126/Rep.lean -/

open PGL27

/-! ### 1. The 1-dimensional sign representation `sgnRep` on `ℂ` -/

/-- The 1-dimensional sign representation of `PGL(2, 7)` on `ℂ`, with kernel `PSL(2, 7)`. -/
def sgnRep : Representation ℂ PGL27 ℂ where
  toFun g := (detSign g : ℂ) • LinearMap.id
  map_one' := by
    ext; simp
  map_mul' x y := by
    ext
    simp only [map_mul, Units.val_mul, Int.cast_mul, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one]

lemma sgnRep_apply (g : PGL27) (v : ℂ) : sgnRep g v = (detSign g : ℂ) * v := by
  simp [sgnRep]

lemma sgnRep_isIrreducible : sgnRep.IsIrreducible := by
  have : Nontrivial (Subrepresentation sgnRep) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have h1 : (1 : ℂ) ∈ (⊤ : Subrepresentation sgnRep).toSubmodule := trivial
    rw [← h] at h1
    change (1 : ℂ) ∈ (⊥ : Submodule ℂ ℂ) at h1
    exact one_ne_zero ((Submodule.mem_bot ℂ).mp h1)
  refine ⟨fun W => ?_⟩
  by_cases h0 : W.toSubmodule = ⊥
  · left; exact Subrepresentation.ext h0
  · right
    apply Subrepresentation.ext
    change W.toSubmodule = ⊤
    rw [eq_top_iff]
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    intro x _
    have h1 : (x * v⁻¹) • v = x := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hv0]
    rw [← h1]
    exact W.toSubmodule.smul_mem _ hv

open Classical in
lemma finrank_invariants_sgnRep (K : Subgroup PGL27) :
    Module.finrank ℂ (Representation.invariants (sgnRep.comp K.subtype)) =
      if K ≤ PSL then 1 else 0 := by
  split_ifs with hK
  · have htop : Representation.invariants (sgnRep.comp K.subtype) = ⊤ := by
      rw [eq_top_iff]
      intro v _ k
      have hk : k.1 ∈ PSL := hK k.2
      have hds : detSign k.1 = 1 := hk
      simp [MonoidHom.comp_apply, sgnRep_apply, hds]
    rw [htop, finrank_top, Module.finrank_self]
  · have hbot : Representation.invariants (sgnRep.comp K.subtype) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [SetLike.not_le_iff_exists] at hK
      obtain ⟨g, hgK, hgPSL⟩ := hK
      have hds : detSign g = -1 := by
        unfold detSign
        have hf : isPSL g = false := Bool.eq_false_iff.mpr (fun h => hgPSL ((mem_PSL_iff g).mpr h))
        simp [hf]
      have hfix := hv ⟨g, hgK⟩
      simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, sgnRep_apply,
        hds, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hfix
      have hv0 : v = 0 := by
        have h2 : (2 : ℂ) * v = 0 := by linear_combination -hfix
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      exact (Submodule.mem_bot ℂ).mpr hv0
    rw [hbot, finrank_bot]

/-! ### 2. The 7-dimensional Steinberg representation `stRep` on `V0` -/

/-- Sum of coordinates linear functional `(P1 → ℂ) →ₗ[ℂ] ℂ`. -/
def sumLin : (P1 → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ x : P1, v x
  map_add' u v := Finset.sum_add_distrib
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

/-- The 7-dimensional zero-sum subspace `V0 = {v : P1 → ℂ | ∑ v = 0}`. -/
abbrev V0 : Type := LinearMap.ker sumLin

lemma card_P1 : Fintype.card P1 = 8 := by decide

/-- Permutation representation of `PGL(2, 7)` on `P1 → ℂ`. -/
def permRep : Representation ℂ PGL27 (P1 → ℂ) where
  toFun g :=
    { toFun := fun v x => v (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v x; simp
  map_mul' g h := by
    ext v x
    simp [Module.End.mul_apply, mul_inv_rev, mul_smul]

lemma permRep_apply (g : PGL27) (v : P1 → ℂ) (x : P1) :
    permRep g v x = v (g⁻¹ • x) := rfl

lemma sumLin_permRep (g : PGL27) (v : P1 → ℂ) :
    sumLin (permRep g v) = sumLin v := by
  simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, permRep_apply]
  exact Fintype.sum_equiv (MulAction.toPerm g⁻¹) (fun x => v (g⁻¹ • x)) v (fun _ => rfl)

/-- The 7-dimensional Steinberg representation of `PGL(2, 7)` on `V0`. -/
def stRep : Representation ℂ PGL27 V0 where
  toFun g :=
    { toFun := fun v => ⟨permRep g v.1, by
        rw [LinearMap.mem_ker, sumLin_permRep, LinearMap.mem_ker.mp v.2]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v x; simp
  map_mul' g h := by
    ext v x
    change permRep (g * h) v.1 x = permRep g (permRep h v.1) x
    simp [permRep_apply]

lemma stRep_apply (g : PGL27) (v : V0) (x : P1) :
    (stRep g v).1 x = v.1 (g⁻¹ • x) := rfl

/-- Standard spanning vectors `e_z ∈ V0`: `e_z(z) = 7`, `e_z(y) = -1` for `y ≠ z`. -/
def eVec (z : P1) : V0 :=
  ⟨fun y => if y = z then (7 : ℂ) else -1, by
    rw [LinearMap.mem_ker]
    simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk]
    have hsum : ∑ y : P1, (if y = z then (7 : ℂ) else -1) =
        ∑ y : P1, (if y = z then (8 : ℂ) else 0) + ∑ _y : P1, (-1 : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> norm_num
    rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      card_P1]
    norm_num⟩

lemma stRep_eVec (g : PGL27) (z : P1) : stRep g (eVec z) = eVec (g • z) := by
  apply Subtype.ext
  funext y
  simp only [stRep_apply, eVec]
  have hiff : g⁻¹ • y = z ↔ y = g • z := inv_smul_eq_iff
  simp [hiff]

lemma eVec_span (v : V0) :
    v = ∑ p : P1, (v.1 p / (8 : ℂ)) • eVec p := by
  apply Subtype.ext
  funext q
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, eVec]
  have h1 : ∀ p : P1, v.1 p / 8 * (if q = p then (7 : ℂ) else -1) =
      (if p = q then v.1 p else 0) - v.1 p / 8 := by
    intro p
    by_cases hp : p = q
    · subst hp; simp only [↓reduceIte]; ring
    · have hq : q ≠ p := Ne.symm hp
      simp only [hp, hq, ↓reduceIte]; ring
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hv0 : ∑ p : P1, v.1 p = 0 := LinearMap.mem_ker.mp v.2
  rw [hv0, zero_div, sub_zero]

lemma stab_card_pos (z : P1) :
    0 < (Finset.univ.filter (fun g : PGL27 => g • z = z)).card :=
  Finset.card_pos.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, one_smul _ _⟩⟩

lemma stRep_isIrreducible : stRep.IsIrreducible := by
  have : Nontrivial (Subrepresentation stRep) := by
    refine ⟨⟨⊥, ⊤, ?_⟩⟩
    intro h
    have hmem : eVec none ∈ (⊤ : Subrepresentation stRep).toSubmodule := trivial
    rw [← h] at hmem
    change eVec none ∈ (⊥ : Submodule ℂ V0) at hmem
    have h0 := congrArg (fun u : V0 => u.1 none) ((Submodule.mem_bot ℂ).mp hmem)
    simp [eVec] at h0
  refine ⟨fun W => ?_⟩
  by_cases hbot : W.toSubmodule = ⊥
  · left; exact Subrepresentation.ext hbot
  · right
    apply Subrepresentation.ext
    change W.toSubmodule = ⊤
    rw [eq_top_iff]
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hexz : ∃ z : P1, w.1 z ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hw0
      exact Subtype.ext (funext hall)
    obtain ⟨z, hwz⟩ := hexz
    let S : Finset PGL27 := Finset.univ.filter (fun g : PGL27 => g • z = z)
    let u : V0 := ∑ g ∈ S, stRep g w
    have huW : u ∈ W.toSubmodule :=
      W.toSubmodule.sum_mem fun g _ => W.apply_mem_toSubmodule g hwW
    have huz : u.1 z = (S.card : ℂ) * w.1 z := by
      simp only [u, Submodule.coe_sum, Finset.sum_apply, stRep_apply]
      have hterm : ∀ g ∈ S, w.1 (g⁻¹ • z) = w.1 z := by
        intro g hg
        have hgz : g • z = z := (Finset.mem_filter.mp hg).2
        have hgiz : g⁻¹ • z = z := by rw [inv_smul_eq_iff, hgz]
        rw [hgiz]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hu_inv : ∀ h : PGL27, h • z = z → stRep h u = u := by
      intro h hh
      simp only [u, map_sum]
      refine Finset.sum_nbij (fun g => h * g) ?_ ?_ ?_ ?_
      · intro g hg
        have hgz : g • z = z := (Finset.mem_filter.mp hg).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [mul_smul, hgz, hh]⟩
      · intro g1 _ g2 _ h12; exact mul_left_cancel h12
      · intro g hg
        refine ⟨h⁻¹ * g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_left h g⟩
        have hgz : g • z = z := (Finset.mem_filter.mp hg).2
        rw [mul_smul, hgz, inv_smul_eq_iff, hh]
      · intro g _
        show (stRep h) ((stRep g) w) = (stRep (h * g)) w
        rw [← Module.End.mul_apply, ← map_mul]
    have hu_const_off : ∀ y1 y2 : P1, y1 ≠ z → y2 ≠ z → u.1 y1 = u.1 y2 := by
      intro y1 y2 hy1 hy2
      obtain ⟨h, hhz, hhy⟩ := two_transitive z y1 z y2 hy1.symm hy2.symm
      have hfix := congrArg (fun v : V0 => v.1 y2) (hu_inv h hhz)
      rw [stRep_apply] at hfix
      have hinv : h⁻¹ • y2 = y1 := by rw [inv_smul_eq_iff, hhy]
      rw [hinv] at hfix
      exact hfix
    have hne_z : ∃ y0 : P1, y0 ≠ z := by
      cases z with
      | none => exact ⟨some 0, by simp⟩
      | some _ => exact ⟨none, by simp⟩
    obtain ⟨y0, hy0⟩ := hne_z
    have huy0 : u.1 z + 7 * u.1 y0 = 0 := by
      have h0 : ∑ y : P1, u.1 y = 0 := LinearMap.mem_ker.mp u.2
      have hsplit : ∑ y : P1, u.1 y = u.1 z + ∑ y ∈ Finset.univ.erase z, u.1 y := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hconst : ∑ y ∈ Finset.univ.erase z, u.1 y = 7 * u.1 y0 := by
        have hterm : ∀ y ∈ Finset.univ.erase z, u.1 y = u.1 y0 := fun y hy =>
          hu_const_off y y0 (Finset.ne_of_mem_erase hy) hy0
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z),
          Finset.card_univ, card_P1]
        norm_num
      rw [hsplit, hconst] at h0
      exact h0
    have hu_eq : u = (-u.1 y0) • eVec z := by
      apply Subtype.ext
      funext y
      simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, eVec]
      by_cases hy : y = z
      · subst hy; simp only [↓reduceIte]; linear_combination huy0
      · simp only [hy, ↓reduceIte]
        rw [hu_const_off y y0 hy hy0]; ring
    have huy0_ne : -u.1 y0 ≠ 0 := by
      intro h0
      have huz0 : u.1 z = 0 := by linear_combination huy0 + 7 * h0
      rw [huz] at huz0
      have hScard : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (stab_card_pos z))
      exact (mul_eq_zero.mp huz0).elim hScard hwz
    have hezW : eVec z ∈ W.toSubmodule := by
      let c : ℂ := -u.1 y0
      have hcu : u = c • eVec z := hu_eq
      have hsm : c⁻¹ • u = eVec z := by rw [hcu, inv_smul_smul₀ huy0_ne]
      rw [← hsm]
      exact W.toSubmodule.smul_mem _ huW
    have hall_e : ∀ p : P1, eVec p ∈ W.toSubmodule := by
      intro p
      by_cases hp : p = z
      · rw [hp]; exact hezW
      · obtain ⟨g, hgz, _⟩ := two_transitive z p p z (Ne.symm hp) hp
        rw [← hgz, ← stRep_eVec g z]
        exact W.apply_mem_toSubmodule g hezW
    intro v _
    rw [eVec_span v]
    exact W.toSubmodule.sum_mem fun p _ => W.toSubmodule.smul_mem _ (hall_e p)

/-! ### 3. Burnside dimension formula for `stRep` invariants -/

/-- `invariants (permRep.comp K.subtype)` is linearly equivalent to functions on `K`-orbits of `P1`. -/
noncomputable def permInvariantsEquivOrbits (K : Subgroup PGL27) :
    Representation.invariants (permRep.comp K.subtype) ≃ₗ[ℂ]
      (Quotient (MulAction.orbitRel K P1) → ℂ) where
  toFun v := Quotient.lift v.1 (by
    intro x y hxy
    obtain ⟨k, rfl⟩ := hxy
    have hv := congrArg (fun f : P1 → ℂ => f (k • y)) (v.2 k)
    change v.1 (k⁻¹ • (k • y)) = v.1 (k • y) at hv
    rw [inv_smul_smul] at hv
    exact hv.symm)
  invFun f := ⟨fun x => f ⟦x⟧, by
    intro k
    funext x
    change f ⟦k⁻¹ • x⟧ = f ⟦x⟧
    congr 1
    exact Quotient.sound ⟨k⁻¹, rfl⟩⟩
  map_add' _ _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  map_smul' _ _ := funext fun q => Quotient.inductionOn q fun _ => rfl
  left_inv v := Subtype.ext (funext fun _ => rfl)
  right_inv f := funext fun q => Quotient.inductionOn q fun _ => rfl

/-- Splitting `invariants (permRep.comp K)` into constants `ℂ` plus `invariants (stRep.comp K)`. -/
noncomputable def permInvariantsEquivProd (K : Subgroup PGL27) :
    Representation.invariants (permRep.comp K.subtype) ≃ₗ[ℂ]
      ℂ × Representation.invariants (stRep.comp K.subtype) where
  toFun v :=
    (sumLin v.1,
      ⟨⟨fun x => v.1 x - sumLin v.1 / (8 : ℂ), by
        rw [LinearMap.mem_ker]
        simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, card_P1, nsmul_eq_mul]
        ring⟩,
      by
        intro k
        apply Subtype.ext
        funext x
        have hv := congrArg (fun f : P1 → ℂ => f x) (v.2 k)
        change v.1 (k.1⁻¹ • x) - sumLin v.1 / 8 = v.1 x - sumLin v.1 / 8
        change v.1 (k.1⁻¹ • x) = v.1 x at hv
        rw [hv]⟩)
  invFun p :=
    ⟨fun x => p.2.1.1 x + p.1 / (8 : ℂ), by
      intro k
      funext x
      have hw := congrArg (fun u : V0 => u.1 x) (p.2.2 k)
      change p.2.1.1 (k.1⁻¹ • x) + p.1 / 8 = p.2.1.1 x + p.1 / 8
      change p.2.1.1 (k.1⁻¹ • x) = p.2.1.1 x at hw
      rw [hw]⟩
  map_add' u v := by
    apply Prod.ext
    · exact map_add sumLin u.1 v.1
    · apply Subtype.ext; apply Subtype.ext; funext x
      change (u.1 x + v.1 x) - sumLin (u.1 + v.1) / 8 =
        (u.1 x - sumLin u.1 / 8) + (v.1 x - sumLin v.1 / 8)
      rw [map_add]; ring
  map_smul' c v := by
    apply Prod.ext
    · exact map_smul sumLin c v.1
    · apply Subtype.ext; apply Subtype.ext; funext x
      change c * v.1 x - sumLin (c • v.1) / 8 = c * (v.1 x - sumLin v.1 / 8)
      rw [map_smul, smul_eq_mul]; ring
  left_inv v := by
    apply Subtype.ext; funext x; dsimp only; ring
  right_inv p := by
    apply Prod.ext
    · simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, card_P1, nsmul_eq_mul]
      have hp0 : ∑ x : P1, p.2.1.1 x = 0 := LinearMap.mem_ker.mp p.2.1.2
      rw [hp0, zero_add]; ring
    · apply Subtype.ext; apply Subtype.ext; funext x
      have hsum : sumLin (fun y => p.2.1.1 y + p.1 / 8) = p.1 := by
        simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, card_P1, nsmul_eq_mul]
        have hp0 : ∑ y : P1, p.2.1.1 y = 0 := LinearMap.mem_ker.mp p.2.1.2
        rw [hp0, zero_add]; ring
      dsimp only
      rw [hsum]; ring

lemma finrank_invariants_stRep_mul_card (K : Subgroup PGL27) [Fintype K] :
    (Module.finrank ℂ (Representation.invariants (stRep.comp K.subtype)) + 1) * Fintype.card K =
      ∑ k : K, fixCount k.1 := by
  classical
  have h1 : Module.finrank ℂ (Representation.invariants (permRep.comp K.subtype)) =
      Fintype.card (Quotient (MulAction.orbitRel K P1)) := by
    rw [(permInvariantsEquivOrbits K).finrank_eq, Module.finrank_pi_fintype]
    simp
  have : Module.Free ℂ (Representation.invariants (stRep.comp K.subtype)) :=
    @Module.Free.of_divisionRing ℂ _ _ (Submodule.addCommGroup _) _
  have : Module.Finite ℂ (Representation.invariants (stRep.comp K.subtype)) :=
    FiniteDimensional.finiteDimensional_submodule _
  have h2 : Module.finrank ℂ (Representation.invariants (permRep.comp K.subtype)) =
      1 + Module.finrank ℂ (Representation.invariants (stRep.comp K.subtype)) := by
    rw [(permInvariantsEquivProd K).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group K P1
  have hdim : Module.finrank ℂ (Representation.invariants (stRep.comp K.subtype)) + 1 =
      Fintype.card (Quotient (MulAction.orbitRel K P1)) := by omega
  rw [hdim, ← hburn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← card_fixedBy_eq_fixCount k.1, Fintype.card_subtype]
  congr 1

/-! ## MO280126/Maximal.lean -/

/-! ### 1. General Rota / Hall Dual Crosscut Lemma for `IncidenceAlgebra.mu` -/

open Classical in
/-- `muTop K = μ(K, ⊤)` in the subgroup lattice of a finite group `G`. -/
noncomputable def muTop {G : Type} [Group G] [Finite G] (K : Subgroup G) : ℤ :=
  letI : Fintype (Subgroup G) := Fintype.ofFinite _
  letI : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  IncidenceAlgebra.mu ℤ K ⊤

open Classical in
lemma muTop_top {G : Type} [Group G] [Finite G] : muTop (⊤ : Subgroup G) = 1 := by
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  have hzm : (IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ :
      IncidenceAlgebra ℤ (Subgroup G)) ⊤ ⊤ = (1 : IncidenceAlgebra ℤ (Subgroup G)) ⊤ ⊤ := by
    rw [IncidenceAlgebra.zeta_mul_mu]
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply] at hzm
  simp only [Finset.Icc_self, Finset.sum_singleton, IncidenceAlgebra.zeta_apply, le_refl,
    ↓reduceIte, one_mul] at hzm
  exact hzm

open Classical in
lemma sum_muTop_ge {G : Type} [Group G] [Finite G] (K : Subgroup G) (hK : K < ⊤) :
    letI : Fintype (Subgroup G) := Fintype.ofFinite _
    ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => K ≤ L), muTop L = 0 := by
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  have hzm : (IncidenceAlgebra.zeta ℤ * IncidenceAlgebra.mu ℤ :
      IncidenceAlgebra ℤ (Subgroup G)) K ⊤ = (1 : IncidenceAlgebra ℤ (Subgroup G)) K ⊤ := by
    rw [IncidenceAlgebra.zeta_mul_mu]
  rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply, if_neg (ne_of_lt hK)] at hzm
  have hIcc : Finset.Icc K (⊤ : Subgroup G) = Finset.univ.filter (fun L : Subgroup G => K ≤ L) := by
    ext L; simp
  rw [hIcc] at hzm
  rw [← hzm]
  refine Finset.sum_congr rfl fun L hL => ?_
  have hKL : K ≤ L := (Finset.mem_filter.mp hL).2
  simp [muTop, IncidenceAlgebra.zeta_apply, hKL]

open Classical in
/-- Closure operator induced by a finite family `M` of coatoms/maximals. -/
noncomputable def clMax {G : Type} [Group G] (M : Finset (Subgroup G)) (K : Subgroup G) :
    Subgroup G :=
  (M.filter (fun m => K ≤ m)).inf id

open Classical in
lemma le_clMax {G : Type} [Group G] (M : Finset (Subgroup G)) (K : Subgroup G) :
    K ≤ clMax M K := by
  unfold clMax
  refine Finset.le_inf fun m hm => (Finset.mem_filter.mp hm).2

open Classical in
lemma clMax_mono {G : Type} [Group G] (M : Finset (Subgroup G)) {K L : Subgroup G} (h : K ≤ L) :
    clMax M K ≤ clMax M L := by
  unfold clMax
  refine Finset.le_inf fun m hm => ?_
  have hm' : m ∈ M.filter (fun m => K ≤ m) :=
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, le_trans h (Finset.mem_filter.mp hm).2⟩
  exact Finset.inf_le hm'

open Classical in
/-- Rota's dual crosscut lemma: if `K < clMax M K` and `M` covers all proper subgroups above `H`,
then `μ(K, ⊤) = 0`. -/
lemma crosscut_muTop_eq_zero {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (M : Finset (Subgroup G))
    (hM_lt : ∀ m ∈ M, m < ⊤)
    (hcover : ∀ K : Subgroup G, H ≤ K → K < ⊤ → ∃ m ∈ M, K ≤ m) :
    ∀ K : Subgroup G, H ≤ K → K < clMax M K → muTop K = 0 := by
  let _ : Fintype (Subgroup G) := Fintype.ofFinite _
  suffices h : ∀ (n : ℕ) (K : Subgroup G),
      (Finset.univ.filter (fun L : Subgroup G => K < L)).card = n →
      H ≤ K → K < clMax M K → muTop K = 0 by
    exact fun K hHK hKcl => h _ K rfl hHK hKcl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K hn hHK hKcl
    have hK_lt : K < ⊤ := lt_of_lt_of_le hKcl le_top
    have hcl_lt : clMax M K < ⊤ := by
      obtain ⟨m, hmM, hKm⟩ := hcover K hHK hK_lt
      have hle : clMax M K ≤ m :=
        Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hmM, hKm⟩)
      exact lt_of_le_of_lt hle (hM_lt m hmM)
    have hsumK : ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => K ≤ L), muTop L = 0 :=
      sum_muTop_ge K hK_lt
    have hsumCl : ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => clMax M K ≤ L), muTop L = 0 :=
      sum_muTop_ge (clMax M K) hcl_lt
    have hsplit : Finset.univ.filter (fun L : Subgroup G => K ≤ L) =
        insert K (Finset.univ.filter (fun L : Subgroup G => K < L)) := by
      ext L
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, le_iff_eq_or_lt]
      tauto
    have hnotmem : K ∉ Finset.univ.filter (fun L : Subgroup G => K < L) := by simp
    rw [hsplit, Finset.sum_insert hnotmem] at hsumK
    have hsub : Finset.univ.filter (fun L : Subgroup G => clMax M K ≤ L) ⊆
        Finset.univ.filter (fun L : Subgroup G => K < L) := by
      intro L hL
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
      exact lt_of_lt_of_le hKcl hL
    have hzero_diff : ∀ L ∈ Finset.univ.filter (fun L : Subgroup G => K < L),
        L ∉ Finset.univ.filter (fun L : Subgroup G => clMax M K ≤ L) → muTop L = 0 := by
      intro L hKL hnotCl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hKL hnotCl
      have hL_lt_cl : L < clMax M L := by
        apply lt_of_le_of_ne (le_clMax M L)
        intro heq
        apply hnotCl
        rw [heq]
        exact clMax_mono M (le_of_lt hKL)
      have hcard_lt : (Finset.univ.filter (fun J : Subgroup G => L < J)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKL⟩, by simp⟩
        · intro J hJ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ ⊢
          exact lt_trans hKL hJ
      exact ih _ hcard_lt L rfl (le_trans hHK (le_of_lt hKL)) hL_lt_cl
    have heq_sums : ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => K < L), muTop L =
        ∑ L ∈ Finset.univ.filter (fun L : Subgroup G => clMax M K ≤ L), muTop L :=
      (Finset.sum_subset hsub hzero_diff).symm
    rw [heq_sums, hsumCl, add_zero] at hsumK
    exact hsumK

/-! ### 2. Reusable Sylow & Group-Theory Helpers -/

lemma card_sylow_of_mul {G : Type*} [Group G] [Finite G] {p k m : ℕ} [hp : Fact (Nat.Prime p)]
    (hcard : Nat.card G = p ^ k * m) (hcop : ¬ p ∣ m) (P : Sylow p G) :
    Nat.card P = p ^ k := by
  rw [P.card_eq_multiplicity, hcard]
  have hm0 : m ≠ 0 := by intro h; exact hcop (h ▸ dvd_zero p)
  have hp0 : p ^ k ≠ 0 := pow_ne_zero k hp.out.ne_zero
  rw [Nat.factorization_mul hp0 hm0, Finsupp.add_apply, hp.out.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hcop, add_zero]

lemma card_sylow_dvd_quot {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact (Nat.Prime p)]
    (P : Sylow p G) : Nat.card (Sylow p G) ∣ Nat.card G / Nat.card P := by
  classical
  let S : Subgroup G := MulAction.stabilizer G P
  have hnorm_card : Nat.card ↥S * S.index = Nat.card G := Subgroup.card_mul_index S
  have hP_le : (P : Subgroup G) ≤ S := by
    intro g hgP
    change g • P = P
    apply Sylow.ext
    ext y
    change y ∈ Subgroup.map (MulAut.conj g).toMonoidHom (P : Subgroup G) ↔ y ∈ (P : Subgroup G)
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact P.mul_mem (P.mul_mem hgP hx) (P.inv_mem hgP)
    · intro hy
      refine ⟨g⁻¹ * y * g, P.mul_mem (P.mul_mem (P.inv_mem hgP) hy) hgP, ?_⟩
      change g * (g⁻¹ * y * g) * g⁻¹ = y
      group
  have hP_dvd : Nat.card P ∣ Nat.card ↥S := Subgroup.card_dvd_of_le hP_le
  have hcard_sylow : Nat.card (Sylow p G) = S.index := by
    rw [Subgroup.index_eq_card]
    have horb : MulAction.orbit G P = Set.univ := by
      ext Q; simp only [Set.mem_univ, iff_true]; exact MulAction.exists_smul_eq G P Q
    have heq1 : Nat.card (Sylow p G) = Nat.card (MulAction.orbit G P) := by
      rw [horb]; exact (Nat.card_congr (Equiv.Set.univ _)).symm
    rw [heq1]
    exact Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G P)
  rw [hcard_sylow]
  obtain ⟨q, hq⟩ := hP_dvd
  rw [hq] at hnorm_card
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hdiv : Nat.card G / Nat.card P = q * S.index := by
    rw [← hnorm_card, mul_assoc, Nat.mul_div_cancel_left _ hPpos]
  rw [hdiv]
  exact dvd_mul_left _ _

lemma card_prime_order_ge {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {p : ℕ} [hp : Fact (Nat.Prime p)]
    (hPcard : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (Sylow p G) * (p - 1) ≤
      (Finset.univ.filter (fun g : G => g ^ p = 1 ∧ g ≠ 1)).card := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Sylow p G)) : Set (Sylow p G))
      (fun P => Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G) ∧ g ≠ 1)) := by
    intro P _ Q _ hPQ
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro g hgP hgQ
    obtain ⟨hgP1, hgne⟩ := (Finset.mem_filter.mp hgP).2
    obtain ⟨hgQ1, _⟩ := (Finset.mem_filter.mp hgQ).2
    have hord : orderOf g = p := by
      have hdvd : orderOf g ∣ p := by
        have heq : orderOf g = orderOf (⟨g, hgP1⟩ : (P : Subgroup G)) :=
          Subgroup.orderOf_coe (⟨g, hgP1⟩ : (P : Subgroup G))
        have hdvd1 : orderOf (⟨g, hgP1⟩ : (P : Subgroup G)) ∣ Nat.card (P : Subgroup G) := by
          rw [Nat.card_eq_fintype_card]; exact orderOf_dvd_card
        rw [hPcard P] at hdvd1
        rwa [← heq] at hdvd1
      exact ((hp.out.dvd_iff_eq (by simpa [orderOf_eq_one_iff] using hgne)).mp hdvd).symm
    have hZP : Subgroup.zpowers g = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgP1)
        (by rw [Nat.card_zpowers, hord, hPcard P])
    have hZQ : Subgroup.zpowers g = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hgQ1)
        (by rw [Nat.card_zpowers, hord, hPcard Q])
    exact hPQ (Sylow.ext (hZP.symm.trans hZQ))
  have hsub : (Finset.univ.biUnion fun P : Sylow p G =>
      Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G) ∧ g ≠ 1)) ⊆
      Finset.univ.filter (fun g : G => g ^ p = 1 ∧ g ≠ 1) := by
    intro g hg
    obtain ⟨P, _, hgP⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨hgP1, hgne⟩ := (Finset.mem_filter.mp hgP).2
    have hPf : Fintype.card P = p := by rw [← Nat.card_eq_fintype_card, hPcard P]
    have hgp : g ^ p = 1 := by
      have h1 := pow_card_eq_one (x := (⟨g, hgP1⟩ : (P : Subgroup G)))
      rw [hPf] at h1
      exact congrArg Subtype.val h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp, hgne⟩
  have hcb : (Finset.univ.biUnion fun P : Sylow p G =>
      Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G) ∧ g ≠ 1)).card =
      Nat.card (Sylow p G) * (p - 1) := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ P : Sylow p G,
        (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G) ∧ g ≠ 1)).card = p - 1 := by
      intro P
      have hPf : Fintype.card P = p := by rw [← Nat.card_eq_fintype_card, hPcard P]
      have heq : Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G) ∧ g ≠ 1) =
          (Finset.univ.filter (fun g : G => g ∈ (P : Subgroup G))).erase 1 := by
        ext g; simp [and_comm]
      rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.one_mem⟩),
        ← Fintype.card_subtype, hPf]
    rw [Finset.sum_congr rfl (fun P _ => hterm P), Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul]
  exact hcb ▸ Finset.card_le_card hsub

def permCongrMul {α β : Type*} (e : α ≃ β) : Equiv.Perm α ≃* Equiv.Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := Equiv.ext fun b => by simp [Equiv.permCongr_apply]

/-! ### 3. The 10 Maximal Subgroups of `PGL(2, 7)` Containing `PGL27.HSub` -/

/-- Setwise stabilizer of an unordered pair `{x, y} ⊆ P1`. -/
def pairStab (x y : P1) : Subgroup PGL27 where
  carrier := {g | (g • x = x ∧ g • y = y) ∨ (g • x = y ∧ g • y = x)}
  one_mem' := Or.inl ⟨one_smul _ _, one_smul _ _⟩
  mul_mem' := by
    rintro a b (⟨hbx, hby⟩ | ⟨hbx, hby⟩) (⟨hax, hay⟩ | ⟨hax, hay⟩)
    · exact Or.inl ⟨by rw [mul_smul, hax, hbx], by rw [mul_smul, hay, hby]⟩
    · exact Or.inr ⟨by rw [mul_smul, hax, hby], by rw [mul_smul, hay, hbx]⟩
    · exact Or.inr ⟨by rw [mul_smul, hax, hbx], by rw [mul_smul, hay, hby]⟩
    · exact Or.inl ⟨by rw [mul_smul, hax, hby], by rw [mul_smul, hay, hbx]⟩
  inv_mem' := by
    rintro a (⟨hax, hay⟩ | ⟨hax, hay⟩)
    · exact Or.inl ⟨by rw [inv_smul_eq_iff, hax], by rw [inv_smul_eq_iff, hay]⟩
    · exact Or.inr ⟨by rw [inv_smul_eq_iff, hay], by rw [inv_smul_eq_iff, hax]⟩

/-- Centralizer of an element `z : PGL27`. -/
def centSub (z : PGL27) : Subgroup PGL27 where
  carrier := {g | g * z = z * g}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    show (a * b) * z = z * (a * b)
    calc (a * b) * z = a * (b * z) := mul_assoc _ _ _
      _ = a * (z * b) := by rw [hb]
      _ = (a * z) * b := (mul_assoc _ _ _).symm
      _ = (z * a) * b := by rw [ha]
      _ = z * (a * b) := mul_assoc _ _ _
  inv_mem' := by
    intro a ha
    show a⁻¹ * z = z * a⁻¹
    calc a⁻¹ * z = a⁻¹ * (z * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * z) * a⁻¹ := by rw [← ha]
      _ = z * a⁻¹ := by group

def z0 : PGL27 := sElem
def z1 : PGL27 := ⟨3, 1, 1, 4, by decide, Or.inr rfl⟩
def z2 : PGL27 := ⟨2, 1, 1, 5, by decide, Or.inr rfl⟩
def z3 : PGL27 := ⟨5, 1, 1, 2, by decide, Or.inr rfl⟩
def z4 : PGL27 := ⟨4, 1, 1, 3, by decide, Or.inr rfl⟩

/-- The 10 maximal subgroups of `PGL(2, 7)` containing `PGL27.HSub`. -/
def maxSub : Fin 10 → Subgroup PGL27
  | 0 => PSL
  | 1 => pairStab (some 0) none
  | 2 => pairStab (some 1) (some 6)
  | 3 => pairStab (some 2) (some 3)
  | 4 => pairStab (some 4) (some 5)
  | 5 => centSub z0
  | 6 => centSub z1
  | 7 => centSub z2
  | 8 => centSub z3
  | 9 => centSub z4

def memPairB (x y : P1) (g : PGL27) : Bool :=
  (act g x == x && act g y == y) || (act g x == y && act g y == x)

def memMax (k : Fin 10) (g : PGL27) : Bool :=
  match k with
  | 0 => isPSL g
  | 1 => memPairB (some 0) none g
  | 2 => memPairB (some 1) (some 6) g
  | 3 => memPairB (some 2) (some 3) g
  | 4 => memPairB (some 4) (some 5) g
  | 5 => g * z0 == z0 * g
  | 6 => g * z1 == z1 * g
  | 7 => g * z2 == z2 * g
  | 8 => g * z3 == z3 * g
  | 9 => g * z4 == z4 * g

lemma mem_pairStab_iff (x y : P1) (g : PGL27) :
    g ∈ pairStab x y ↔ memPairB x y g = true := by
  simp [pairStab, memPairB, HSMul.hSMul, SMul.smul, toPermHom, toPerm]

lemma mem_maxSub_iff (k : Fin 10) (g : PGL27) :
    g ∈ maxSub k ↔ memMax k g = true := by
  fin_cases k
  · exact mem_PSL_iff g
  · exact mem_pairStab_iff (some 0) none g
  · exact mem_pairStab_iff (some 1) (some 6) g
  · exact mem_pairStab_iff (some 2) (some 3) g
  · exact mem_pairStab_iff (some 4) (some 5) g
  · simp [maxSub, centSub, memMax]
  · simp [maxSub, centSub, memMax]
  · simp [maxSub, centSub, memMax]
  · simp [maxSub, centSub, memMax]
  · simp [maxSub, centSub, memMax]

instance (k : Fin 10) (g : PGL27) : Decidable (g ∈ maxSub k) :=
  decidable_of_iff (memMax k g = true) (mem_maxSub_iff k g).symm

lemma HSub_le_maxSub (k : Fin 10) : PGL27.HSub ≤ maxSub k := by
  rw [HSub_le_iff, mem_maxSub_iff]
  revert k; decide

lemma maxSub_lt_top (k : Fin 10) : maxSub k < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  intro h
  have h1 : ∀ g : PGL27, memMax k g = true := fun g =>
    (mem_maxSub_iff k g).mp (h ▸ Subgroup.mem_top g)
  have h2 : allPGL (fun g => memMax k g) = true := (allPGL_iff _).mpr h1
  have h3 : (∀ k : Fin 10, allPGL (fun g => memMax k g) = false) := by decide
  rw [h3 k] at h2
  exact Bool.false_ne_true h2

/-! ### 4. Fast Finite Helpers for the Sylow-2, Sylow-3, and `S_4` Cases -/

lemma inv_cent_s_eq_z : ∀ z : PGL27, z ∈ PSL → z ≠ 1 → z * z = 1 →
    z * sElem = sElem * z → z = z0 ∨ z = z1 ∨ z = z2 ∨ z = z3 ∨ z = z4 := by
  have hall : allPGL (fun z =>
      !(isPSL z && isInvTr z && (z * sElem == sElem * z)) ||
      (z == z0 || z == z1 || z == z2 || z == z3 || z == z4)) = true := by decide
  intro z hz1 hz2 hz3 hzs
  have hz := (allPGL_iff _).mp hall z
  have hcond : (isPSL z && isInvTr z && (z * sElem == sElem * z)) = true := by
    simp [(mem_PSL_iff z).mp hz1, (isInvTr_iff z).mpr ⟨hz2, hz3⟩, hzs]
  simp only [hcond, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hz
  tauto

lemma ord3_norm_by_s_le_D12 : ∀ x : PGL27, x ^ 3 = 1 → x ≠ 1 →
    (sElem * x = x * sElem ∨ sElem * x = x * x * sElem) →
    ∃ k : Fin 10, ∀ g : PGL27,
      (g * x = x * g ∨ g * x = x * x * g) → g ∈ maxSub k := by
  have hall : allPGL (fun x =>
      !(isOrd3Tr x && ((sElem * x == x * sElem) || (sElem * x == x * x * sElem))) ||
      (allPGL (fun g => !((g * x == x * g) || (g * x == x * x * g)) || memMax 1 g) ||
       allPGL (fun g => !((g * x == x * g) || (g * x == x * x * g)) || memMax 2 g) ||
       allPGL (fun g => !((g * x == x * g) || (g * x == x * x * g)) || memMax 3 g) ||
       allPGL (fun g => !((g * x == x * g) || (g * x == x * x * g)) || memMax 4 g))) = true := by
    decide
  intro x hx3 hx1 hsx
  have hx := (allPGL_iff _).mp hall x
  have hcond : (isOrd3Tr x && ((sElem * x == x * sElem) || (sElem * x == x * x * sElem))) = true := by
    rw [Bool.and_eq_true, Bool.or_eq_true]
    exact ⟨(isOrd3Tr_iff x).mpr ⟨hx1, hx3⟩, hsx.imp (by simp) (by simp)⟩
  simp only [hcond, Bool.not_true, Bool.false_or, Bool.or_eq_true] at hx
  rcases hx with ((h1 | h2) | h3) | h4
  · refine ⟨1, fun g hg => (mem_maxSub_iff 1 g).mpr ?_⟩
    have := (allPGL_iff _).mp h1 g
    rcases hg with h | h <;> simpa [h] using this
  · refine ⟨2, fun g hg => (mem_maxSub_iff 2 g).mpr ?_⟩
    have := (allPGL_iff _).mp h2 g
    rcases hg with h | h <;> simpa [h] using this
  · refine ⟨3, fun g hg => (mem_maxSub_iff 3 g).mpr ?_⟩
    have := (allPGL_iff _).mp h3 g
    rcases hg with h | h <;> simpa [h] using this
  · refine ⟨4, fun g hg => (mem_maxSub_iff 4 g).mpr ?_⟩
    have := (allPGL_iff _).mp h4 g
    rcases hg with h | h <;> simpa [h] using this

/-- Elementary facts about `S_4 = Equiv.Perm (Fin 4)` via its squares (`A_4`). -/
def s4Squares : Finset (Equiv.Perm (Fin 4)) :=
  Finset.univ.image (fun σ : Equiv.Perm (Fin 4) => σ * σ)

lemma card_s4Squares : s4Squares.card = 12 := by decide

lemma s4_exists_ord4_not_square :
    ∃ c : Equiv.Perm (Fin 4), c ^ 4 = 1 ∧ c ^ 2 ≠ 1 ∧ c ∉ s4Squares := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, by decide, by decide, by decide⟩

lemma card_s4Squares_sq : (s4Squares.image (fun σ => σ * σ)).card = 9 := by decide

/-! ### 5. Algebraic Classification of Proper Subgroups of `PGL(2, 7)` Containing `PGL27.HSub` -/

lemma card_inter_PSL_mul_two {K : Subgroup PGL27} (hnotPSL : ¬ K ≤ PSL) :
    2 * Nat.card ↥(K ⊓ PSL) = Nat.card ↥K := by
  let φ : K →* ℤˣ := detSign.comp K.subtype
  have hrange : φ.range = ⊤ := by
    rw [eq_top_iff]
    intro u _
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact φ.range.one_mem
    · rw [SetLike.not_le_iff_exists] at hnotPSL
      obtain ⟨g, hgK, hgPSL⟩ := hnotPSL
      refine ⟨⟨g, hgK⟩, ?_⟩
      change detSign g = -1
      unfold detSign
      have hf : isPSL g = false := Bool.eq_false_iff.mpr (fun h => hgPSL ((mem_PSL_iff g).mpr h))
      simp [hf]
  have hcard_ker : Nat.card ↥φ.ker = Nat.card ↥(K ⊓ PSL) := by
    refine Nat.card_congr
      ⟨fun x => ⟨x.1.1, x.1.2, x.2⟩,
       fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
       fun _ => rfl, fun _ => rfl⟩
  have hcard_range : Nat.card ↥φ.range = 2 := by
    rw [hrange, Subgroup.card_top]
    simp [Nat.card_eq_fintype_card]
  have hlag := Subgroup.card_mul_index φ.ker
  have hidx : φ.ker.index = Nat.card ↥φ.range := by
    rw [Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
  rw [hidx, hcard_ker, hcard_range, mul_comm] at hlag
  exact hlag

set_option maxHeartbeats 600000 in
/-- No subgroup `L ≤ PSL` containing `sElem` and an order-7 element `x` can have order 56. -/
lemma not_card_56_in_PSL {L : Subgroup PGL27} (hsL : sElem ∈ L) {x : PGL27} (hxL : x ∈ L)
    (hx7 : x ^ 7 = 1) (hx1 : x ≠ 1) (hLPSL : L ≤ PSL) (hL56 : Nat.card ↥L = 56) : False := by
  classical
  have hL56f : Fintype.card L = 56 := by rwa [← Nat.card_eq_fintype_card]
  have hP7_card : ∀ P : Sylow 7 L, Nat.card P = 7 := fun P =>
    card_sylow_of_mul (p := 7) (k := 1) (m := 8) (by rw [hL56]; norm_num) (by decide) P
  obtain ⟨P0⟩ : Nonempty (Sylow 7 L) := inferInstance
  have hn7_mod : Nat.card (Sylow 7 L) ≡ 1 [MOD 7] := card_sylow_modEq_one 7 L
  have hn7_dvd : Nat.card (Sylow 7 L) ∣ 8 := by
    have h := card_sylow_dvd_quot P0
    rw [hL56, hP7_card P0] at h
    exact h
  have hn7_18 : Nat.card (Sylow 7 L) = 1 ∨ Nat.card (Sylow 7 L) = 8 := by
    have hpos : 0 < Nat.card (Sylow 7 L) := Nat.card_pos
    have hle : Nat.card (Sylow 7 L) ≤ 8 := Nat.le_of_dvd (by omega) hn7_dvd
    have hm : Nat.card (Sylow 7 L) % 7 = 1 := hn7_mod
    omega
  have hfix1 : (Finset.univ.filter (fun p : P1 => x • p = p)).card = 1 := ord7_unique_fix x hx7 hx1
  obtain ⟨p0, hp0_eq⟩ := Finset.card_eq_one.mp hfix1
  have hp0_fix : x • p0 = p0 := by
    have hmem : p0 ∈ Finset.univ.filter (fun p : P1 => x • p = p) := by rw [hp0_eq]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hfix_only : ∀ q : P1, x • q = q → q = p0 := fun q hq =>
    Finset.mem_singleton.mp (hp0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  have hord_x : orderOf x = 7 := by
    have hdvd : orderOf x ∣ 7 := orderOf_dvd_of_pow_eq_one hx7
    exact ((Nat.Prime.dvd_iff_eq (by decide) (by simpa [orderOf_eq_one_iff] using hx1)).mp hdvd).symm
  let sL : L := ⟨sElem, hsL⟩
  let xL : L := ⟨x, hxL⟩
  rcases hn7_18 with hn1 | hn8
  · have : Subsingleton (Sylow 7 L) := (Nat.card_eq_one_iff_unique.mp hn1).1
    let Xsub : Subgroup L := Subgroup.zpowers xL
    have hXcard : Nat.card Xsub = 7 := by rw [Nat.card_zpowers, ← Subgroup.orderOf_coe xL, hord_x]
    have hXp : IsPGroup 7 Xsub := IsPGroup.of_card (n := 1) (by rw [hXcard, pow_one])
    obtain ⟨P1, hXP1⟩ := hXp.exists_le_sylow
    rw [Subsingleton.elim P1 P0] at hXP1
    have hXeqP0 : Xsub = (P0 : Subgroup L) :=
      Subgroup.eq_of_le_of_card_ge hXP1 (by rw [hXcard, hP7_card P0])
    have hconj_eq : sL • P0 = P0 := Subsingleton.elim _ _
    have hmem_conj : sL * xL * sL⁻¹ ∈ (P0 : Subgroup L) := by
      rw [← hconj_eq]
      change sL * xL * sL⁻¹ ∈ Subgroup.map (MulAut.conj sL).toMonoidHom (P0 : Subgroup L)
      exact ⟨xL, hXP1 (Subgroup.mem_zpowers xL), rfl⟩
    rw [← hXeqP0] at hmem_conj
    obtain ⟨k, hk⟩ := hmem_conj
    have hfix_zpow : ∀ m : ℤ, (x ^ m) • p0 = p0 := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ n ihn => rw [zpow_add_one, mul_smul, hp0_fix, ihn]
      | pred n ihn =>
        have hxinv : x⁻¹ • p0 = p0 := by rw [inv_smul_eq_iff, hp0_fix]
        rw [zpow_sub_one, mul_smul, hxinv, ihn]
    have hfix_s : (sElem * x * sElem⁻¹) • p0 = p0 := by
      have hval : sElem * x * sElem⁻¹ = x ^ k := by
        have := congrArg Subtype.val hk.symm
        simpa [xL, sL] using this
      rw [hval]
      exact hfix_zpow k
    have hx_fixes_sp0 : x • (sElem⁻¹ • p0) = sElem⁻¹ • p0 := by
      have := congrArg (fun p => sElem⁻¹ • p) hfix_s
      simp only [mul_smul, inv_smul_smul] at this
      exact this
    have hs_eq : sElem⁻¹ • p0 = p0 := hfix_only _ hx_fixes_sp0
    exact sElem_no_fixed p0 (inv_smul_eq_iff.mp hs_eq).symm
  · let ord7Set : Finset L := Finset.univ.filter (fun g : L => g ^ 7 = 1 ∧ g ≠ 1)
    have h48 : 48 ≤ ord7Set.card := by
      have h := card_prime_order_ge hP7_card
      rw [hn8] at h; exact h
    obtain ⟨Q⟩ : Nonempty (Sylow 2 L) := inferInstance
    have hQcard_nat : Nat.card Q = 8 :=
      card_sylow_of_mul (p := 2) (k := 3) (m := 7) (by rw [hL56]; norm_num) (by decide) Q
    have hQcard : Fintype.card Q = 8 := by rwa [← Nat.card_eq_fintype_card]
    let Qfin : Finset L := Finset.univ.filter (fun g : L => g ∈ (Q : Subgroup L))
    have hQfin_card : Qfin.card = 8 := by rw [← Fintype.card_subtype, hQcard]
    have hQ_disj : Disjoint Qfin ord7Set := by
      rw [Finset.disjoint_left]
      intro g hgQ hg7
      have hgQ' := (Finset.mem_filter.mp hgQ).2
      obtain ⟨hg7', hgne⟩ := (Finset.mem_filter.mp hg7).2
      have hg8 : g ^ 8 = 1 := by
        let gQ : (Q : Subgroup L) := ⟨g, hgQ'⟩
        have hdvd : orderOf gQ ∣ Fintype.card (Q : Subgroup L) := orderOf_dvd_card
        rw [hQcard] at hdvd
        obtain ⟨m, hm⟩ := hdvd
        have h1 : gQ ^ 8 = 1 := by
          rw [hm, pow_mul, pow_orderOf_eq_one, one_pow]
        simpa [gQ] using congrArg Subtype.val h1
      have hg1 : g = 1 := by
        have h78 : g ^ 7 * g = g ^ 8 := (pow_succ g 7).symm
        rw [hg7', one_mul] at h78
        exact h78.trans hg8
      exact hgne hg1
    have hQ_union : Qfin ∪ ord7Set = Finset.univ :=
      Finset.eq_univ_of_card _ (by
        have hle : (Qfin ∪ ord7Set).card ≤ Fintype.card L := Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hQ_disj, hQfin_card] at hle ⊢
        omega)
    have hmemQ_iff : ∀ g : L, g ∈ (Q : Subgroup L) ↔ ¬ (g ^ 7 = 1 ∧ g ≠ 1) := by
      intro g
      constructor
      · intro hgQ h7g
        exact Finset.disjoint_left.mp hQ_disj
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgQ⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h7g⟩)
      · intro hnot7
        have hmem : g ∈ Qfin ∪ ord7Set := hQ_union.symm ▸ Finset.mem_univ g
        rcases Finset.mem_union.mp hmem with hQ | h7
        · exact (Finset.mem_filter.mp hQ).2
        · exact absurd (Finset.mem_filter.mp h7).2 hnot7
    have hsQ : sL ∈ (Q : Subgroup L) := by
      rw [hmemQ_iff]
      rintro ⟨hs7, _⟩
      have hs2 : sL ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, pow2_eq, sElem_sq]; rfl)
      have hs6 : sL ^ 6 = 1 := by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, hs2, one_pow]
      have hs1 : sL = 1 := by
        have : sL ^ 6 * sL = 1 := by rw [← pow_succ, hs7]
        simpa [hs6] using this
      exact sElem_ne_one (congrArg Subtype.val hs1)
    have hconjQ : ∀ k : ℕ, xL ^ k * sL * (xL ^ k)⁻¹ ∈ (Q : Subgroup L) := by
      intro k
      rw [hmemQ_iff]
      rintro ⟨h7c, _⟩
      have hs7 : sL ^ 7 = 1 := by
        have hconj : ∀ m : ℕ, (xL ^ k * sL * (xL ^ k)⁻¹) ^ m = xL ^ k * sL ^ m * (xL ^ k)⁻¹ := by
          intro m; induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ, ihm, pow_succ]; group
        have h1 : xL ^ k * sL ^ 7 * (xL ^ k)⁻¹ = 1 := by rw [← hconj 7, h7c]
        calc sL ^ 7 = (xL ^ k)⁻¹ * (xL ^ k * sL ^ 7 * (xL ^ k)⁻¹) * xL ^ k := by group
          _ = 1 := by rw [h1]; group
      exact (hmemQ_iff sL).mp hsQ ⟨hs7, fun h => sElem_ne_one (congrArg Subtype.val h)⟩
    let orbS : Finset L := (Finset.range 7).image (fun k => xL ^ k * sL * (xL ^ k)⁻¹)
    have hinj_lt : ∀ i j : ℕ, i < j → j < 7 →
        xL ^ i * sL * (xL ^ i)⁻¹ ≠ xL ^ j * sL * (xL ^ j)⁻¹ := by
      intro i j hij hj7 heq
      have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
      have hlt : j - i < 7 := by omega
      have hcomm_d : (xL ^ (j - i)) * sL = sL * (xL ^ (j - i)) := by
        have h2 : xL ^ j = xL ^ i * xL ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hij)]
        have h1 : xL ^ (j - i) * sL * (xL ^ (j - i))⁻¹ = sL := by
          rw [h2, mul_inv_rev] at heq
          calc xL ^ (j - i) * sL * (xL ^ (j - i))⁻¹
              = (xL ^ i)⁻¹ * (xL ^ i * xL ^ (j - i) * sL * ((xL ^ (j - i))⁻¹ * (xL ^ i)⁻¹)) * xL ^ i := by group
            _ = (xL ^ i)⁻¹ * (xL ^ i * sL * (xL ^ i)⁻¹) * xL ^ i := by rw [← heq]
            _ = sL := by group
        calc xL ^ (j - i) * sL = (xL ^ (j - i) * sL * (xL ^ (j - i))⁻¹) * xL ^ (j - i) := by group
          _ = sL * xL ^ (j - i) := by rw [h1]
      have hxdi_ne : x ^ (j - i) ≠ 1 := by
        intro h0
        have hdvd := orderOf_dvd_of_pow_eq_one h0
        rw [hord_x] at hdvd
        exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
      have hxdi7 : (x ^ (j - i)) ^ 7 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hx7, one_pow]
      have hcomm_val : sElem * x ^ (j - i) = x ^ (j - i) * sElem :=
        (congrArg Subtype.val hcomm_d).symm
      have hs7_val : sElem ^ 7 = 1 := cent_ord7_pow7 (x ^ (j - i)) hxdi7 hxdi_ne sElem hcomm_val
      have hs6 : sElem ^ 6 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, pow2_eq, sElem_sq, one_pow]
      have hs1 : sElem = 1 := by
        have : sElem ^ 6 * sElem = 1 := by rw [← pow_succ, hs7_val]
        simpa [hs6] using this
      exact sElem_ne_one hs1
    have hinj_orbS : Set.InjOn (fun k => xL ^ k * sL * (xL ^ k)⁻¹) (Finset.range 7 : Set ℕ) := by
      intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_range] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd heq (hinj_lt i j hlt hj)
      · rfl
      · exact absurd heq.symm (hinj_lt j i hgt hi)
    have horbS_sub : orbS ⊆ Qfin.erase 1 := by
      intro q hq
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hconjQ k⟩⟩
      intro h1
      have hs1 : sL = 1 := by
        calc sL = (xL ^ k)⁻¹ * (xL ^ k * sL * (xL ^ k)⁻¹) * xL ^ k := by group
          _ = 1 := by rw [h1]; group
      exact sElem_ne_one (congrArg Subtype.val hs1)
    have horbS_eq : orbS = Qfin.erase 1 := by
      apply Finset.eq_of_subset_of_card_le horbS_sub
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Q.one_mem⟩),
        hQfin_card, Finset.card_image_of_injOn hinj_orbS, Finset.card_range]
    have hQ_sq : ∀ q : L, q ∈ (Q : Subgroup L) → q * q = 1 := by
      intro q hq
      by_cases hq1 : q = 1
      · rw [hq1, mul_one]
      · have hq_mem : q ∈ orbS := by
          rw [horbS_eq]
          exact Finset.mem_erase.mpr ⟨hq1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩⟩
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq_mem
        have hs2 : sL * sL = 1 := Subtype.ext sElem_sq
        calc (xL ^ k * sL * (xL ^ k)⁻¹) * (xL ^ k * sL * (xL ^ k)⁻¹)
            = xL ^ k * (sL * sL) * (xL ^ k)⁻¹ := by group
          _ = 1 := by rw [hs2]; group
    have hQ_inj : Qfin.image Subtype.val ⊆
        Finset.univ.filter (fun g : PGL27 => g ∈ PSL ∧ g * sElem = sElem * g ∧ g * g = 1) := by
      intro g hg
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hg
      have hqQ : q ∈ (Q : Subgroup L) := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLPSL q.2, ?_, congrArg Subtype.val (hQ_sq q hqQ)⟩
      have hqs2 : (q * sL) * (q * sL) = 1 := hQ_sq (q * sL) (Q.mul_mem hqQ hsQ)
      have hq2 : q * q = 1 := hQ_sq q hqQ
      have hs2 : sL * sL = 1 := Subtype.ext sElem_sq
      have hinv : q * sL = (q * sL)⁻¹ :=
        mul_right_cancel (b := q * sL) (by rw [hqs2, inv_mul_cancel])
      have hqinv : q⁻¹ = q := mul_right_cancel (b := q) (by rw [inv_mul_cancel, hq2])
      have hsinv : sL⁻¹ = sL := mul_right_cancel (b := sL) (by rw [inv_mul_cancel, hs2])
      have hcomm : q * sL = sL * q := by rw [hinv, mul_inv_rev, hsinv, hqinv]
      exact congrArg Subtype.val hcomm
    have h8le6 : 8 ≤ 6 := by
      rw [← card_cent_PSL_inv_s]
      calc 8 = Qfin.card := hQfin_card.symm
        _ = (Qfin.image Subtype.val).card :=
            (Finset.card_image_of_injective Qfin Subtype.val_injective).symm
        _ ≤ _ := Finset.card_le_card hQ_inj
    omega

lemma not_seven_dvd_card {K : Subgroup PGL27} (hHK : PGL27.HSub ≤ K) (hKlt : K < ⊤)
    (hnotPSL : ¬ K ≤ PSL) : ¬ (7 ∣ Nat.card ↥K) := by
  classical
  intro h7
  have h7f : 7 ∣ Fintype.card K := by simpa [Nat.card_eq_fintype_card] using h7
  obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 7 h7f
  have hx7 : x.1 ^ 7 = 1 := by
    have h := pow_orderOf_eq_one x; rw [hx_ord] at h; exact congrArg Subtype.val h
  have hx1 : x.1 ≠ 1 := by
    intro h; have : x = 1 := Subtype.ext h; rw [this, orderOf_one] at hx_ord; omega
  have hxPSL : x.1 ∈ PSL := by
    change detSign x.1 = 1
    have h7s : (detSign x.1) ^ 7 = 1 := by rw [← map_pow, hx7, map_one]
    rcases Int.units_eq_one_or (detSign x.1) with h | h
    · exact h
    · rw [h] at h7s; exact absurd h7s (by decide)
  let L : Subgroup PGL27 := Subgroup.closure {sElem, x.1}
  have hsL : sElem ∈ L := Subgroup.subset_closure (by simp)
  have hxL : x.1 ∈ L := Subgroup.subset_closure (by simp)
  have hLK : L ≤ K := by
    rw [Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact (HSub_le_iff K).mp hHK
    · exact x.2
  have hLPSL : L ≤ PSL := by
    rw [Subgroup.closure_le]; rintro g (rfl | rfl)
    · exact sElem_mem_PSL
    · exact hxPSL
  have hfix1 : (Finset.univ.filter (fun p : P1 => x.1 • p = p)).card = 1 :=
    ord7_unique_fix x.1 hx7 hx1
  obtain ⟨p0, hp0_eq⟩ := Finset.card_eq_one.mp hfix1
  have hp0_fix : x.1 • p0 = p0 := by
    have hmem : p0 ∈ Finset.univ.filter (fun p : P1 => x.1 • p = p) := by rw [hp0_eq]; simp
    exact (Finset.mem_filter.mp hmem).2
  have hfix_only : ∀ q : P1, x.1 • q = q → q = p0 := fun q hq =>
    Finset.mem_singleton.mp (hp0_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩)
  have htrans : ∀ q : P1, ∃ g : L, g • p0 = q := by
    have horb7 : ∀ q : P1, q ≠ p0 → ∀ r : P1, r ≠ p0 → ∃ k : ℕ, (x.1 ^ k) • q = r := by
      intro q hq
      let img : Finset P1 := (Finset.range 7).image (fun k => (x.1 ^ k) • q)
      have hinj_lt : ∀ i j : ℕ, i < j → j < 7 → (x.1 ^ i) • q ≠ (x.1 ^ j) • q := by
        intro i j hij hj7 heq
        have hpos : 0 < j - i := Nat.sub_pos_of_lt hij
        have hlt : j - i < 7 := by omega
        have hfix_d : (x.1 ^ (j - i)) • q = q := by
          have h1 : (x.1 ^ i) • ((x.1 ^ (j - i)) • q) = (x.1 ^ i) • q := by
            rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' (le_of_lt hij), ← heq]
          exact MulAction.injective (x.1 ^ i) h1
        -- Pick inverse `u` of `j - i` mod 7 cleanly by finite case split `1..6`
        have hex_u : ∃ u v : ℕ, (j - i) * u = 7 * v + 1 := by
          have hd : j - i = 1 ∨ j - i = 2 ∨ j - i = 3 ∨ j - i = 4 ∨ j - i = 5 ∨ j - i = 6 := by omega
          rcases hd with h | h | h | h | h | h <;> rw [h]
          · exact ⟨1, 0, rfl⟩
          · exact ⟨4, 1, rfl⟩
          · exact ⟨5, 2, rfl⟩
          · exact ⟨2, 1, rfl⟩
          · exact ⟨3, 2, rfl⟩
          · exact ⟨6, 5, rfl⟩
        obtain ⟨u, v, huv⟩ := hex_u
        have hpow : ∀ n : ℕ, (x.1 ^ ((j - i) * n)) • q = q := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [mul_add, mul_one, pow_add, mul_smul, hfix_d, ihn]
        have hfix_x : x.1 • q = q := by
          have h1 := hpow u
          rw [huv, pow_add, pow_mul, hx7, one_pow, one_mul, pow_one] at h1
          exact h1
        exact hq (hfix_only q hfix_x)
      have hinj : Set.InjOn (fun k => (x.1 ^ k) • q) (Finset.range 7 : Set ℕ) := by
        intro i hi j hj heq
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact absurd heq (hinj_lt i j hlt hj)
        · rfl
        · exact absurd heq.symm (hinj_lt j i hgt hi)
      have hsub_img : img ⊆ Finset.univ.erase p0 := by
        intro r hr
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hfix_all : ∀ n : ℕ, (x.1 ^ n) • p0 = p0 := by
          intro n; induction n with
          | zero => simp
          | succ n ihn => rw [pow_succ', mul_smul, ihn, hp0_fix]
        exact hq (MulAction.injective (x.1 ^ k) (heq.trans (hfix_all k).symm))
      have hcard_erase : (Finset.univ.erase p0 : Finset P1).card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ]
        decide
      have heq_img : img = Finset.univ.erase p0 :=
        Finset.eq_of_subset_of_card_le hsub_img
          (by rw [hcard_erase, Finset.card_image_of_injOn hinj, Finset.card_range])
      intro r hr
      have hr_mem : r ∈ img := by rw [heq_img]; exact Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr_mem
      exact ⟨k, hk⟩
    intro q
    by_cases hq : q = p0
    · exact ⟨1, by rw [one_smul, hq]⟩
    · obtain ⟨k, hk⟩ := horb7 (sElem • p0) (sElem_no_fixed p0) q hq
      refine ⟨⟨x.1 ^ k * sElem, L.mul_mem (L.pow_mem hxL k) hsL⟩, ?_⟩
      change (x.1 ^ k * sElem) • p0 = q
      rw [mul_smul, hk]
  have h8_dvd_L : 8 ∣ Fintype.card L := by
    have horb_univ : MulAction.orbit L p0 = Set.univ := by
      ext q; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]; exact htrans q
    have hcard_orb : Fintype.card (MulAction.orbit L p0) = 8 := by
      rw [← Nat.card_eq_fintype_card, horb_univ]
      exact (Nat.card_congr (Equiv.Set.univ P1)).trans (by rw [Nat.card_eq_fintype_card]; decide)
    have host := MulAction.card_orbit_mul_card_stabilizer_eq_card_group L p0
    rw [hcard_orb] at host
    exact ⟨Fintype.card (MulAction.stabilizer L p0), host.symm⟩
  have h7_dvd_L : 7 ∣ Fintype.card L := by
    have hord_xL : orderOf (⟨x.1, hxL⟩ : L) = 7 := by
      rw [← Subgroup.orderOf_coe (⟨x.1, hxL⟩ : L)]
      change orderOf x.1 = 7
      rw [Subgroup.orderOf_coe x, hx_ord]
    rw [← hord_xL]; exact orderOf_dvd_card
  have h56_dvd_L : 56 ∣ Fintype.card L := (by decide : Nat.Coprime 8 7).mul_dvd_of_dvd_of_dvd h8_dvd_L h7_dvd_L
  have hL_dvd_168 : Fintype.card L ∣ 168 := by
    have h1 := Subgroup.card_dvd_of_le hLPSL
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_PSL] at h1
  have hL_cases : Fintype.card L = 56 ∨ Fintype.card L = 168 := by
    obtain ⟨m, hm⟩ := h56_dvd_L
    have hm_dvd : m ∣ 3 := by
      obtain ⟨r, hr⟩ := hL_dvd_168
      rw [hm, mul_assoc] at hr
      exact ⟨r, (mul_left_cancel₀ (by decide : (56 : ℕ) ≠ 0) (hr.symm.trans (by decide : 168 = 56 * 3))).symm⟩
    have hm_pos : 0 < m := by have : 0 < Fintype.card L := Fintype.card_pos; omega
    have hm_le : m ≤ 3 := Nat.le_of_dvd (by omega) hm_dvd
    interval_cases m
    · left; omega
    · exfalso; revert hm_dvd; decide
    · right; omega
  rcases hL_cases with hL56 | hL168
  · exact not_card_56_in_PSL hsL hxL hx7 hx1 hLPSL (by rw [Nat.card_eq_fintype_card, hL56])
  · have hLeq : L = PSL :=
      Subgroup.eq_of_le_of_card_ge hLPSL
        (by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hL168, card_PSL])
    have hK0 : K ⊓ PSL = PSL := inf_eq_right.mpr (hLeq ▸ hLK)
    have h2 := card_inter_PSL_mul_two hnotPSL
    rw [hK0, Nat.card_eq_fintype_card, card_PSL] at h2
    have hKtop : K = ⊤ :=
      Subgroup.eq_top_of_card_eq K (by
        have h336 : Nat.card PGL27 = 336 := by rw [Nat.card_eq_fintype_card, card_PGL27]
        rw [h336, ← h2])
    exact (ne_of_lt hKlt) hKtop

/-- No subgroup `K ≰ PSL` with `|K| ∈ {6, 12, 24, 48}` can have `n_3(K) = 4`. -/
lemma not_n3_eq_four {K : Subgroup PGL27} (hnotPSL : ¬ K ≤ PSL)
    (hK_cases : Nat.card ↥K = 6 ∨ Nat.card ↥K = 12 ∨ Nat.card ↥K = 24 ∨ Nat.card ↥K = 48)
    (hn4 : Nat.card (Sylow 3 K) = 4) : False := by
  classical
  have hK0_2 : 2 * Nat.card ↥(K ⊓ PSL) = Nat.card ↥K := card_inter_PSL_mul_two hnotPSL
  have hP3_card : ∀ P : Sylow 3 K, Nat.card P = 3 := by
    intro P
    rcases hK_cases with h | h | h | h
    · exact card_sylow_of_mul (p := 3) (k := 1) (m := 2) (by rw [h]; norm_num) (by decide) P
    · exact card_sylow_of_mul (p := 3) (k := 1) (m := 4) (by rw [h]; norm_num) (by decide) P
    · exact card_sylow_of_mul (p := 3) (k := 1) (m := 8) (by rw [h]; norm_num) (by decide) P
    · exact card_sylow_of_mul (p := 3) (k := 1) (m := 16) (by rw [h]; norm_num) (by decide) P
  let ord3K : Finset K := Finset.univ.filter (fun g : K => g ^ 3 = 1 ∧ g ≠ 1)
  have h8_ord3 : 8 ≤ ord3K.card := by
    have h := card_prime_order_ge hP3_card
    rw [hn4] at h; exact h
  have hK0_ge8 : 8 ≤ Nat.card ↥(K ⊓ PSL) := by
    have hsub : ord3K ⊆ Finset.univ.filter (fun g : K => g.1 ∈ PSL) := by
      intro g hg
      have hg3 : g.1 ^ 3 = 1 := congrArg Subtype.val (Finset.mem_filter.mp hg).2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ord3_mem_PSL g.1 hg3⟩
    have heq : (Finset.univ.filter (fun g : K => g.1 ∈ PSL)).card = Nat.card ↥(K ⊓ PSL) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
      exact Fintype.card_congr
        ⟨fun ⟨⟨g, hgK⟩, hgPSL⟩ => ⟨g, hgK, hgPSL⟩,
         fun ⟨g, hgK, hgPSL⟩ => ⟨⟨g, hgK⟩, hgPSL⟩,
         fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
    rw [← heq]; exact le_trans h8_ord3 (Finset.card_le_card hsub)
  have hK_24_48 : Nat.card ↥K = 24 ∨ Nat.card ↥K = 48 := by omega
  let eSyl : Sylow 3 K ≃ Fin 4 :=
    Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, hn4])
  let φ : K →* Equiv.Perm (Fin 4) :=
    (permCongrMul eSyl).toMonoidHom.comp (MulAction.toPermHom K (Sylow 3 K))
  have hker_not3 : ¬ (3 ∣ Nat.card ↥φ.ker) := by
    intro h3k
    have h3kf : 3 ∣ Fintype.card φ.ker := by simpa [Nat.card_eq_fintype_card] using h3k
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 3 h3kf
    have hx3 : x.1.1 ^ 3 = 1 := by
      have h := pow_orderOf_eq_one x; rw [hx_ord] at h
      exact congrArg (fun u : K => u.1) (congrArg Subtype.val h)
    have hx1 : x.1.1 ≠ 1 := by
      intro h; have : x = 1 := Subtype.ext (Subtype.ext h)
      rw [this, orderOf_one] at hx_ord; omega
    have hexQ : ∃ Q : Sylow 3 K, x.1 ∉ (Q : Subgroup K) := by
      by_contra hall; push Not at hall
      have hgt1 : 1 < Fintype.card (Sylow 3 K) := by rw [← Nat.card_eq_fintype_card, hn4]; omega
      obtain ⟨Q1, Q2, hQne⟩ := Fintype.exists_pair_of_one_lt_card hgt1
      have hordx : orderOf x.1 = 3 := by rw [← hx_ord]; exact Subgroup.orderOf_coe x
      have hZ1 : Subgroup.zpowers x.1 = (Q1 : Subgroup K) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hall Q1))
          (by rw [Nat.card_zpowers, hordx, hP3_card Q1])
      have hZ2 : Subgroup.zpowers x.1 = (Q2 : Subgroup K) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr (hall Q2))
          (by rw [Nat.card_zpowers, hordx, hP3_card Q2])
      exact hQne (Sylow.ext (hZ1.symm.trans hZ2))
    obtain ⟨Q, hxnotQ⟩ := hexQ
    have hQc : Fintype.card Q = 3 := by rw [← Nat.card_eq_fintype_card, hP3_card Q]
    obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hQc])
    let y0 : K := y.1
    have hy0Q : y0 ∈ (Q : Subgroup K) := y.2
    have hy3 : y0.1 ^ 3 = 1 := by
      have h := pow_orderOf_eq_one y; rw [hy_ord] at h
      exact congrArg (fun u : K => u.1) (congrArg Subtype.val h)
    have hy1 : y0.1 ≠ 1 := by
      intro h; have : y = 1 := Subtype.ext (Subtype.ext h)
      rw [this, orderOf_one] at hy_ord; omega
    have hxQ_fix : x.1 • Q = Q := by
      have hker : φ x.1 = 1 := x.2
      have hperm : MulAction.toPermHom K (Sylow 3 K) x.1 = 1 := by
        apply (permCongrMul eSyl).injective
        simpa [φ] using hker
      exact congrArg (fun f => f Q) hperm
    have hconj_in : x.1 * y0 * x.1⁻¹ ∈ (Q : Subgroup K) := by
      have hmem : x.1 * y0 * x.1⁻¹ ∈ ((x.1 • Q : Sylow 3 K) : Subgroup K) := by
        change x.1 * y0 * x.1⁻¹ ∈ Subgroup.map (MulAut.conj x.1).toMonoidHom (Q : Subgroup K)
        exact ⟨y0, hy0Q, rfl⟩
      rwa [hxQ_fix] at hmem
    have hQ_eq : ∀ z : K, z ∈ (Q : Subgroup K) → z = 1 ∨ z = y0 ∨ z = y0⁻¹ := by
      intro z hz
      have hordy : orderOf y0 = 3 := by rw [← hy_ord]; exact Subgroup.orderOf_coe y
      have hZQ : Subgroup.zpowers y0 = (Q : Subgroup K) :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy0Q)
          (by rw [Nat.card_zpowers, hordy, Nat.card_eq_fintype_card, hQc])
      rw [← hZQ] at hz
      obtain ⟨m, rfl⟩ := hz
      change y0 ^ m = 1 ∨ y0 ^ m = y0 ∨ y0 ^ m = y0⁻¹
      have hm3 : y0 ^ m = y0 ^ (m % 3) := by
        have hy3K : y0 ^ (3 : ℤ) = 1 := by
          have : y0 ^ 3 = 1 := Subtype.ext hy3
          exact_mod_cast this
        conv_lhs => rw [← Int.emod_add_mul_ediv m 3]
        rw [zpow_add, zpow_mul, hy3K, one_zpow, mul_one]
      rw [hm3]
      have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · left; simp [h0]
      · right; left; simp [h1]
      · right; right; rw [h2]
        apply mul_right_cancel (b := y0)
        rw [inv_mul_cancel]
        have : y0 ^ (2 : ℤ) * y0 = y0 ^ (3 : ℕ) := by
          rw [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, ← pow_succ]
        rw [this]; exact Subtype.ext hy3
    have hnorm_xy : x.1.1 * y0.1 * x.1.1⁻¹ = y0.1 ∨ x.1.1 * y0.1 * x.1.1⁻¹ = y0.1⁻¹ := by
      rcases hQ_eq _ hconj_in with h1 | h2 | h3
      · exfalso
        have hy1' : y0 = 1 := by
          calc y0 = x.1⁻¹ * (x.1 * y0 * x.1⁻¹) * x.1 := by group
            _ = 1 := by rw [h1]; group
        exact hy1 (congrArg Subtype.val hy1')
      · left; exact congrArg Subtype.val h2
      · right; exact congrArg Subtype.val h3
    rcases ord3_norm_ord3 x.1.1 y0.1 hx3 hx1 hy3 hy1 hnorm_xy with heq | heq
    · exact hxnotQ ((Subtype.ext heq : x.1 = y0) ▸ hy0Q)
    · exact hxnotQ ((Subtype.ext heq : x.1 = y0⁻¹) ▸ Q.inv_mem hy0Q)
  have hker_mul_rng : Nat.card ↥φ.ker * Nat.card ↥φ.range = Nat.card ↥K := by
    have hlag := Subgroup.card_mul_index φ.ker
    have hidx : φ.ker.index = Nat.card ↥φ.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rwa [hidx] at hlag
  have h3_dvd_K : 3 ∣ Nat.card ↥K := by rcases hK_24_48 with h | h <;> rw [h] <;> decide
  have h3_dvd_rng : 3 ∣ Nat.card ↥φ.range :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hker_not3).dvd_of_dvd_mul_left
      (hker_mul_rng.symm ▸ h3_dvd_K)
  have h4_dvd_rng : 4 ∣ Nat.card ↥φ.range := by
    obtain ⟨P0⟩ : Nonempty (Sylow 3 K) := inferInstance
    have horb : ∀ i : Fin 4, ∃ g : φ.range, g.1 (eSyl P0) = i := by
      intro i
      obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K P0 (eSyl.symm i)
      refine ⟨⟨φ k, k, rfl⟩, ?_⟩
      change (Equiv.permCongr eSyl (MulAction.toPermHom K (Sylow 3 K) k)) (eSyl P0) = i
      simp [Equiv.permCongr_apply, hk]
    have host := MulAction.card_orbit_mul_card_stabilizer_eq_card_group φ.range (eSyl P0)
    have horb_univ : MulAction.orbit φ.range (eSyl P0) = Set.univ := by
      ext i; simp only [Set.mem_univ, iff_true, MulAction.mem_orbit_iff]; exact horb i
    have hcard4 : Fintype.card (MulAction.orbit φ.range (eSyl P0)) = 4 := by
      rw [← Nat.card_eq_fintype_card, horb_univ]
      exact (Nat.card_congr (Equiv.Set.univ (Fin 4))).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
    rw [hcard4] at host
    rw [Nat.card_eq_fintype_card]
    exact ⟨Fintype.card (MulAction.stabilizer φ.range (eSyl P0)), host.symm⟩
  have h12_dvd_rng : 12 ∣ Nat.card ↥φ.range :=
    (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3_dvd_rng h4_dvd_rng
  have hrng_dvd_24 : Nat.card ↥φ.range ∣ 24 := by
    have h := Subgroup.card_subgroup_dvd_card φ.range
    have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rwa [h24] at h
  have hrng_12_24 : Nat.card ↥φ.range = 12 ∨ Nat.card ↥φ.range = 24 := by
    obtain ⟨m, hm⟩ := h12_dvd_rng
    have hm_dvd : m ∣ 2 := by
      obtain ⟨r, hr⟩ := hrng_dvd_24
      rw [hm, mul_assoc] at hr
      exact ⟨r, (mul_left_cancel₀ (by decide : (12 : ℕ) ≠ 0) (hr.symm.trans (by decide : 24 = 12 * 2))).symm⟩
    have hm_pos : 0 < m := by have : 0 < Nat.card ↥φ.range := Nat.card_pos; omega
    have hm_le : m ≤ 2 := Nat.le_of_dvd (by omega) hm_dvd
    interval_cases m
    · left; omega
    · right; omega
  have hker_cases : Nat.card ↥φ.ker = 1 ∨ Nat.card ↥φ.ker = 2 ∨ Nat.card ↥φ.ker = 4 := by
    rcases hK_24_48 with hK | hK <;> rcases hrng_12_24 with hr | hr <;>
      (rw [hK, hr] at hker_mul_rng; omega)
  rcases hker_cases with hker1 | hker2 | hker4
  · -- `|ker φ| = 1` ⇒ `K ≃* S_4`, gives element of order 4 outside `PSL`!
    have hr24 : Nat.card ↥φ.range = 24 := by
      rw [hker1, one_mul] at hker_mul_rng
      rcases hK_24_48 with hK | hK <;> rcases hrng_12_24 with hr | hr <;> omega
    have hK24 : Nat.card ↥K = 24 := by rw [← hker_mul_rng, hker1, hr24]
    have hφ_surj : Function.Surjective φ := by
      have htop : φ.range = ⊤ := Subgroup.eq_top_of_card_eq _ (by
        rw [hr24, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide)
      intro σ; have hmem : σ ∈ φ.range := by rw [htop]; exact Subgroup.mem_top σ
      exact hmem
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro x hx
      have : Subsingleton φ.ker := (Nat.card_eq_one_iff_unique.mp hker1).1
      exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : φ.ker) 1)
    let eK : K ≃* Equiv.Perm (Fin 4) := MulEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩
    let S0 : Finset (Equiv.Perm (Fin 4)) :=
      Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => (eK.symm σ).1 ∈ PSL)
    have hsq_sub : s4Squares ⊆ S0 := by
      intro σ hσ
      obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hσ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hmul : (eK.symm (τ * τ)).1 = (eK.symm τ).1 * (eK.symm τ).1 := by rw [map_mul]; rfl
      rw [hmul]
      change detSign ((eK.symm τ).1 * (eK.symm τ).1) = 1
      rw [map_mul]
      rcases Int.units_eq_one_or (detSign (eK.symm τ).1) with h | h <;> simp [h]
    have hS0_card : S0.card = 12 := by
      have heq : S0.card = Nat.card ↥(K ⊓ PSL) := by
        rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
        exact Fintype.card_congr
          ⟨fun ⟨σ, hσ⟩ => ⟨(eK.symm σ).1, (eK.symm σ).2, hσ⟩,
           fun ⟨g, hgK, hgPSL⟩ => ⟨eK ⟨g, hgK⟩, by simpa using hgPSL⟩,
           fun ⟨σ, _⟩ => by simp,
           fun ⟨g, hgK, _⟩ => by simp⟩
      rw [heq]; omega
    have hS0_eq : s4Squares = S0 :=
      Finset.eq_of_subset_of_card_le hsq_sub (by rw [hS0_card, card_s4Squares])
    obtain ⟨c, hc4, hc2, hcnot⟩ := s4_exists_ord4_not_square
    let g : PGL27 := (eK.symm c).1
    have hg4 : g ^ 4 = 1 := by
      have : (eK.symm c) ^ 4 = 1 := by rw [← map_pow, hc4, map_one]
      exact congrArg Subtype.val this
    have hg2 : g ^ 2 ≠ 1 := by
      intro h
      have h1 : (eK.symm c) ^ 2 = 1 := Subtype.ext h
      exact hc2 (by simpa [map_pow] using congrArg eK h1)
    have hcS0 : c ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, no_ord4_outside_PSL g hg4 hg2⟩
    exact hcnot (hS0_eq ▸ hcS0)
  · -- `|ker φ| = 2`: central involution `z` commutes with all 8 order-3 elements, contradicting `≤ 2`!
    have hker_f : Fintype.card φ.ker = 2 := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hker_f])
    have hz2 : z.1.1 * z.1.1 = 1 := by
      have h := pow_orderOf_eq_one z; rw [hz_ord, pow_two] at h
      exact congrArg (fun u : K => u.1) (congrArg Subtype.val h)
    have hz1 : z.1.1 ≠ 1 := by
      intro h; have : z = 1 := Subtype.ext (Subtype.ext h)
      rw [this, orderOf_one] at hz_ord; omega
    have hz_central : ∀ k : K, k.1 * z.1.1 = z.1.1 * k.1 := by
      intro k
      have hconj : k * z.1 * k⁻¹ ∈ φ.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, z.2, mul_one, mul_inv_cancel]
      have hne1 : k * z.1 * k⁻¹ ≠ 1 := by
        intro h1
        have : z.1 = 1 := by
          calc z.1 = k⁻¹ * (k * z.1 * k⁻¹) * k := by group
            _ = 1 := by rw [h1]; group
        exact hz1 (congrArg Subtype.val this)
      have hker_elems : ∀ u : φ.ker, u = 1 ∨ u = z := by
        intro u
        have hzne : z ≠ 1 := fun h => hz1 (congrArg (fun v : K => v.1) (congrArg Subtype.val h))
        have hS2 : ({1, z} : Finset φ.ker).card = 2 := by simp [hzne.symm]
        have heq : ({1, z} : Finset φ.ker) = Finset.univ :=
          Finset.eq_univ_of_card _ (by rw [hS2, hker_f])
        have : u ∈ ({1, z} : Finset φ.ker) := by rw [heq]; exact Finset.mem_univ _
        simpa using this
      rcases hker_elems ⟨k * z.1 * k⁻¹, hconj⟩ with h1 | h2
      · exact absurd (congrArg Subtype.val h1) hne1
      · have heq : k * z.1 * k⁻¹ = z.1 := congrArg Subtype.val h2
        have hmul : k * z.1 = z.1 * k := by
          calc k * z.1 = (k * z.1 * k⁻¹) * k := by group
            _ = z.1 * k := by rw [heq]
        exact congrArg Subtype.val hmul
    have hsub : ord3K.image Subtype.val ⊆
        Finset.univ.filter (fun x : PGL27 => x ^ 3 = 1 ∧ x ≠ 1 ∧ x * z.1.1 = z.1.1 * x) := by
      intro g hg
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
      obtain ⟨hk3, hk1⟩ := (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hk3,
        fun hc => hk1 (Subtype.ext hc), hz_central k⟩
    have h8le2 : 8 ≤ 2 := by
      calc 8 ≤ ord3K.card := h8_ord3
        _ = (ord3K.image Subtype.val).card :=
            (Finset.card_image_of_injective ord3K Subtype.val_injective).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ 2 := cent_ord3_le_two_inv z.1.1 hz1 hz2
    omega
  · -- `|ker φ| = 4` ⇒ `|K| = 48, |φ.range| = 12`; `ker φ ∩ PSL` has order 2 & commutes with an order-3!
    have hr12 : Nat.card ↥φ.range = 12 := by
      rw [hker4] at hker_mul_rng
      rcases hK_24_48 with hK | hK <;> rcases hrng_12_24 with hr | hr <;> omega
    have hK48 : Nat.card ↥K = 48 := by rw [← hker_mul_rng, hker4, hr12]
    have hr_eq_sq : ∀ σ : Equiv.Perm (Fin 4), σ ∈ φ.range ↔ σ ∈ s4Squares := by
      have hidx2 : φ.range.index = 2 := by
        have h := Subgroup.card_mul_index φ.range
        have h24 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
        rw [hr12, h24] at h
        omega
      have : φ.range.Normal := Subgroup.normal_of_index_eq_two hidx2
      have hsub : s4Squares ⊆ Finset.univ.filter (fun σ => σ ∈ φ.range) := by
        intro σ hσ
        obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hσ
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have hc : Fintype.card (Equiv.Perm (Fin 4) ⧸ φ.range) = 2 := by
          rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx2]
        have hq2 : (QuotientGroup.mk τ : Equiv.Perm (Fin 4) ⧸ φ.range) ^ 2 = 1 := by
          simpa [hc] using pow_card_eq_one (x := (QuotientGroup.mk τ : Equiv.Perm (Fin 4) ⧸ φ.range))
        rw [pow_two, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff] at hq2
        exact hq2
      have hcard_r : (Finset.univ.filter (fun σ => σ ∈ φ.range)).card = 12 := by
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hr12]
      have heq : s4Squares = Finset.univ.filter (fun σ => σ ∈ φ.range) :=
        Finset.eq_of_subset_of_card_le hsub (by rw [hcard_r, card_s4Squares])
      intro σ
      have := Finset.ext_iff.mp heq σ
      simpa using this.symm
    have hker_notPSL : ¬ (∀ x : K, x ∈ φ.ker → x.1 ∈ PSL) := by
      intro hle
      let R0 : Finset (Equiv.Perm (Fin 4)) :=
        (Finset.univ.filter (fun k : K => k.1 ∈ PSL)).image φ
      have h9sub : s4Squares.image (fun σ => σ * σ) ⊆ R0 := by
        intro τ hτ
        obtain ⟨σ, hσsq, rfl⟩ := Finset.mem_image.mp hτ
        obtain ⟨k, rfl⟩ := (hr_eq_sq σ).mpr hσsq
        refine Finset.mem_image.mpr ⟨k * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, map_mul φ k k⟩
        change detSign (k.1 * k.1) = 1
        rw [map_mul]
        rcases Int.units_eq_one_or (detSign k.1) with h | h <;> simp [h]
      have hcard_R0 : R0.card * 4 = 24 := by
        have hsum : (Finset.univ.filter (fun k : K => k.1 ∈ PSL)).card =
            ∑ y ∈ R0, (Finset.univ.filter (fun k : K => k.1 ∈ PSL ∧ φ k = y)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := φ) (t := R0)]
          · refine Finset.sum_congr rfl fun y _ => ?_
            congr 1; ext k; simp
          · intro k hk; exact Finset.mem_image.mpr ⟨k, hk, rfl⟩
        have hfib : ∀ y ∈ R0,
            (Finset.univ.filter (fun k : K => k.1 ∈ PSL ∧ φ k = y)).card = 4 := by
          intro y hy
          obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.mp hy
          have hk0P : k0.1 ∈ PSL := (Finset.mem_filter.mp hk0).2
          have heq_f : (Finset.univ.filter (fun k : K => k.1 ∈ PSL ∧ φ k = φ k0)).card =
              Fintype.card φ.ker := by
            rw [← Fintype.card_subtype]
            refine Fintype.card_congr
              ⟨fun ⟨k, hk⟩ => ⟨k * k0⁻¹, by
                  rw [MonoidHom.mem_ker, map_mul, map_inv, hk.2, mul_inv_cancel]⟩,
               fun ⟨u, hu⟩ => ⟨u * k0, by
                  refine ⟨PSL.mul_mem (hle u hu) hk0P, ?_⟩
                  rw [map_mul, hu, one_mul]⟩,
               fun ⟨k, _⟩ => by ext1; simp,
               fun ⟨u, _⟩ => by ext1; simp⟩
          rw [heq_f, ← Nat.card_eq_fintype_card, hker4]
        rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
        have hLHS : (Finset.univ.filter (fun k : K => k.1 ∈ PSL)).card = 24 := by
          have heq : (Finset.univ.filter (fun k : K => k.1 ∈ PSL)).card = Nat.card ↥(K ⊓ PSL) := by
            rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
            exact Fintype.card_congr
              ⟨fun ⟨⟨g, hgK⟩, hgP⟩ => ⟨g, hgK, hgP⟩, fun ⟨g, hgK, hgP⟩ => ⟨⟨g, hgK⟩, hgP⟩,
               fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
          rw [heq]; omega
        omega
      have h9le6 : 9 ≤ R0.card := card_s4Squares_sq ▸ Finset.card_le_card h9sub
      omega
    let N : Subgroup PGL27 := φ.ker.map K.subtype
    have hN_card : Nat.card ↥N = 4 := by
      rw [← hker4]
      exact (Nat.card_congr (Equiv.ofBijective
        (fun x : ↥φ.ker => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : ↥N))
        ⟨fun x y hxy => Subtype.ext (Subtype.ext (congrArg (fun a : ↥N => a.1) hxy)),
         fun ⟨y, hy⟩ => by obtain ⟨u, hu, rfl⟩ := hy; exact ⟨⟨u, hu⟩, rfl⟩⟩)).symm
    have hN_notPSL : ¬ N ≤ PSL := fun hle => hker_notPSL fun x hx => hle ⟨x, hx, rfl⟩
    have hN0_f : Fintype.card ↥(N ⊓ PSL) = 2 := by
      have h2 := card_inter_PSL_mul_two hN_notPSL
      rw [← Nat.card_eq_fintype_card]; omega
    obtain ⟨z0, hz0_ord⟩ := exists_prime_orderOf_dvd_card 2 (by rw [hN0_f])
    have hz0_PSL : z0.1 ∈ PSL := z0.2.2
    have hz0_2 : z0.1 * z0.1 = 1 := by
      have h := pow_orderOf_eq_one z0; rw [hz0_ord, pow_two] at h
      exact congrArg Subtype.val h
    have hz0_ne1 : z0.1 ≠ 1 := by
      intro h; have : z0 = 1 := Subtype.ext h; rw [this, orderOf_one] at hz0_ord; omega
    obtain ⟨x, hx_mem⟩ := Finset.card_pos.mp (by omega : 0 < ord3K.card)
    obtain ⟨hx3K, hx1K⟩ := (Finset.mem_filter.mp hx_mem).2
    have hx3 : x.1 ^ 3 = 1 := congrArg Subtype.val hx3K
    have hx1 : x.1 ≠ 1 := fun h => hx1K (Subtype.ext h)
    have hconj_in : x.1 * z0.1 * x.1⁻¹ ∈ N ⊓ PSL := by
      refine ⟨?_, ?_⟩
      · obtain ⟨u, hu, huz⟩ := z0.2.1
        refine ⟨x * u * x⁻¹, ?_, ?_⟩
        · show φ (x * u * x⁻¹) = 1
          have hu1 : φ u = 1 := hu
          rw [map_mul, map_mul, map_inv, hu1, mul_one, mul_inv_cancel]
        · change x.1 * u.1 * x.1⁻¹ = x.1 * z0.1 * x.1⁻¹
          have : u.1 = z0.1 := huz
          rw [this]
      · change detSign (x.1 * z0.1 * x.1⁻¹) = 1
        rw [map_mul, map_mul, map_inv, hz0_PSL, mul_one, mul_inv_cancel]
    have hN0_elems : ∀ w : ↥(N ⊓ PSL), w = 1 ∨ w = z0 := by
      intro w
      have hz0ne : z0 ≠ 1 := fun h => hz0_ne1 (congrArg Subtype.val h)
      have hS2 : ({1, z0} : Finset ↥(N ⊓ PSL)).card = 2 := by simp [hz0ne.symm]
      have heq : ({1, z0} : Finset ↥(N ⊓ PSL)) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hS2, hN0_f])
      have : w ∈ ({1, z0} : Finset ↥(N ⊓ PSL)) := by rw [heq]; exact Finset.mem_univ _
      simpa using this
    rcases hN0_elems ⟨x.1 * z0.1 * x.1⁻¹, hconj_in⟩ with h1 | h2
    · have : z0.1 = 1 := by
        have hv : x.1 * z0.1 * x.1⁻¹ = 1 := congrArg Subtype.val h1
        calc z0.1 = x.1⁻¹ * (x.1 * z0.1 * x.1⁻¹) * x.1 := by group
          _ = 1 := by rw [hv]; group
      exact hz0_ne1 this
    · have hcomm : z0.1 * x.1 = x.1 * z0.1 := by
        have hv : x.1 * z0.1 * x.1⁻¹ = z0.1 := congrArg Subtype.val h2
        calc z0.1 * x.1 = (x.1 * z0.1 * x.1⁻¹) * x.1 := by rw [hv]
          _ = x.1 * z0.1 := by group
      exact no_PSL_inv_comm_ord3 z0.1 hz0_PSL hz0_ne1 hz0_2 x.1 hx3 hx1 hcomm

/-- Main maximal-subgroup covering theorem: every proper subgroup `K` containing `PGL27.HSub`
is contained in one of the 10 explicit maximal subgroups `maxSub 0 .. maxSub 9`. -/
lemma exists_le_maxSub (K : Subgroup PGL27) (hHK : PGL27.HSub ≤ K) (hKlt : K < ⊤) :
    ∃ k : Fin 10, K ≤ maxSub k := by
  classical
  by_cases hPSL : K ≤ PSL
  · exact ⟨0, hPSL⟩
  · have hnot7 : ¬ (7 ∣ Nat.card ↥K) := not_seven_dvd_card hHK hKlt hPSL
    have hKdvd336 : Nat.card ↥K ∣ 336 := by
      have h := Subgroup.card_subgroup_dvd_card K
      have h336 : Nat.card PGL27 = 336 := by rw [Nat.card_eq_fintype_card, card_PGL27]
      rwa [h336] at h
    have hKdvd48 : Nat.card ↥K ∣ 48 := by
      have hcop : Nat.Coprime (Nat.card ↥K) 7 :=
        ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnot7).symm
      exact hcop.dvd_of_dvd_mul_left (show Nat.card ↥K ∣ 7 * 48 by simpa using hKdvd336)
    by_cases h3 : 3 ∣ Nat.card ↥K
    · have hK0_2 : 2 * Nat.card ↥(K ⊓ PSL) = Nat.card ↥K := card_inter_PSL_mul_two hPSL
      have hK_cases : Nat.card ↥K = 6 ∨ Nat.card ↥K = 12 ∨ Nat.card ↥K = 24 ∨ Nat.card ↥K = 48 := by
        obtain ⟨m, hm⟩ := h3
        have hm_dvd : m ∣ 16 := by
          obtain ⟨r, hr⟩ := hKdvd48
          rw [hm, mul_assoc] at hr
          exact ⟨r, (mul_left_cancel₀ (by decide : (3 : ℕ) ≠ 0) (hr.symm.trans (by decide : 48 = 3 * 16))).symm⟩
        have hm_le : m ≤ 16 := Nat.le_of_dvd (by omega) hm_dvd
        have hm_pos : 0 < m := by have : 0 < Nat.card ↥K := Nat.card_pos; omega
        interval_cases m
        all_goals first
          | (left; omega)
          | (right; left; omega)
          | (right; right; left; omega)
          | (right; right; right; omega)
      have hP3_card : ∀ P : Sylow 3 K, Nat.card P = 3 := by
        intro P
        rcases hK_cases with h | h | h | h
        · exact card_sylow_of_mul (p := 3) (k := 1) (m := 2) (by rw [h]; norm_num) (by decide) P
        · exact card_sylow_of_mul (p := 3) (k := 1) (m := 4) (by rw [h]; norm_num) (by decide) P
        · exact card_sylow_of_mul (p := 3) (k := 1) (m := 8) (by rw [h]; norm_num) (by decide) P
        · exact card_sylow_of_mul (p := 3) (k := 1) (m := 16) (by rw [h]; norm_num) (by decide) P
      obtain ⟨P0⟩ : Nonempty (Sylow 3 K) := inferInstance
      have hn3_mod : Nat.card (Sylow 3 K) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 K
      have hn3_dvd : Nat.card (Sylow 3 K) ∣ Nat.card ↥K / 3 := by
        have h := card_sylow_dvd_quot P0
        rwa [hP3_card P0] at h
      have hn3_14 : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 4 := by
        have hpos : 0 < Nat.card (Sylow 3 K) := Nat.card_pos
        have hm : Nat.card (Sylow 3 K) % 3 = 1 := hn3_mod
        rcases hK_cases with h | h | h | h
        · rw [h] at hn3_dvd; have : Nat.card (Sylow 3 K) ≤ 2 := Nat.le_of_dvd (by omega) hn3_dvd; omega
        · rw [h] at hn3_dvd; have : Nat.card (Sylow 3 K) ≤ 4 := Nat.le_of_dvd (by omega) hn3_dvd; omega
        · rw [h] at hn3_dvd; have hle : Nat.card (Sylow 3 K) ≤ 8 := Nat.le_of_dvd (by omega) hn3_dvd
          have : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 4 ∨ Nat.card (Sylow 3 K) = 7 := by omega
          rcases this with h1 | h4 | h7
          · exact Or.inl h1
          · exact Or.inr h4
          · rw [h7] at hn3_dvd; exact absurd hn3_dvd (by decide)
        · rw [h] at hn3_dvd; have hle : Nat.card (Sylow 3 K) ≤ 16 := Nat.le_of_dvd (by omega) hn3_dvd
          have : Nat.card (Sylow 3 K) = 1 ∨ Nat.card (Sylow 3 K) = 4 ∨ Nat.card (Sylow 3 K) = 7 ∨
              Nat.card (Sylow 3 K) = 10 ∨ Nat.card (Sylow 3 K) = 13 ∨ Nat.card (Sylow 3 K) = 16 := by omega
          rcases this with h1 | h4 | h7 | h10 | h13 | h16
          · exact Or.inl h1
          · exact Or.inr h4
          · rw [h7] at hn3_dvd; exact absurd hn3_dvd (by decide)
          · rw [h10] at hn3_dvd; exact absurd hn3_dvd (by decide)
          · rw [h13] at hn3_dvd; exact absurd hn3_dvd (by decide)
          · exfalso
            have h32 : 32 ≤ (Finset.univ.filter (fun g : K => g ^ 3 = 1 ∧ g ≠ 1)).card := by
              have hge := card_prime_order_ge hP3_card; rw [h16] at hge; exact hge
            have hsub : Finset.univ.filter (fun g : K => g ^ 3 = 1 ∧ g ≠ 1) ⊆
                Finset.univ.filter (fun g : K => g.1 ∈ PSL) := by
              intro g hg
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ord3_mem_PSL g.1 (congrArg Subtype.val (Finset.mem_filter.mp hg).2.1)⟩
            have hcard24 : (Finset.univ.filter (fun g : K => g.1 ∈ PSL)).card = 24 := by
              have heq : (Finset.univ.filter (fun g : K => g.1 ∈ PSL)).card = Nat.card ↥(K ⊓ PSL) := by
                rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
                exact Fintype.card_congr
                  ⟨fun ⟨⟨g, hgK⟩, hgP⟩ => ⟨g, hgK, hgP⟩, fun ⟨g, hgK, hgP⟩ => ⟨⟨g, hgK⟩, hgP⟩,
                   fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
              rw [heq]; omega
            have := Finset.card_le_card hsub
            omega
      rcases hn3_14 with hn1 | hn4
      · -- `n_3 = 1`: unique Sylow-3 `P0 ◅ K`, so `K ≤ maxSub k` (one of the 4 `D12`s)!
        have : Subsingleton (Sylow 3 K) := (Nat.card_eq_one_iff_unique.mp hn1).1
        have hP0_card_f : Fintype.card P0 = 3 := by rw [← Nat.card_eq_fintype_card, hP3_card P0]
        obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card 3 (by rw [hP0_card_f])
        have hx3 : x.1.1 ^ 3 = 1 := by
          have h1 := pow_orderOf_eq_one x; rw [hx_ord] at h1
          exact congrArg (fun y : K => y.1) (congrArg Subtype.val h1)
        have hx1 : x.1.1 ≠ 1 := by
          intro h0; have : x = 1 := Subtype.ext (Subtype.ext h0); rw [this, orderOf_one] at hx_ord; omega
        have hP0_elems : ∀ y : K, y ∈ (P0 : Subgroup K) → y = 1 ∨ y = x.1 ∨ y = x.1 * x.1 := by
          intro y hy
          let S3 : Finset K := {1, x.1, x.1 * x.1}
          have hxne1 : x.1 ≠ 1 := fun h => hx1 (congrArg Subtype.val h)
          have hx2ne1 : x.1 * x.1 ≠ 1 := by
            intro h
            have h3' : x.1 * x.1 * x.1 = 1 := Subtype.ext (by simpa [pow3_eq] using hx3)
            rw [h, one_mul] at h3'; exact hxne1 h3'
          have hx2nex : x.1 * x.1 ≠ x.1 := by
            intro h; exact hxne1 (mul_right_cancel (b := x.1) (by simpa [one_mul] using h))
          have hS3_card : S3.card = 3 := by
            simp [S3, hxne1.symm, hx2ne1.symm, hx2nex.symm]
          have hS3_sub : S3 ⊆ Finset.univ.filter (fun z : K => z ∈ (P0 : Subgroup K)) := by
            intro z hz
            simp only [S3, Finset.mem_insert, Finset.mem_singleton] at hz
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hz with rfl | rfl | rfl
            · exact P0.one_mem
            · exact x.2
            · exact P0.mul_mem x.2 x.2
          have hS3_eq : S3 = Finset.univ.filter (fun z : K => z ∈ (P0 : Subgroup K)) :=
            Finset.eq_of_subset_of_card_le hS3_sub (by rw [← Fintype.card_subtype, hP0_card_f, hS3_card])
          have hymem : y ∈ S3 := by rw [hS3_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          simpa [S3] using hymem
        have hnormK : ∀ g : K, g.1 * x.1.1 = x.1.1 * g.1 ∨ g.1 * x.1.1 = x.1.1 * x.1.1 * g.1 := by
          intro g
          let x0 : K := x.1
          have hx0P0 : x0 ∈ (P0 : Subgroup K) := x.2
          have hconj : g * x0 * g⁻¹ ∈ (P0 : Subgroup K) := by
            have hmem : g * x0 * g⁻¹ ∈ ((g • P0 : Sylow 3 K) : Subgroup K) := by
              change g * x0 * g⁻¹ ∈ Subgroup.map (MulAut.conj g).toMonoidHom (P0 : Subgroup K)
              exact ⟨x0, hx0P0, rfl⟩
            have heq : g • P0 = P0 := Subsingleton.elim _ _
            rwa [heq] at hmem
          rcases hP0_elems _ hconj with h1 | h2 | h3
          · exfalso
            have hx1' : x.1 = 1 := by
              calc x.1 = g⁻¹ * (g * x.1 * g⁻¹) * g := by group
                _ = 1 := by rw [h1]; group
            exact hx1 (congrArg Subtype.val hx1')
          · left
            exact congrArg Subtype.val (calc g * x.1 = (g * x.1 * g⁻¹) * g := by group
              _ = x.1 * g := by rw [h2])
          · right
            exact congrArg Subtype.val (calc g * x.1 = (g * x.1 * g⁻¹) * g := by group
              _ = x.1 * x.1 * g := by rw [h3])
        obtain ⟨k, hk⟩ := ord3_norm_by_s_le_D12 x.1.1 hx3 hx1 (hnormK ⟨sElem, (HSub_le_iff K).mp hHK⟩)
        exact ⟨k, fun g hg => hk g (hnormK ⟨g, hg⟩)⟩
      · exact (not_n3_eq_four hPSL hK_cases hn4).elim
    · -- Case 2: `¬ 3 ∣ |K|` and `¬ 7 ∣ |K|` ⇒ `|K| ∣ 16`, so `K` is a 2-group inside one of 5 `D16`s!
      have hKdvd16 : Nat.card ↥K ∣ 16 := by
        have hcop : Nat.Coprime (Nat.card ↥K) 3 :=
          ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3).symm
        exact hcop.dvd_of_dvd_mul_left (show Nat.card ↥K ∣ 3 * 16 by simpa using hKdvd48)
      have hdvd16_pow : ∀ n : ℕ, 0 < n → n ∣ 16 → ∃ k : ℕ, n = 2 ^ k := by
        intro n hn0 hnd
        have hle : n ≤ 16 := Nat.le_of_dvd (by omega) hnd
        interval_cases n
        all_goals first
          | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩
          | (exfalso; revert hnd; decide)
      obtain ⟨k2, hk2⟩ := hdvd16_pow (Nat.card ↥K) Nat.card_pos hKdvd16
      have hKp : IsPGroup 2 K := IsPGroup.of_card hk2
      obtain ⟨Q, hKQ⟩ := hKp.exists_le_sylow
      have hQcard : Nat.card Q = 16 :=
        card_sylow_of_mul (p := 2) (k := 4) (m := 21) (by rw [Nat.card_eq_fintype_card, card_PGL27]; norm_num)
          (by decide) Q
      have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (by rw [hQcard]; omega)
      have : Nontrivial (Subgroup.center Q) := Q.2.center_nontrivial
      have hZcard_gt1 : 1 < Nat.card (Subgroup.center Q) :=
        Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have hZ_dvd_16 : Nat.card (Subgroup.center Q) ∣ 16 := by
        rw [← hQcard]; exact Subgroup.card_subgroup_dvd_card _
      have h2_dvd_Z : 2 ∣ Fintype.card (Subgroup.center Q) := by
        rw [← Nat.card_eq_fintype_card]
        obtain ⟨k, hk⟩ := hdvd16_pow _ (by omega) hZ_dvd_16
        rw [hk] at hZcard_gt1 ⊢
        cases k with
        | zero => simp at hZcard_gt1
        | succ m => exact ⟨2 ^ m, by rw [pow_succ']⟩
      obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card 2 h2_dvd_Z
      have hz2 : z.1.1 * z.1.1 = 1 := by
        have h := pow_orderOf_eq_one z; rw [hz_ord, pow_two] at h
        exact congrArg (fun u : Q => u.1) (congrArg Subtype.val h)
      have hz1 : z.1.1 ≠ 1 := by
        intro h; have : z = 1 := Subtype.ext (Subtype.ext h); rw [this, orderOf_one] at hz_ord; omega
      have hQleC : (Q : Subgroup PGL27) ≤ centSub z.1.1 := by
        intro g hgQ
        have hcomm : (⟨g, hgQ⟩ : Q) * z.1 = z.1 * ⟨g, hgQ⟩ :=
          (Subgroup.mem_center_iff.mp z.2) ⟨g, hgQ⟩
        exact congrArg Subtype.val hcomm
      have hzPSL : z.1.1 ∈ PSL := by
        by_contra hnot
        have h12 := outer_inv_cent_card z.1.1 hnot hz2
        have h16le12 : 16 ≤ 12 := by
          have hcard_le : Fintype.card Q ≤ Fintype.card (centSub z.1.1) := by
            simpa [Nat.card_eq_fintype_card] using Subgroup.card_le_of_le hQleC
          have hC12 : Fintype.card (centSub z.1.1) = 12 := by
            rw [Fintype.card_subtype, ← h12]
            congr 1; ext g; simp [centSub]
          rw [← Nat.card_eq_fintype_card, hQcard, hC12] at hcard_le
          exact hcard_le
        omega
      have hsQ : sElem ∈ (Q : Subgroup PGL27) := hKQ ((HSub_le_iff K).mp hHK)
      have hzs : z.1.1 * sElem = sElem * z.1.1 := (hQleC hsQ).symm
      rcases inv_cent_s_eq_z z.1.1 hzPSL hz1 hz2 hzs with h0 | h1 | h2 | h3 | h4
      · rw [h0] at hQleC; exact ⟨5, le_trans hKQ hQleC⟩
      · rw [h1] at hQleC; exact ⟨6, le_trans hKQ hQleC⟩
      · rw [h2] at hQleC; exact ⟨7, le_trans hKQ hQleC⟩
      · rw [h3] at hQleC; exact ⟨8, le_trans hKQ hQleC⟩
      · rw [h4] at hQleC; exact ⟨9, le_trans hKQ hQleC⟩

/-! ## MO280126/Lattice.lean -/

/-! ### 1. The 25-element Intersection Closure `I(M_H)` of the 10 Maximals -/

/-- The 25 subgroups in the intersection closure of `maxSub 0 .. maxSub 9`,
sorted in non-decreasing order of cardinality (`C 0 = HSub`, `C 23 = PSL`, `C 24 = ⊤`). -/
def crosscutSub : Fin 25 → Subgroup PGL27
  | 0  => maxSub 1 ⊓ maxSub 3
  | 1  => maxSub 1 ⊓ maxSub 2
  | 2  => maxSub 3 ⊓ maxSub 4
  | 3  => maxSub 5 ⊓ maxSub 6
  | 4  => maxSub 5 ⊓ maxSub 8
  | 5  => maxSub 0 ⊓ maxSub 1
  | 6  => maxSub 0 ⊓ maxSub 3
  | 7  => maxSub 0 ⊓ maxSub 4
  | 8  => maxSub 0 ⊓ maxSub 2
  | 9  => maxSub 0 ⊓ maxSub 6
  | 10 => maxSub 0 ⊓ maxSub 8
  | 11 => maxSub 0 ⊓ maxSub 7
  | 12 => maxSub 0 ⊓ maxSub 9
  | 13 => maxSub 0 ⊓ maxSub 5
  | 14 => maxSub 1
  | 15 => maxSub 2
  | 16 => maxSub 3
  | 17 => maxSub 4
  | 18 => maxSub 5
  | 19 => maxSub 6
  | 20 => maxSub 7
  | 21 => maxSub 8
  | 22 => maxSub 9
  | 23 => maxSub 0
  | _  => ⊤

/-- Boolean membership of `g` in `crosscutSub i` evaluated from the 10 precomputed maximal bits. -/
def memCrossFrom (m : Fin 10 → Bool) : Fin 25 → Bool
  | 0  => m 1 && m 3
  | 1  => m 1 && m 2
  | 2  => m 3 && m 4
  | 3  => m 5 && m 6
  | 4  => m 5 && m 8
  | 5  => m 0 && m 1
  | 6  => m 0 && m 3
  | 7  => m 0 && m 4
  | 8  => m 0 && m 2
  | 9  => m 0 && m 6
  | 10 => m 0 && m 8
  | 11 => m 0 && m 7
  | 12 => m 0 && m 9
  | 13 => m 0 && m 5
  | 14 => m 1
  | 15 => m 2
  | 16 => m 3
  | 17 => m 4
  | 18 => m 5
  | 19 => m 6
  | 20 => m 7
  | 21 => m 8
  | 22 => m 9
  | 23 => m 0
  | _  => true

def memCross (i : Fin 25) (g : PGL27) : Bool :=
  memCrossFrom (fun k => memMax k g) i

lemma mem_crosscutSub_iff (i : Fin 25) (g : PGL27) :
    g ∈ crosscutSub i ↔ memCross i g = true := by
  fin_cases i <;>
    simp [crosscutSub, memCross, memCrossFrom, mem_maxSub_iff]

instance (i : Fin 25) (g : PGL27) : Decidable (g ∈ crosscutSub i) :=
  decidable_of_iff (memCross i g = true) (mem_crosscutSub_iff i g).symm

lemma HSub_le_crosscutSub (i : Fin 25) : PGL27.HSub ≤ crosscutSub i := by
  rw [HSub_le_iff, mem_crosscutSub_iff]
  revert i; decide

lemma crosscutSub_zero : crosscutSub 0 = PGL27.HSub := by
  have hall : allPGL (fun g => memCross 0 g == (g == 1 || g == sElem)) = true := by decide
  ext g
  have hg := (allPGL_iff _).mp hall g
  simp only [beq_iff_eq] at hg
  rw [mem_crosscutSub_iff, hg, mem_HSub_iff]
  simp

/-- Exact meet table: `crosscutSub i ⊓ maxSub k = crosscutSub (meetIdx i k)`. -/
def meetIdx (i : Fin 25) (k : Fin 10) : Fin 25 :=
  match i.1, k.1 with
  | 0,  _ => 0
  | 1,  1 => 1  | 1,  2 => 1  | 1,  5 => 1  | 1,  _ => 0
  | 2,  3 => 2  | 2,  4 => 2  | 2,  5 => 2  | 2,  _ => 0
  | 3,  0 => 3  | 3,  5 => 3  | 3,  6 => 3  | 3,  7 => 3  | 3,  _ => 0
  | 4,  0 => 4  | 4,  5 => 4  | 4,  8 => 4  | 4,  9 => 4  | 4,  _ => 0
  | 5,  0 => 5  | 5,  1 => 5  | 5,  _ => 0
  | 6,  0 => 6  | 6,  3 => 6  | 6,  _ => 0
  | 7,  0 => 7  | 7,  4 => 7  | 7,  _ => 0
  | 8,  0 => 8  | 8,  2 => 8  | 8,  _ => 0
  | 9,  0 => 9  | 9,  5 => 3  | 9,  6 => 9  | 9,  7 => 3  | 9,  _ => 0
  | 10, 0 => 10 | 10, 5 => 4  | 10, 8 => 10 | 10, 9 => 4  | 10, _ => 0
  | 11, 0 => 11 | 11, 5 => 3  | 11, 6 => 3  | 11, 7 => 11 | 11, _ => 0
  | 12, 0 => 12 | 12, 5 => 4  | 12, 8 => 4  | 12, 9 => 12 | 12, _ => 0
  | 13, 0 => 13 | 13, 5 => 13 | 13, 6 => 3  | 13, 7 => 3  | 13, 8 => 4  | 13, 9 => 4  | 13, _ => 0
  | 14, 0 => 5  | 14, 1 => 14 | 14, 2 => 1  | 14, 5 => 1  | 14, _ => 0
  | 15, 0 => 8  | 15, 1 => 1  | 15, 2 => 15 | 15, 5 => 1  | 15, _ => 0
  | 16, 0 => 6  | 16, 3 => 16 | 16, 4 => 2  | 16, 5 => 2  | 16, _ => 0
  | 17, 0 => 7  | 17, 3 => 2  | 17, 4 => 17 | 17, 5 => 2  | 17, _ => 0
  | 18, 0 => 13 | 18, 1 => 1  | 18, 2 => 1  | 18, 3 => 2  | 18, 4 => 2
  | 18, 5 => 18 | 18, 6 => 3  | 18, 7 => 3  | 18, 8 => 4  | 18, _ => 4
  | 19, 0 => 9  | 19, 5 => 3  | 19, 6 => 19 | 19, 7 => 3  | 19, _ => 0
  | 20, 0 => 11 | 20, 5 => 3  | 20, 6 => 3  | 20, 7 => 20 | 20, _ => 0
  | 21, 0 => 10 | 21, 5 => 4  | 21, 8 => 21 | 21, 9 => 4  | 21, _ => 0
  | 22, 0 => 12 | 22, 5 => 4  | 22, 8 => 4  | 22, 9 => 22 | 22, _ => 0
  | 23, 0 => 23 | 23, 1 => 5  | 23, 2 => 8  | 23, 3 => 6  | 23, 4 => 7
  | 23, 5 => 13 | 23, 6 => 9  | 23, 7 => 11 | 23, 8 => 10 | 23, _ => 12
  | _,  0 => 23 | _,  1 => 14 | _,  2 => 15 | _,  3 => 16 | _,  4 => 17
  | _,  5 => 18 | _,  6 => 19 | _,  7 => 20 | _,  8 => 21 | _,  _ => 22

def allFin {n : ℕ} (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

lemma allFin_iff {n : ℕ} (f : Fin n → Bool) :
    allFin f = true ↔ ∀ i : Fin n, f i = true := by
  simp [allFin]

set_option maxHeartbeats 1600000 in
lemma crosscutSub_inf_maxSub (i : Fin 25) (k : Fin 10) :
    crosscutSub i ⊓ maxSub k = crosscutSub (meetIdx i k) := by
  have hall : allPGL (fun g =>
      let m0 := memMax 0 g; let m1 := memMax 1 g; let m2 := memMax 2 g
      let m3 := memMax 3 g; let m4 := memMax 4 g; let m5 := memMax 5 g
      let m6 := memMax 6 g; let m7 := memMax 7 g; let m8 := memMax 8 g; let m9 := memMax 9 g
      let m : Fin 10 → Bool
        | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4
        | 5 => m5 | 6 => m6 | 7 => m7 | 8 => m8 | 9 => m9
      allFin (fun i : Fin 25 => allFin (fun k : Fin 10 =>
        ((memCrossFrom m i && m k) == memCrossFrom m (meetIdx i k))))) = true := by
    decide
  ext g
  have hg := (allPGL_iff _).mp hall g
  have h1 := (allFin_iff _).mp ((allFin_iff _).mp hg i) k
  have hm_eq : (fun j : Fin 10 => match j with
      | 0 => memMax 0 g | 1 => memMax 1 g | 2 => memMax 2 g | 3 => memMax 3 g | 4 => memMax 4 g
      | 5 => memMax 5 g | 6 => memMax 6 g | 7 => memMax 7 g | 8 => memMax 8 g | 9 => memMax 9 g) =
      (fun j : Fin 10 => memMax j g) := by
    funext j; fin_cases j <;> rfl
  simp only [hm_eq, beq_iff_eq] at h1
  have hmk := congrFun hm_eq k
  rw [hmk] at h1
  simp only [Subgroup.mem_inf, mem_crosscutSub_iff, mem_maxSub_iff, memCross, ← h1, Bool.and_eq_true]

/-- Bitmask encoding of the partial order `crosscutSub i ≤ crosscutSub j`. -/
def leMask : Fin 25 → ℕ
  | 0  => 33554431 | 1  => 17088514 | 2  => 17235972 | 3  => 27011592 | 4  => 31732752
  | 5  => 25182240 | 6  => 25231424 | 7  => 25297024 | 8  => 25198848 | 9  => 25690624
  | 10 => 27264000 | 11 => 26216448 | 12 => 29364224 | 13 => 25436160 | 14 => 16793600
  | 15 => 16809984 | 16 => 16842752 | 17 => 16908288 | 18 => 17039360 | 19 => 17301504
  | 20 => 17825792 | 21 => 18874368 | 22 => 20971520 | 23 => 25165824 | _  => 16777216

def leCross (i j : Fin 25) : Bool := (leMask i >>> j.1) % 2 == 1

/-- 16 explicit separating witnesses verifying `leCross i j = false → ¬ (crosscutSub i ≤ crosscutSub j)`. -/
def sepWitness : Fin 16 → PGL27
  | 0  => ⟨2, 1, 1, 5, by decide, Or.inr rfl⟩
  | 1  => ⟨4, 1, 1, 3, by decide, Or.inr rfl⟩
  | 2  => ⟨0, 1, 1, 0, by decide, Or.inr rfl⟩
  | 3  => ⟨1, 1, 1, 6, by decide, Or.inr rfl⟩
  | 4  => ⟨0, 3, 1, 0, by decide, Or.inr rfl⟩
  | 5  => ⟨1, 1, 1, 3, by decide, Or.inr rfl⟩
  | 6  => ⟨1, 4, 1, 6, by decide, Or.inr rfl⟩
  | 7  => ⟨2, 6, 1, 5, by decide, Or.inr rfl⟩
  | 8  => ⟨1, 1, 1, 2, by decide, Or.inr rfl⟩
  | 9  => ⟨1, 1, 1, 5, by decide, Or.inr rfl⟩
  | 10 => ⟨1, 2, 1, 6, by decide, Or.inr rfl⟩
  | 11 => ⟨1, 5, 1, 6, by decide, Or.inr rfl⟩
  | 12 => ⟨0, 1, 1, 1, by decide, Or.inr rfl⟩
  | 13 => ⟨0, 1, 1, 3, by decide, Or.inr rfl⟩
  | 14 => ⟨0, 1, 1, 4, by decide, Or.inr rfl⟩
  | _  => ⟨0, 1, 1, 6, by decide, Or.inr rfl⟩

set_option maxHeartbeats 1200000 in
lemma crosscutSub_le_iff (i j : Fin 25) : crosscutSub i ≤ crosscutSub j ↔ leCross i j = true := by
  constructor
  · intro hle
    have hsep : ∀ (i j : Fin 25),
        leCross i j = true ∨ ∃ w : Fin 16, memCross i (sepWitness w) = true ∧ memCross j (sepWitness w) = false := by
      decide
    rcases hsep i j with htrue | ⟨w, hw1, hw2⟩
    · exact htrue
    · exfalso
      have hmem : sepWitness w ∈ crosscutSub j := hle ((mem_crosscutSub_iff i _).mpr hw1)
      rw [mem_crosscutSub_iff, hw2] at hmem
      exact Bool.false_ne_true hmem
  · intro hle g hg
    have hall : allPGL (fun g =>
        let m0 := memMax 0 g; let m1 := memMax 1 g; let m2 := memMax 2 g
        let m3 := memMax 3 g; let m4 := memMax 4 g; let m5 := memMax 5 g
        let m6 := memMax 6 g; let m7 := memMax 7 g; let m8 := memMax 8 g; let m9 := memMax 9 g
        let m : Fin 10 → Bool
          | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4
          | 5 => m5 | 6 => m6 | 7 => m7 | 8 => m8 | 9 => m9
        allFin (fun i : Fin 25 => allFin (fun j : Fin 25 =>
          !(leCross i j) || !(memCrossFrom m i) || memCrossFrom m j))) = true := by
      decide
    have hg' := (allPGL_iff _).mp hall g
    have h1 := (allFin_iff _).mp ((allFin_iff _).mp hg' i) j
    have hm_eq : (fun k : Fin 10 => match k with
        | 0 => memMax 0 g | 1 => memMax 1 g | 2 => memMax 2 g | 3 => memMax 3 g | 4 => memMax 4 g
        | 5 => memMax 5 g | 6 => memMax 6 g | 7 => memMax 7 g | 8 => memMax 8 g | 9 => memMax 9 g) =
        (fun k : Fin 10 => memMax k g) := by
      funext k; fin_cases k <;> rfl
    simp only [hm_eq, hle, Bool.not_true, Bool.false_or] at h1
    rw [mem_crosscutSub_iff] at hg ⊢
    change memCrossFrom (fun k => memMax k g) i = true at hg
    simpa [memCross, hg] using h1

lemma crosscutSub_injective : Function.Injective crosscutSub := by
  intro i j hij
  have h1 : leCross i j = true := (crosscutSub_le_iff i j).mp (le_of_eq hij)
  have h2 : leCross j i = true := (crosscutSub_le_iff j i).mp (le_of_eq hij.symm)
  have hanti : ∀ (a b : Fin 25), leCross a b = true → leCross b a = true → a = b := by decide
  exact hanti i j h1 h2

lemma leCross_imp_le (i j : Fin 25) (h : leCross i j = true) : i.1 ≤ j.1 := by
  revert i j h; decide

/-! ### 2. Every Closed Subgroup Above `HSub` Lies in `range crosscutSub` -/

open Classical in
/-- The `Finset` of the 10 maximal subgroups containing `HSub`. -/
noncomputable def maxSet : Finset (Subgroup PGL27) :=
  Finset.univ.image maxSub

lemma clMax_mem_range_crosscutSub (K : Subgroup PGL27) :
    ∃ i : Fin 25, clMax maxSet K = crosscutSub i := by
  classical
  unfold clMax
  have hsub : maxSet.filter (fun m => K ≤ m) ⊆ maxSet := Finset.filter_subset _ _
  generalize maxSet.filter (fun m => K ≤ m) = S at hsub ⊢
  induction S using Finset.induction_on with
  | empty => exact ⟨24, by simp [crosscutSub]⟩
  | insert m S hm ih =>
    have hm_in : m ∈ maxSet := hsub (Finset.mem_insert_self m S)
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm_in
    obtain ⟨i, hi⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) hsub)
    refine ⟨meetIdx i k, ?_⟩
    rw [Finset.inf_insert, id_eq, hi, inf_comm, crosscutSub_inf_maxSub]

lemma muTop_ne_zero_mem_range {K : Subgroup PGL27} (hHK : PGL27.HSub ≤ K) (hmu : muTop K ≠ 0) :
    ∃ i : Fin 25, K = crosscutSub i := by
  classical
  have hM_lt : ∀ m ∈ maxSet, m < ⊤ := by
    intro m hm
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact maxSub_lt_top k
  have hcover : ∀ L : Subgroup PGL27, PGL27.HSub ≤ L → L < ⊤ → ∃ m ∈ maxSet, L ≤ m := by
    intro L hHL hLlt
    obtain ⟨k, hk⟩ := exists_le_maxSub L hHL hLlt
    exact ⟨maxSub k, Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩, hk⟩
  have hnotlt : ¬ (K < clMax maxSet K) := fun hlt =>
    hmu (crosscut_muTop_eq_zero PGL27.HSub maxSet hM_lt hcover K hHK hlt)
  have heq : K = clMax maxSet K := eq_of_le_of_not_lt (le_clMax maxSet K) hnotlt
  rw [heq]
  exact clMax_mem_range_crosscutSub K

/-! ### 3. Exact Values of `muTop`, `finrank sgnRep`, and `finrank stRep` on `crosscutSub` -/

def muVal : Fin 25 → ℤ
  | 0  => -4 | 1  => 2  | 2  => 2  | 3  => 0  | 4  => 0
  | 5  => 1  | 6  => 1  | 7  => 1  | 8  => 1  | 9  => 1
  | 10 => 1  | 11 => 1  | 12 => 1  | 13 => 1  | 14 => -1
  | 15 => -1 | 16 => -1 | 17 => -1 | 18 => -1 | 19 => -1
  | 20 => -1 | 21 => -1 | 22 => -1 | 23 => -1 | _  => 1

lemma muVal_rec : ∀ i : Fin 25, i.1 < 24 →
    ∑ j ∈ Finset.univ.filter (fun j : Fin 25 => leCross i j = true), muVal j = 0 := by
  decide

lemma muTop_crosscutSub (i : Fin 25) : muTop (crosscutSub i) = muVal i := by
  classical
  let _ : Fintype (Subgroup PGL27) := Fintype.ofFinite _
  suffices h : ∀ (d : ℕ) (i : Fin 25), 24 - i.1 = d → muTop (crosscutSub i) = muVal i by
    exact h (24 - i.1) i rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i hd
    by_cases hi24 : i.1 = 24
    · have hi : i = 24 := Fin.ext hi24
      subst hi
      change muTop (⊤ : Subgroup PGL27) = 1
      exact muTop_top
    · have hilt : i.1 < 24 := by omega
      have hC_lt : crosscutSub i < ⊤ := by
        apply lt_top_iff_ne_top.mpr
        intro htop
        have h24 : crosscutSub i = crosscutSub 24 := htop
        exact hi24 (congrArg Fin.val (crosscutSub_injective h24))
      have hsum0 : ∑ L ∈ Finset.univ.filter (fun L : Subgroup PGL27 => crosscutSub i ≤ L), muTop L = 0 :=
        sum_muTop_ge (crosscutSub i) hC_lt
      let J : Finset (Fin 25) := Finset.univ.filter (fun j : Fin 25 => leCross i j = true)
      have hsub : J.image crosscutSub ⊆
          Finset.univ.filter (fun L : Subgroup PGL27 => crosscutSub i ≤ L) := by
        intro L hL
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hL
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (crosscutSub_le_iff i j).mpr (Finset.mem_filter.mp hj).2⟩
      have hzero : ∀ L ∈ Finset.univ.filter (fun L : Subgroup PGL27 => crosscutSub i ≤ L),
          L ∉ J.image crosscutSub → muTop L = 0 := by
        intro L hL hnot
        by_contra hmu
        have hCiL : crosscutSub i ≤ L := (Finset.mem_filter.mp hL).2
        obtain ⟨j, rfl⟩ := muTop_ne_zero_mem_range (le_trans (HSub_le_crosscutSub i) hCiL) hmu
        exact hnot (Finset.mem_image.mpr ⟨j,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (crosscutSub_le_iff i j).mp hCiL⟩, rfl⟩)
      have hsum_img : ∑ j ∈ J, muTop (crosscutSub j) = 0 := by
        rw [← Finset.sum_image (f := muTop) (g := crosscutSub) (fun a _ b _ h => crosscutSub_injective h)]
        rw [Finset.sum_subset hsub hzero]
        exact hsum0
      have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (crosscutSub_le_iff i i).mp le_rfl⟩
      have hsplit1 : ∑ j ∈ J, muTop (crosscutSub j) =
          muTop (crosscutSub i) + ∑ j ∈ J.erase i, muTop (crosscutSub j) :=
        (Finset.add_sum_erase J (fun j => muTop (crosscutSub j)) hiJ).symm
      have hsplit2 : ∑ j ∈ J, muVal j = muVal i + ∑ j ∈ J.erase i, muVal j :=
        (Finset.add_sum_erase J muVal hiJ).symm
      have herase : ∑ j ∈ J.erase i, muTop (crosscutSub j) = ∑ j ∈ J.erase i, muVal j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have hle : i.1 ≤ j.1 := leCross_imp_le i j (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        have hlt : i.1 < j.1 := lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
        exact ih (24 - j.1) (by omega) j rfl
      have hrec0 : ∑ j ∈ J, muVal j = 0 := muVal_rec i hilt
      rw [hsplit1, herase] at hsum_img
      rw [hsplit2] at hrec0
      linarith

def dSgnVal : Fin 25 → ℤ
  | 0  => 1 | 1  => 0 | 2  => 0 | 3  => 1 | 4  => 1
  | 5  => 1 | 6  => 1 | 7  => 1 | 8  => 1 | 9  => 1
  | 10 => 1 | 11 => 1 | 12 => 1 | 13 => 1 | 14 => 0
  | 15 => 0 | 16 => 0 | 17 => 0 | 18 => 0 | 19 => 0
  | 20 => 0 | 21 => 0 | 22 => 0 | 23 => 1 | _  => 0

lemma finrank_sgnRep_crosscutSub (i : Fin 25) :
    (Module.finrank ℂ (Representation.invariants (sgnRep.comp (crosscutSub i).subtype)) : ℤ) =
      dSgnVal i := by
  classical
  rw [finrank_invariants_sgnRep]
  have hle_iff : crosscutSub i ≤ PSL ↔ leCross i 23 = true := crosscutSub_le_iff i 23
  have hval : ∀ j : Fin 25, (if leCross j 23 = true then (1 : ℤ) else 0) = dSgnVal j := by decide
  rw [← hval i]
  by_cases h : crosscutSub i ≤ PSL
  · simp [h, hle_iff.mp h]
  · simp [h, mt hle_iff.mpr h]

def dStVal : Fin 25 → ℕ
  | 0  => 3 | 1  => 2 | 2  => 2 | 3  => 1 | 4  => 1
  | 5  => 1 | 6  => 1 | 7  => 1 | 8  => 1 | 9  => 0
  | 10 => 0 | 11 => 0 | 12 => 0 | 13 => 0 | 14 => 1
  | 15 => 1 | 16 => 1 | 17 => 1 | 18 => 0 | 19 => 0
  | 20 => 0 | 21 => 0 | 22 => 0 | 23 => 0 | _  => 0

set_option maxHeartbeats 1200000 in
lemma burnside_crosscutSub (i : Fin 25) :
    sumPGL (fun g => if memCross i g then fixCount g else 0) =
      (dStVal i + 1) * sumPGL (fun g => if memCross i g then 1 else 0) := by
  revert i; decide

lemma finrank_stRep_crosscutSub (i : Fin 25) :
    (Module.finrank ℂ (Representation.invariants (stRep.comp (crosscutSub i).subtype)) : ℤ) =
      (dStVal i : ℤ) := by
  have hburn := finrank_invariants_stRep_mul_card (crosscutSub i)
  have hcard : Fintype.card (crosscutSub i) =
      sumPGL (fun g => if memCross i g then 1 else 0) := by
    rw [Fintype.card_subtype, card_filter_PGL27]
    congr 1; ext g
    simp [mem_crosscutSub_iff]
  have hsum : ∑ k : crosscutSub i, fixCount k.1 =
      sumPGL (fun g => if memCross i g then fixCount g else 0) := by
    rw [← sum_PGL27]
    have h1 := sum_subtype_ite (fun g : PGL27 => g ∈ crosscutSub i) (fun k => fixCount k.1)
    rw [h1]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [mem_crosscutSub_iff]
  rw [hcard, hsum, burnside_crosscutSub i] at hburn
  have hpos : 0 < sumPGL (fun g => if memCross i g then 1 else 0) := by
    rw [← hcard]; exact Fintype.card_pos
  have hnat : Module.finrank ℂ (Representation.invariants (stRep.comp (crosscutSub i).subtype)) =
      dStVal i := by
    have hmul := Nat.eq_of_mul_eq_mul_right hpos hburn
    omega
  exact_mod_cast hnat

/-! ## MO280126/Main.lean -/

lemma chiRep_eq_sum_crosscutSub {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ PGL27 V) :
    OMA.S_mo_280126.chiRep ρ PGL27.HSub =
      - ∑ i : Fin 25,
          muVal i * (Module.finrank ℂ (Representation.invariants (ρ.comp (crosscutSub i).subtype)) : ℤ) := by
  classical
  let _ : Fintype (Subgroup PGL27) := Fintype.ofFinite _
  unfold OMA.S_mo_280126.chiRep
  congr 1
  have hsub : Finset.univ.image crosscutSub ⊆
      Finset.univ.filter (fun K : Subgroup PGL27 => PGL27.HSub ≤ K) := by
    intro K hK
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hK
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, HSub_le_crosscutSub i⟩
  have hzero : ∀ K ∈ Finset.univ.filter (fun K : Subgroup PGL27 => PGL27.HSub ≤ K),
      K ∉ Finset.univ.image crosscutSub →
      OMA.S_mo_280126.mob K ⊤ *
        (Module.finrank ℂ (Representation.invariants (ρ.comp K.subtype)) : ℤ) = 0 := by
    intro K hK hnot
    have hmu0 : muTop K = 0 := by
      by_contra hne
      obtain ⟨i, rfl⟩ := muTop_ne_zero_mem_range (Finset.mem_filter.mp hK).2 hne
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    change muTop K * _ = 0
    rw [hmu0, zero_mul]
  rw [← Finset.sum_subset hsub hzero]
  rw [Finset.sum_image (fun a _ b _ h => crosscutSub_injective h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change muTop (crosscutSub i) * _ = muVal i * _
  rw [muTop_crosscutSub i]

lemma chiRep_sgnRep : OMA.S_mo_280126.chiRep sgnRep PGL27.HSub = -4 := by
  rw [chiRep_eq_sum_crosscutSub]
  simp_rw [finrank_sgnRep_crosscutSub]
  decide

lemma chiRep_stRep : OMA.S_mo_280126.chiRep stRep PGL27.HSub = 4 := by
  rw [chiRep_eq_sum_crosscutSub]
  simp_rw [finrank_stRep_crosscutSub]
  decide

theorem disproof_main : ¬ (type_of% @OMA.S_mo_280126.main) := by
  intro h
  have hsign := (h PGL27 PGL27.HSub).2
  have hfd_V0 : FiniteDimensional ℂ V0 := FiniteDimensional.finiteDimensional_submodule _
  have hprod := @hsign ℂ _ _ inferInstance sgnRep sgnRep_isIrreducible
    V0 _ _ hfd_V0 stRep stRep_isIrreducible
  rw [chiRep_sgnRep, chiRep_stRep] at hprod
  omega

end MO280126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280126.main) :=
  MO280126.disproof_main
