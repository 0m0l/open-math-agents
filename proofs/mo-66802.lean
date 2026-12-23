import OMAStatements.S_mo_66802
import Mathlib

-- Disproof: over F4 (built here as ZMod 2 adjoin w, w^2 = w + 1) with trace t = 0, all 48 elliptic
-- curves with 5 points are isomorphic to y^2 + y = x^3 + x (exhaustive check), so R = 1, while the
-- integer matrices !![0, -4; 1, 0] and !![0, -2; 2, 0] (trace 0, det 4) are not SL_2(Z)-conjugate
-- (only the second is scalar mod 2), so S is not 1.
-- Credit: @t1c1
-- Author: Thomas Ciszek


namespace OMA.P_mo_66802
open OMA.S_mo_66802 Polynomial

/-- The field with four elements, as `a + b w` with `w ^ 2 = w + 1` and `a, b` in `ZMod 2`. -/
structure F4 where
  a : ZMod 2
  b : ZMod 2
deriving DecidableEq, Fintype

namespace F4

instance : Zero F4 := ⟨⟨0, 0⟩⟩
instance : One F4 := ⟨⟨1, 0⟩⟩
instance : Add F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Neg F4 := ⟨fun x => x⟩
instance : Sub F4 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul F4 := ⟨fun x y => ⟨x.a * y.a + x.b * y.b, x.a * y.b + x.b * y.a + x.b * y.b⟩⟩
instance : Inv F4 := ⟨fun x => ⟨x.a + x.b, x.b⟩⟩

lemma inv_check : ∀ x : F4, x ≠ 0 → x * x⁻¹ = 1 := by decide

instance : CommRing F4 where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  left_distrib := by decide
  right_distrib := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide
  neg_add_cancel := by decide
  sub_eq_add_neg := by decide
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Field F4 where
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel := inv_check
  inv_zero := by decide
  nnqsmul := _
  qsmul := _

end F4

lemma card_F4 : Nat.card F4 = 4 := by
  rw [Nat.card_eq_fintype_card]; decide

/-- Affine point count, computably. -/
def cntA (W : WeierstrassCurve F4) : ℕ :=
  (Finset.univ.filter (fun p : F4 × F4 => p.2 ^ 2 + W.a₁ * p.1 * p.2 + W.a₃ * p.2 =
    p.1 ^ 3 + W.a₂ * p.1 ^ 2 + W.a₄ * p.1 + W.a₆)).card

lemma card_eq (W : WeierstrassCurve F4) :
    Nat.card {p : F4 × F4 // W.toAffine.Equation p.1 p.2} = cntA W := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold cntA
  congr 1
  ext p
  simp [WeierstrassCurve.Affine.equation_iff]

/-- Curve from a coefficient tuple. -/
def toW (c : F4 × F4 × F4 × F4 × F4) : WeierstrassCurve F4 := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2⟩

/-- A unit from a field element (`1` for `0`, never used there). -/
def unitOf (x : F4) : F4ˣ := if h : x = 0 then 1 else Units.mk0 x h

/-- Change of variables from `(u, r, s, t)`. -/
def toC (d : F4 × F4 × F4 × F4) : WeierstrassCurve.VariableChange F4 := ⟨unitOf d.1, d.2.1, d.2.2.1, d.2.2.2⟩

/-- The base curve `y ^ 2 + y = x ^ 3 + x` over `F4`, with five points. -/
def W0 : WeierstrassCurve F4 := ⟨0, 0, 1, 1, 0⟩

def tab : List ((F4 × F4 × F4 × F4 × F4) × (F4 × F4 × F4 × F4)) := [
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩), (⟨0, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨1, 1⟩), (⟨0, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨0, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩), (⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩), (⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 1⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 0⟩)),
  ((⟨0, 0⟩, ⟨1, 1⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 1⟩), (⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩, ⟨0, 1⟩))]

lemma tab_ok : ∀ p ∈ tab, (toC p.2 • toW p.1).a₁ = W0.a₁ ∧ (toC p.2 • toW p.1).a₂ = W0.a₂ ∧
    (toC p.2 • toW p.1).a₃ = W0.a₃ ∧ (toC p.2 • toW p.1).a₄ = W0.a₄ ∧ (toC p.2 • toW p.1).a₆ = W0.a₆ := by
  intro p hp
  simp only [tab, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

lemma sl : ∀ a1 a2 a3 a4 a6 : F4, (⟨a1, a2, a3, a4, a6⟩ : WeierstrassCurve F4).Δ ≠ 0 →
    cntA ⟨a1, a2, a3, a4, a6⟩ = 4 → (a1, a2, a3, a4, a6) ∈ tab.map Prod.fst := by
  decide +kernel

lemma iso_W0 (W : WeierstrassCurve F4) (hΔ : W.Δ ≠ 0) (hc : cntA W = 4) :
    ∃ C : WeierstrassCurve.VariableChange F4, C • W = W0 := by
  obtain ⟨a1, a2, a3, a4, a6⟩ := W
  obtain ⟨p, hp, hpc⟩ := List.mem_map.1 (sl a1 a2 a3 a4 a6 hΔ hc)
  obtain ⟨h1, h2, h3, h4, h6⟩ := tab_ok p hp
  have e : (⟨a1, a2, a3, a4, a6⟩ : WeierstrassCurve F4) = toW p.1 := by rw [hpc]; rfl
  rw [e]
  exact ⟨toC p.2, WeierstrassCurve.ext h1 h2 h3 h4 h6⟩

lemma inClass_iff (W : WeierstrassCurve F4) : InClass F4 0 W ↔ W.Δ ≠ 0 ∧ cntA W = 4 := by
  unfold InClass numPoints
  rw [card_eq, card_F4, isUnit_iff_ne_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by push_cast at h2; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [h2]; norm_num⟩

lemma W0_mem : InClass F4 0 W0 := (inClass_iff W0).2 ⟨by decide, by decide⟩

lemma R_eq_one : R F4 0 = 1 := by
  let w0 : {W : WeierstrassCurve F4 // InClass F4 0 W} := ⟨W0, W0_mem⟩
  have hall : ∀ x : Quot (fun W W' : {W : WeierstrassCurve F4 // InClass F4 0 W} =>
      KIso W.1 W'.1), x = Quot.mk _ w0 := by
    intro x
    induction x using Quot.ind with
    | mk W =>
      obtain ⟨hΔ, hc⟩ := (inClass_iff W.1).1 W.2
      exact Quot.sound (iso_W0 W.1 hΔ hc)
  unfold R
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun x y => (hall x).trans (hall y).symm⟩, ⟨Quot.mk _ w0⟩⟩

/-- Scalar modulo 2: off-diagonal entries and the difference of diagonal entries are even. -/
def Ev (m : Matrix (Fin 2) (Fin 2) ℤ) : Prop := 2 ∣ m 0 1 ∧ 2 ∣ m 1 0 ∧ 2 ∣ (m 0 0 - m 1 1)

lemma coe_mul_inv (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    (g : Matrix (Fin 2) (Fin 2) ℤ) * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma coe_inv_mul (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
      (g : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]

lemma ev_conj (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (m : Matrix (Fin 2) (Fin 2) ℤ)
    (hm : Ev m) : Ev ((g : Matrix (Fin 2) (Fin 2) ℤ) * m *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ)) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩ := hm
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  set p := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0
  set q := (g : Matrix (Fin 2) (Fin 2) ℤ) 0 1
  set r := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0
  set s := (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1
  refine ⟨⟨-(p * q) * z - q ^ 2 * y + p ^ 2 * x, ?_⟩, ⟨r * s * z + s ^ 2 * y - r ^ 2 * x, ?_⟩,
    ⟨(p * s + q * r) * z + 2 * q * s * y - 2 * p * r * x, ?_⟩⟩
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (-(p * q)) * hz - q ^ 2 * hy + p ^ 2 * hx
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination r * s * hz + s ^ 2 * hy - r ^ 2 * hx
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    linear_combination (p * s + q * r) * hz + 2 * q * s * hy - 2 * p * r * hx

lemma ev_iff (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (a b : Matrix (Fin 2) (Fin 2) ℤ)
    (h : (g : Matrix (Fin 2) (Fin 2) ℤ) * a *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) = b) :
    Ev a ↔ Ev b := by
  constructor
  · intro ha
    rw [← h]
    exact ev_conj g a ha
  · intro hb
    have ha : a = ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * b *
        (((g⁻¹)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) := by
      rw [inv_inv, ← h]
      calc a = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            (g : Matrix (Fin 2) (Fin 2) ℤ)) * a *
            (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) *
            (g : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [coe_inv_mul]; simp
        _ = _ := by simp only [Matrix.mul_assoc]
    rw [ha]
    exact ev_conj g⁻¹ b hb

/-- First matrix: trace 0, determinant 4, bottom-left 1 (not scalar mod 2). -/
def m1 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -4; 1, 0]
/-- Second matrix: trace 0, determinant 4, bottom-left 2 (scalar mod 2). -/
def m2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, -2; 2, 0]

lemma hm1 : m1.charpoly = X ^ 2 - C (0 : ℤ) * X + C (((4 : ℕ) : ℤ)) ∧ 0 < m1 1 0 := by
  refine ⟨?_, by simp [m1]⟩
  rw [Matrix.charpoly_fin_two]
  simp [m1, Matrix.trace_fin_two, Matrix.det_fin_two]

lemma hm2 : m2.charpoly = X ^ 2 - C (0 : ℤ) * X + C (((4 : ℕ) : ℤ)) ∧ 0 < m2 1 0 := by
  refine ⟨?_, by simp [m2]⟩
  rw [Matrix.charpoly_fin_two]
  simp [m2, Matrix.trace_fin_two, Matrix.det_fin_two]

lemma S_ne_one : S ((4 : ℕ) : ℤ) 0 ≠ 1 := by
  intro hS
  unfold S at hS
  rw [Nat.card_eq_one_iff_unique] at hS
  obtain ⟨hsub, -⟩ := hS
  have e := hsub.elim (Quot.mk _ ⟨m1, hm1⟩) (Quot.mk _ ⟨m2, hm2⟩)
  have e2 := congrArg (Quot.lift (fun m : {m : Matrix (Fin 2) (Fin 2) ℤ //
      m.charpoly = X ^ 2 - C (0 : ℤ) * X + C (((4 : ℕ) : ℤ)) ∧ 0 < m 1 0} => Ev m.1)
    (fun a b hab => by
      obtain ⟨g, hg⟩ := hab
      exact propext (ev_iff g a.1 b.1 hg))) e
  simp only at e2
  have h2 : Ev m2 := ⟨⟨-1, by simp [m2]⟩, ⟨1, by simp [m2]⟩, ⟨0, by simp [m2]⟩⟩
  have h1 : ¬ Ev m1 := by
    rintro ⟨-, h, -⟩
    simp [m1] at h
  exact h1 (e2 ▸ h2)

theorem solution : ¬ (∀ (k : Type) [Field k] [Finite k] (t : ℤ), t ^ 2 ≠ 4 * (Nat.card k : ℤ) →
    (∃ W : WeierstrassCurve k, InClass k t W) → R k t = S (Nat.card k) t) := by
  intro h
  have hne : (0 : ℤ) ^ 2 ≠ 4 * (Nat.card F4 : ℤ) := by rw [card_F4]; norm_num
  have e := h F4 0 hne ⟨W0, W0_mem⟩
  rw [R_eq_one, card_F4] at e
  exact S_ne_one e.symm

end OMA.P_mo_66802

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_66802.main) := OMA.P_mo_66802.solution
