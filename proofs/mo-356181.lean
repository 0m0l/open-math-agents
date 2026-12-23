import OMAStatements.S_mo_356181
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod

open OMA.S_mo_356181

namespace OMA.P_mo_356181

theorem local_iff (R : Type) [Ring R] (J : R → Prop)
    (hJ : IsTwoSidedIdeal J) (h1 : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
  constructor
  · intro h r hr
    let L : R → Prop := fun x => ∃ a : R, a * r = x
    let P : R → Prop := fun x => ∃ a : R, r * a = x
    have hL : IsLeftIdeal L := by
      refine ⟨⟨0, zero_mul r⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, add_mul a b r⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, neg_mul a r⟩
      · rintro b _ ⟨a, rfl⟩
        exact ⟨b * a, mul_assoc b a r⟩
    have hP : IsRightIdeal P := by
      refine ⟨⟨0, mul_zero r⟩, ?_, ?_, ?_⟩
      · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, mul_add r a b⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨-a, mul_neg r a⟩
      · rintro b _ ⟨a, rfl⟩
        exact ⟨a * b, (mul_assoc r a b).symm⟩
    classical
    have hl : L 1 := by
      by_contra hn
      exact hr (h.2.2.1 L hL hn r ⟨1, one_mul r⟩)
    have hp : P 1 := by
      by_contra hn
      exact hr (h.2.2.2 P hP hn r ⟨1, mul_one r⟩)
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hp
    have hab : a = b := by
      calc
        a = a * (r * b) := by rw [hb, mul_one]
        _ = b := by rw [← mul_assoc, ha, one_mul]
    exact ⟨b, hb, hab ▸ ha⟩
  · intro h
    refine ⟨hJ, h1, ?_, ?_⟩
    · intro I hI hI1 r hir
      by_contra hr
      obtain ⟨s, _, hs⟩ := h r hr
      exact hI1 (hs ▸ hI.2.2.2 s r hir)
    · intro I hI hI1 r hir
      by_contra hr
      obtain ⟨s, hs, _⟩ := h r hr
      exact hI1 (hs ▸ hI.2.2.2 s r hir)

abbrev C := ZMod 2 × ZMod 2

def prod (a b : C) : C :=
  (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)

def twist (a : C) : C := (a.1 + a.2, a.2)

def D := C × C

instance : Fintype D := inferInstanceAs (Fintype (C × C))
instance : DecidableEq D := inferInstanceAs (DecidableEq (C × C))

set_option maxHeartbeats 0 in
instance : Ring D := by
  letI : Add D := inferInstanceAs (Add (C × C))
  letI : Zero D := inferInstanceAs (Zero (C × C))
  letI : Neg D := inferInstanceAs (Neg (C × C))
  letI : One D := ⟨((1, 0), (0, 0))⟩
  letI : Mul D := ⟨fun a b => (prod a.1 b.1, prod a.1 b.2 + prod a.2 (twist b.1))⟩
  exact Ring.ofMinimalAxioms (fun (a b c : C × C) => add_assoc a b c)
    (fun (a : C × C) => zero_add a) (fun (a : C × C) => neg_add_cancel a)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

def J (x : D) : Prop := x.1 = 0

instance (x : D) : Decidable (J x) := inferInstanceAs (Decidable (x.1 = 0))

def e : D := ((0, 0), (1, 0))

def w : D := ((0, 1), (0, 0))

set_option maxHeartbeats 0 in
theorem example_exists :
    IsUniqueMaxIdeal J ∧ IsUniqueMinIdeal J ∧
    (∃ fL : D → D, IsLeftQuotIso J J fL) ∧
    (∃ fR : D → D, IsRightQuotIso J J fR) ∧
    ¬ ∃ fBi : D → D, IsBimoduleQuotIso J J fBi := by
  have hJ : IsTwoSidedIdeal J := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel
  have h1 : ¬ J 1 := by decide +kernel
  have hu : ∀ r : D, ¬ J r → ∃ s : D, r * s = 1 ∧ s * r = 1 := by decide +kernel
  have hl : ∀ x s : D, x ≠ 0 → J s → ∃ a : D, a * x = s := by decide +kernel
  have hr : ∀ x s : D, x ≠ 0 → J s → ∃ a : D, x * a = s := by decide +kernel
  refine ⟨(local_iff D J hJ h1).2 hu, ?_, ?_, ?_, ?_⟩
  · refine ⟨hJ, ⟨e, by decide +kernel, by decide +kernel⟩, ?_, ?_⟩
    · rintro I hI ⟨x, hx, hx0⟩ s hs
      obtain ⟨a, rfl⟩ := hl x s hx0 hs
      exact hI.2.2.2 a x hx
    · rintro I hI ⟨x, hx, hx0⟩ s hs
      obtain ⟨a, rfl⟩ := hr x s hx0 hs
      exact hI.2.2.2 a x hx
  · refine ⟨(· * e), ?_, fun a b => add_mul a b e, fun r x => mul_assoc r x e, ?_, ?_⟩
    all_goals decide +kernel
  · refine ⟨(e * ·), ?_, fun a b => mul_add e a b, fun r x => (mul_assoc e x r).symm, ?_, ?_⟩
    all_goals decide +kernel
  · rintro ⟨f, hL, hR⟩
    have hc : w * f 1 = f 1 * w := by
      rw [← hL.2.2.1 w 1, ← hR.2.2.1 w 1, mul_one, one_mul]
    have hz : ∀ z : D, J z → w * z = z * w → z = 0 := by decide +kernel
    exact h1 ((hL.2.2.2.1 1).1 (hz (f 1) (hL.1 1) hc))

end OMA.P_mo_356181

open OMA.P_mo_356181

theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  refine ⟨local_iff, ?_, ⟨D, inferInstance, J, example_exists⟩⟩
  intro A _ J S f h
  refine ⟨h, h.1, h.2.1, ?_, h.2.2.2⟩
  intro r x
  rw [mul_comm x r, h.2.2.1, mul_comm]
