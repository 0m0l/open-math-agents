import OMAStatements.S_mo_356181
import Mathlib

open OMA.S_mo_356181

namespace OMA.P_mo_356181

theorem local_iff (R : Type) [Ring R] (J : R → Prop)
    (hJ : IsTwoSidedIdeal J) (h1 : ¬ J 1) :
    IsUniqueMaxIdeal J ↔ ∀ r : R, ¬ J r → ∃ s : R, r * s = 1 ∧ s * r = 1 := by
  constructor
  · intro h r hr
    obtain ⟨a, ha⟩ : ∃ a, a * r = 1 := by
      by_contra hn
      exact hr (h.2.2.1 (· ∈ Ideal.span {r})
        ⟨zero_mem _, fun _ _ => add_mem, fun _ => neg_mem, Ideal.mul_mem_left _⟩
        (mt Ideal.mem_span_singleton'.1 hn) r (Ideal.mem_span_singleton_self r))
    obtain ⟨b, hb⟩ : ∃ b, r * b = 1 := by
      by_contra hn
      exact hr (h.2.2.2 (· ∈ Submodule.span Rᵐᵒᵖ {r})
        ⟨zero_mem _, fun _ _ => add_mem, fun _ => neg_mem,
          fun a _ => Submodule.smul_mem _ (MulOpposite.op a)⟩
        (fun h1 => let ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1; hn ⟨a.unop, ha⟩)
        r (Submodule.mem_span_singleton_self r))
    exact ⟨b, hb, left_inv_eq_right_inv ha hb ▸ ha⟩
  · intro h
    refine ⟨hJ, h1, fun I hI hI1 r hir => ?_, fun I hI hI1 r hir => ?_⟩ <;> by_contra hr <;>
      obtain ⟨s, hs, ht⟩ := h r hr
    exacts [hI1 (ht ▸ hI.2.2.2 s r hir), hI1 (hs ▸ hI.2.2.2 s r hir)]

abbrev C := QuadraticAlgebra (ZMod 2) 1 1

instance : Fintype C := .ofEquiv _ (QuadraticAlgebra.equivProd 1 1).symm

def D := C × C
deriving AddCommGroup, Fintype, DecidableEq

instance : One D := ⟨(1, 0)⟩
instance : Mul D := ⟨fun a b => (a.1 * b.1, a.1 * b.2 + a.2 * star b.1)⟩

instance : Ring D := by
  have f : ∀ a b : D, (a * b).1 = a.1 * b.1 := fun _ _ => rfl
  have s : ∀ a b : D, (a * b).2 = a.1 * b.2 + a.2 * star b.1 := fun _ _ => rfl
  have p : ∀ a b : D, (a + b).1 = a.1 + b.1 := fun _ _ => rfl
  have q : ∀ a b : D, (a + b).2 = a.2 + b.2 := fun _ _ => rfl
  refine .ofMinimalAxioms add_assoc zero_add neg_add_cancel ?_ (by decide) (by decide) ?_ ?_ <;>
    intros <;> refine Prod.ext ?_ ?_ <;> simp only [f, s, p, q, star_mul', star_add] <;> ring

abbrev J (x : D) : Prop := x.1 = 0

end OMA.P_mo_356181

open OMA.P_mo_356181

theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  have hJ : IsTwoSidedIdeal J := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> decide +kernel
  have h1 : ¬ J 1 := by decide
  have hl : ∀ x s : D, x ≠ 0 → J s → ∃ a : D, a * x = s := by decide +kernel
  have hr : ∀ x s : D, x ≠ 0 → J s → ∃ a : D, x * a = s := by decide +kernel
  let e : D := (0, 1)
  refine ⟨local_iff, fun A _ J S f h => ⟨h, h.1, h.2.1,
      fun r x => by rw [mul_comm x r, h.2.2.1, mul_comm], h.2.2.2⟩,
    D, inferInstanceAs (Ring D), J, (local_iff D J hJ h1).2 (by decide +kernel),
    ⟨hJ, ⟨e, rfl, fun h => one_ne_zero (congrArg Prod.snd h : (1 : C) = 0)⟩, ?_, ?_⟩,
    ⟨(· * e), by decide +kernel, fun a b => add_mul a b e, fun r x => mul_assoc r x e,
      by decide +kernel⟩,
    ⟨(e * ·), by decide +kernel, fun a b => mul_add e a b, fun r x => (mul_assoc e x r).symm,
      by decide +kernel⟩, ?_⟩
  · rintro I hI ⟨x, hx, hx0⟩ s hs
    obtain ⟨a, rfl⟩ := hl x s hx0 hs
    exact hI.2.2.2 a x hx
  · rintro I hI ⟨x, hx, hx0⟩ s hs
    obtain ⟨a, rfl⟩ := hr x s hx0 hs
    exact hI.2.2.2 a x hx
  · rintro ⟨f, hL, hR⟩
    let w : D := (⟨0, 1⟩, 0)
    have hc : w * f 1 = f 1 * w := by
      rw [← hL.2.2.1 w 1, ← hR.2.2.1 w 1, mul_one, one_mul]
    have hz : ∀ z : D, J z → w * z = z * w → z = 0 := by decide +kernel
    exact h1 ((hL.2.2.2.1 1).1 (hz (f 1) (hL.1 1) hc))
