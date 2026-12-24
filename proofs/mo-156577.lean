import OMAStatements.S_mo_156577
import Mathlib
namespace OMA.P_mo_156577
open OMA.S_mo_156577

def f2 : Field2 where
  K := ZMod 2
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  zero_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide
  inv_exists := by decide
  mul_eq_zero := by decide

variable (k : Field2)

theorem add_zero' (a : k.K) : k.add a k.zero = a := by rw [k.add_comm, k.zero_add]
theorem mul_zero' (a : k.K) : k.mul a k.zero = k.zero := by rw [k.mul_comm, k.zero_mul]
theorem eq_of_add {a b : k.K} (h : k.add a b = k.zero) : a = b := by
  have : k.add (k.add a b) b = a := by rw [k.add_assoc, k.add_self, add_zero']
  rw [← this, h, k.zero_add]
theorem mul_self_zero {a : k.K} (h : k.mul a a = k.zero) : a = k.zero := by
  rcases k.mul_eq_zero a a h with h | h <;> exact h

theorem jet_eq {a b : Jet k} (h : plus k a b = (k.zero, k.zero)) : a = b := by
  simp only [plus, Prod.mk.injEq] at h
  exact Prod.ext (eq_of_add k h.1) (eq_of_add k h.2)

theorem onE_iff (p : Point k) : onE k p → p.2 = (k.zero, k.zero) := by
  intro h
  simp only [onE, plus, times, Prod.mk.injEq, k.zero_mul, add_zero'] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, mul_zero', add_zero'] at h2
  exact Prod.ext h1 h2

theorem onD_iff (p : Point k) : onD k p → p.2 = (k.zero, k.zero) := by
  intro h
  simp only [onD, plus, times, Prod.mk.injEq, k.zero_mul, add_zero'] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, k.zero_mul, add_zero'] at h2
  exact Prod.ext h1 h2

theorem invD_eq (p q : Point k) (h : invD k p q) : p = q := by
  obtain ⟨hp, -, h1, h2⟩ := h
  have e := onD_iff k p hp
  rw [e] at h1 h2
  simp only [plus, times, k.zero_mul, add_zero'] at h1 h2
  exact (Prod.ext h1 (by rw [e]; exact h2)).symm

def P0 : Point k := ((k.one, k.zero), (k.zero, k.zero))
def Q0 : Point k := ((k.one, k.one), (k.zero, k.zero))

theorem onE0 (a b : k.K) : onE k ((a, b), (k.zero, k.zero)) := by
  simp only [onE, plus, times, k.zero_mul, mul_zero', k.zero_add]

theorem invE0 : invE k (P0 k) (Q0 k) := by
  refine ⟨onE0 k _ _, onE0 k _ _, ?_, ?_⟩
  · simp only [P0, Q0, plus, times, k.one_mul, add_zero', k.add_self]
  · simp only [P0, Q0, plus, times, k.zero_mul, add_zero', k.mul_comm]

theorem ne0 : P0 k ≠ Q0 k := by
  intro h
  have := congrArg (fun p : Point k => p.1.2) h
  exact k.one_ne_zero this.symm
end OMA.P_mo_156577

/-- Over any such field the jets multiply only through first coordinates: on D every point has zero second coordinate so invD forces p = q, while on E the pair ((1,0),0),((1,1),0) is a nontrivial inverse pair. -/
theorem OMA.solution : type_of% @OMA.S_mo_156577.main := by
  open OMA.P_mo_156577 in
  refine ⟨⟨f2⟩, fun k => ⟨⟨fun x y z H1 H2 H3 => ?_, fun x y z h1 h2 h3 =>
    ⟨mul_self_zero k h1, mul_self_zero k h3, mul_self_zero k h2⟩⟩, invD_eq k,
    ⟨P0 k, Q0 k, invE0 k, ne0 k⟩, ?_, ?_⟩⟩
  · rcases k.mul_eq_zero x z H2 with hx | hz
    · subst hx
      simp only [k.zero_mul, add_zero', k.zero_add] at H1 H3
      have e := eq_of_add k H3
      rcases k.mul_eq_zero y z H1 with hy | hz
      · subst hy; rw [k.zero_mul] at e; exact ⟨rfl, rfl, mul_self_zero k e.symm⟩
      · subst hz; rw [k.zero_mul] at e; exact ⟨rfl, mul_self_zero k e, rfl⟩
    · subst hz
      simp only [k.zero_mul, mul_zero', add_zero', k.zero_add] at H1 H3
      have hx := mul_self_zero k H1
      subst hx
      simp only [k.zero_mul, add_zero'] at H3
      exact ⟨rfl, mul_self_zero k H3, rfl⟩
  · rintro ⟨f, hinj, hf⟩
    exact ne0 k (hinj _ _ (invE0 k).1 (invE0 k).2.1 (jet_eq k (hf _ _ (invE0 k))))
  · rintro ⟨f, hinj, hf⟩
    exact ne0 k (hinj _ _ (invE0 k).1 (invE0 k).2.1 (invD_eq k _ _ (hf _ _ (invE0 k))))
