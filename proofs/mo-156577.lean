import OMAStatements.S_mo_156577
import Mathlib.Tactic

namespace W41F
open OMA.S_mo_156577

def gf2 : Field2 where
  K := Bool
  zero := false
  one := true
  add := xor
  mul := and
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_self a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
  one_mul a := by cases a <;> rfl
  zero_mul a := by cases a <;> rfl
  left_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_ne_zero := by decide
  inv_exists a ha := ⟨true, by cases a <;> simp_all⟩
  mul_eq_zero a b h := by cases a <;> cases b <;> simp_all

variable (k : Field2)

lemma add_zero' (a : k.K) : k.add a k.zero = a := by rw [k.add_comm]; exact k.zero_add a
lemma mul_zero' (a : k.K) : k.mul a k.zero = k.zero := by rw [k.mul_comm]; exact k.zero_mul a
lemma mul_one' (a : k.K) : k.mul a k.one = a := by rw [k.mul_comm]; exact k.one_mul a
lemma eq_of_add {a b : k.K} (h : k.add a b = k.zero) : a = b :=
  calc a = k.add a k.zero := (add_zero' k a).symm
    _ = k.add a (k.add b b) := by rw [k.add_self]
    _ = k.add (k.add a b) b := (k.add_assoc a b b).symm
    _ = k.add k.zero b := by rw [h]
    _ = b := k.zero_add b
lemma sq0 {a : k.K} (h : k.mul a a = k.zero) : a = k.zero := (k.mul_eq_zero a a h).elim id id

lemma onE_iff (p : Point k) : onE k p ↔ p.2 = (k.zero, k.zero) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [onE, plus, times, Prod.mk.injEq, k.zero_mul, k.zero_add, add_zero']
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    rw [mul_zero', add_zero'] at h2
    exact ⟨rfl, h2⟩
  · rintro ⟨h1, h2⟩
    subst h1; subst h2
    rw [mul_zero', add_zero']
    exact ⟨rfl, rfl⟩

lemma onD_iff (p : Point k) : onD k p → p.2 = (k.zero, k.zero) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [onD, plus, times, Prod.mk.injEq, k.zero_mul, add_zero']
  rintro ⟨h1, h2⟩
  subst h1
  rw [k.zero_mul, add_zero'] at h2
  exact ⟨rfl, h2⟩

lemma invD_eq (p q : Point k) (h : invD k p q) : p = q := by
  obtain ⟨hp, hq, h1, h2⟩ := h
  have hp2 := onD_iff k p hp
  have hq2 := onD_iff k q hq
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := q
  simp only [Prod.mk.injEq] at hp2 hq2
  obtain ⟨rfl, rfl⟩ := hp2
  obtain ⟨rfl, rfl⟩ := hq2
  simp only [plus, times, Prod.mk.injEq, k.zero_mul, add_zero'] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rfl

def pp : Point k := ((k.one, k.zero), (k.zero, k.zero))
def qq : Point k := ((k.one, k.one), (k.zero, k.zero))

lemma invE_pq : invE k (pp k) (qq k) := by
  refine ⟨(onE_iff k _).2 rfl, (onE_iff k _).2 rfl, ?_, ?_⟩
  · simp only [pp, qq, plus, times, mul_one', add_zero', k.add_self]
  · simp only [pp, qq, plus, times, mul_zero', add_zero']

lemma pq_ne : pp k ≠ qq k := by
  intro h
  have := congrArg (fun p : Point k => p.1.2) h
  exact k.one_ne_zero (by simpa [pp, qq] using this.symm)

end W41F

open OMA.S_mo_156577 W41F in
theorem OMA.solution : type_of% @OMA.S_mo_156577.main := by
  refine ⟨⟨gf2⟩, fun k => ⟨⟨?_, ?_⟩, invD_eq k, ⟨pp k, qq k, invE_pq k, pq_ne k⟩, ?_, ?_⟩⟩
  · intro x y z h1 h2 h3
    rcases k.mul_eq_zero x z h2 with hx | hz
    · subst hx
      rw [k.zero_mul, add_zero'] at h1
      rw [k.zero_mul, k.zero_add] at h3
      rcases k.mul_eq_zero y z h1 with hy | hz
      · subst hy
        rw [k.zero_mul, k.zero_add] at h3
        exact ⟨rfl, rfl, sq0 k h3⟩
      · subst hz
        rw [k.zero_mul, add_zero'] at h3
        exact ⟨rfl, sq0 k h3, rfl⟩
    · subst hz
      rw [mul_zero', k.zero_add] at h1
      have hx := sq0 k h1
      subst hx
      rw [k.zero_mul, k.zero_mul, add_zero', add_zero'] at h3
      exact ⟨rfl, sq0 k h3, rfl⟩
  · intro x y z hx hz hy
    exact ⟨sq0 k hx, sq0 k hy, sq0 k hz⟩
  · rintro ⟨f, hinj, hf⟩
    have h := hf _ _ (invE_pq k)
    simp only [plus, Prod.mk.injEq] at h
    have hfe : f (pp k) = f (qq k) := Prod.ext (eq_of_add k h.1) (eq_of_add k h.2)
    exact pq_ne k (hinj _ _ (invE_pq k).1 (invE_pq k).2.1 hfe)
  · rintro ⟨f, hinj, hf⟩
    have hfe := invD_eq k _ _ (hf _ _ (invE_pq k))
    exact pq_ne k (hinj _ _ (invE_pq k).1 (invE_pq k).2.1 hfe)
