import OMAStatements.S_mo_156092
import Mathlib

-- Problem: mo-156092
-- Upstream: https://mathoverflow.net/questions/156092
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_156092
open OMA.S_mo_156092

abbrev ringOf (R : OMA.S_mo_156092.CommRing) : _root_.CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  _root_.CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun x => (R.add_comm _ _).trans (R.add_neg_cancel x))
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

end OMA.Aux_mo_156092

open OMA.S_mo_156092 OMA.Aux_mo_156092

theorem OMA.solution : type_of% @OMA.S_mo_156092.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R
    let := ringOf R
    refine ⟨⟨.zero, R.one_mul R.one ▸ InSOS.sq R.one, InSOS.add, ?_, InSOS.sq⟩, ?_⟩
    · intro a b ha hb
      change InSOS R (a * b)
      induction ha with
      | zero => rw [show R.zero = (0 : R.Carrier) from rfl, zero_mul]; exact .zero
      | add x y _ _ hx hy =>
        change InSOS R ((x + y) * b)
        rw [add_mul]
        exact .add _ _ hx hy
      | sq x =>
        change InSOS R (x * x * b)
        induction hb with
        | zero => rw [show R.zero = (0 : R.Carrier) from rfl, mul_zero]; exact .zero
        | sq y =>
          change InSOS R (x * x * (y * y))
          rw [mul_mul_mul_comm]
          exact .sq _
        | add y z _ _ hy hz =>
          change InSOS R (x * x * (y + z))
          rw [mul_add]
          exact .add _ _ hy hz
    · rintro T ⟨h0, _, ha, _, hs⟩ x hx
      induction hx with
      | zero => exact h0
      | sq y => exact hs y
      | add a b _ _ h k => exact ha a b h k
  · rintro R ⟨c, hc⟩
    let := ringOf R
    change (1 + 1) * c = 1 at hc
    have diff (x : R.Carrier) : ∃ u v : R.Carrier, x = u * u + -(v * v) := by
      refine ⟨(x + 1) * c, (x - 1) * c, ?_⟩
      calc
        x = x * ((1 + 1) * c) ^ 2 := by rw [hc, one_pow, mul_one]
        _ = _ := by ring
    refine ⟨diff, ?_⟩
    rintro T ⟨h0, h1, ha, hm, hs⟩
    have prod (x a : R.Carrier) (h : Support R T a) : T (x * a) := by
      obtain ⟨u, v, rfl⟩ := diff x
      rw [add_mul, neg_mul, ← mul_neg]
      exact ha _ _ (hm _ _ (hs u) h.1) (hm _ _ (hs v) h.2)
    have inv (a : R.Carrier) (h : Support R T a) : Support R T (-a) := by
      refine ⟨h.2, ?_⟩
      change T (- -a)
      rw [neg_neg]
      exact h.1
    refine ⟨⟨h0, ?_⟩, ?_, inv, ?_, ?_⟩
    · change T (- (0 : R.Carrier))
      rwa [neg_zero]
    · intro a b h k
      refine ⟨ha _ _ h.1 k.1, ?_⟩
      change T (-(a + b))
      rw [neg_add]
      exact ha _ _ h.2 k.2
    · intro x a h
      refine ⟨prod x a h, ?_⟩
      change T (-(x * a))
      rw [← mul_neg]
      exact prod x _ (inv a h)
    · intro hn x
      simpa only [mul_one] using prod x 1 ⟨h1, hn⟩
  · rintro R P ⟨hp, hn, h⟩
    let := ringOf R
    refine ⟨fun a => h a a (hp.2.2.2.2 a), fun s => hn s.2, ?_⟩
    intro a b hab
    have h₁ := h a b hab.1
    have h₃ := h (-a) b (by change P (-a * b); rw [neg_mul]; exact hab.2)
    change P (-a) ∨ P (-b) at h₃
    change (P a ∧ P (-a)) ∨ (P b ∧ P (-b))
    have h₄ := h (-a) (-b) (by change P (-a * -b); rw [neg_mul_neg]; exact hab.1)
    change P (-a) ∨ P (- -b) at h₄
    rw [neg_neg] at h₄
    change P a ∨ P (-b) at h₁
    have h₅ := h a (-b) (by change P (a * -b); rw [mul_neg]; exact hab.2)
    change P a ∨ P (- -b) at h₅
    rw [neg_neg] at h₅
    tauto
  · intro A B f
    have pull (T : B.Carrier → Prop) (ht : IsPreordering B T) :
        IsPreordering A (fun x => T (f.toFun x)) := by
      obtain ⟨hz, ho, ha, hm, hs⟩ := ht
      unfold IsPreordering
      simp only [f.map_zero, f.map_one, f.map_add, f.map_mul]
      exact ⟨hz, ho, fun _ _ => ha _ _, fun _ _ => hm _ _, fun _ => hs _⟩
    refine ⟨?_, pull, ?_⟩
    · intro a h
      induction h with
      | zero => rw [f.map_zero]; exact .zero
      | sq x => rw [f.map_mul]; exact .sq _
      | add x y _ _ hx hy => rw [f.map_add]; exact .add _ _ hx hy
    · rintro P ⟨hp, hn, h⟩
      refine ⟨pull P hp, ?_, ?_⟩
      · simpa only [f.map_neg, f.map_one] using hn
      · intro a b
        simp only [f.map_mul, f.map_neg]
        exact h _ _
