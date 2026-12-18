import OMAStatements.S_mo_489829
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_489829.main := by
  intro A _ r hpos hinv
  constructor
  · intro h
    obtain ⟨a0⟩ := (inferInstance : Nonempty A)
    refine ⟨fun a => r a0 a, fun a => hpos _ _, fun a b => ?_⟩
    have h1 := h a0 [a, b]
    have h2 := h a0 [b, a]
    simp only [OMA.S_mo_489829.chain] at h1 h2
    have e1 := hinv b a0
    have e2 := hinv a a0
    have e3 := hinv a b
    have p1 := hpos a0 a
    have p2 := hpos a0 b
    have p3 := hpos a b
    have p4 := hpos b a
    have p5 := hpos a a0
    have p6 := hpos b a0
    rw [eq_div_iff p1.ne']
    apply le_antisymm
    · have : r a b * r a0 a = (r a0 a * (r a b * r b a0)) * r a0 b := by
        have : r a0 b * r b a0 = 1 := by rw [← hinv a0 b]
        nlinarith [this]
      rw [this]; nlinarith
    · show r a0 b ≤ r a b * r a0 a
      have : r a0 b = (r a0 b * (r b a * r a a0)) * (r a b * r a0 a) := by
        have : r a0 a * r a a0 = 1 := hinv a0 a
        linear_combination (-(r a0 b) * (r a a0 * r a0 a)) * e3 - r a0 b * this
      rw [this]; exact mul_le_of_le_one_left (by positivity) h2
  · rintro ⟨p, hp, hr⟩ a xs
    have key : ∀ (xs : List A) (a b : A), OMA.S_mo_489829.chain r a xs b = p b / p a := by
      intro xs
      induction xs with
      | nil => intro a b; simp [OMA.S_mo_489829.chain, hr]
      | cons x xs ih =>
        intro a b
        simp only [OMA.S_mo_489829.chain, ih, hr]
        have := (hp x).ne'
        field_simp
    rw [key, div_self (hp a).ne']
