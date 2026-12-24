import OMAStatements.S_mo_63397
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_63397.main := by
  intro m p hm hp
  have h2 : ∀ x y, OMA.S_mo_63397.enlarged m p x y ↔ p ∣ y ∧ OMA.S_mo_63397.orderL m x y := by
    intro x y
    unfold OMA.S_mo_63397.enlarged OMA.S_mo_63397.orderL
    constructor
    · rintro ⟨a, b, k, ⟨c, hc⟩, hx, hy⟩
      refine ⟨⟨b, by rw [hy]⟩, ?_⟩
      exact ⟨p * c + k, by rw [hx, hy]; linear_combination p * hc⟩
    · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
      exact ⟨b, b, c, ⟨0, by ring⟩, by rw [hb] at hc; linear_combination hc, hb⟩
  have h3 : ∀ a b, OMA.S_mo_63397.multiplier (OMA.S_mo_63397.orderL m) a b ↔ OMA.S_mo_63397.orderL m a b := by
    intro a b
    unfold OMA.S_mo_63397.multiplier OMA.S_mo_63397.orderL
    constructor
    · intro h
      have := h 1 1 (by simp)
      simpa using this
    · intro h x y hxy
      have : a * x - b * y = a * (x - y) + (a - b) * y := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hxy a) (dvd_mul_of_dvd_left h y)
  have h4 : ∀ a b, OMA.S_mo_63397.multiplier (OMA.S_mo_63397.enlarged m p) a b ↔ m ∣ p * (a - b) := by
    intro a b
    unfold OMA.S_mo_63397.multiplier
    simp only [h2]
    unfold OMA.S_mo_63397.orderL
    constructor
    · intro h
      have := (h p p ⟨dvd_refl p, by simp⟩).2
      have e : a * p - b * p = p * (a - b) := by ring
      rwa [e] at this
    · rintro h x y ⟨⟨c, hc⟩, hxy⟩
      refine ⟨?_, ?_⟩
      · exact ⟨b * c, by rw [hc]; ring⟩
      · have : a * x - b * y = a * (x - y) + (a - b) * y := by ring
        rw [this]
        refine dvd_add (dvd_mul_of_dvd_right hxy a) ?_
        rw [hc]
        have e : (a - b) * (p * c) = p * (a - b) * c := by ring
        rw [e]
        exact dvd_mul_of_dvd_left h c
  refine ⟨?_, h2, h3, h4, ?_, ?_⟩
  · intro k
    unfold OMA.S_mo_63397.orderL
    constructor
    · rintro ⟨x, y, hxy, h1, h0⟩
      have hy : y = 0 := by
        rcases mul_eq_zero.mp h0.symm with h | h
        · exact absurd h hp
        · exact h
      subst hy
      obtain ⟨t, ht⟩ : m ∣ x := by simpa using hxy
      refine ⟨t, ?_⟩
      apply mul_right_cancel₀ hm
      rw [h1, ht]; ring
    · rintro ⟨t, rfl⟩
      exact ⟨m * t, 0, by simp, by ring, by simp⟩
  · intro hc a b
    rw [h4]
    unfold OMA.S_mo_63397.orderL
    constructor
    · intro h; exact hc.dvd_of_dvd_mul_left h
    · intro h; exact dvd_mul_of_dvd_right h p
  · intro d hd a b
    rw [h4]
    unfold OMA.S_mo_63397.orderL
    subst hd
    exact mul_dvd_mul_iff_left hp
