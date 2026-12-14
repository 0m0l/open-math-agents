import OMAStatements.S_mo_181272
import Mathlib

open OMA.S_mo_181272

private lemma ident (p : (ℂ × ℂ) × (ℂ × ℂ)) :
    (clemens p).1.1 ^ 2 + (clemens p).1.2 ^ 2 + (clemens p).2.1 ^ 2 + (clemens p).2.2 ^ 2 =
      4 * (p.1.1 * p.2.2 - p.2.1 * p.1.2) := by
  simp only [clemens]
  linear_combination ((p.1.1 - p.2.2) ^ 2 + (p.2.1 + p.1.2) ^ 2) * Complex.I_sq

theorem OMA.solution : type_of% @OMA.S_mo_181272.main := by
  refine ⟨fun p hp => ?_, fun p _ q _ h => ?_, fun q hq => ?_⟩
  · simp only [Set.mem_ofPred_eq] at hp ⊢
    rw [ident, hp, mul_zero]
  · obtain ⟨⟨a, b⟩, ⟨a', b'⟩⟩ := p
    obtain ⟨⟨c, d⟩, ⟨c', d'⟩⟩ := q
    simp only [clemens, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have h2' : a - b' = c - d' := mul_left_cancel₀ hI h2
    have h4' : a' + b = c' + d := mul_left_cancel₀ hI h4
    have ha : a = c := by linear_combination (h1 + h2') / 2
    have hb' : b' = d' := by linear_combination (h1 - h2') / 2
    have ha' : a' = c' := by linear_combination (h3 + h4') / 2
    have hb : b = d := by linear_combination (h4' - h3) / 2
    subst ha hb ha' hb'
    rfl
  · obtain ⟨⟨w, x⟩, ⟨y, z⟩⟩ := q
    refine ⟨(((w - Complex.I * x) / 2, (-y - Complex.I * z) / 2),
      ((y - Complex.I * z) / 2, (w + Complex.I * x) / 2)), ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq] at hq ⊢
      linear_combination hq / 4 - (x ^ 2 + z ^ 2) / 4 * Complex.I_sq
    · simp only [clemens, Prod.mk.injEq]
      refine ⟨⟨by ring, ?_⟩, by ring, ?_⟩
      · linear_combination (-x) * Complex.I_sq
      · linear_combination (-z) * Complex.I_sq
