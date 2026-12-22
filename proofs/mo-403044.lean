import OMAStatements.S_mo_403044
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_403044.main := by
  intro V
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, c⟩ hv
    have hv' : a + b + c = 0 := hv
    exact ⟨(a, b), by simp only [Prod.mk.injEq]; exact ⟨trivial, trivial, by linarith⟩, fun ⟨x, y⟩ h => by simp_all⟩
  · rintro ⟨a, b, c⟩ hv hne l hl
    have hv' : a + b + c = 0 := hv
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] at hl
    obtain ⟨h1, h2, h3⟩ := hl
    have ha : a ≠ 0 := by
      intro ha0
      apply hne
      have hc : c = 0 := by rw [h1, ha0]; ring
      have hb : b = 0 := by rw [h3, hc]; ring
      rw [ha0, hb, hc]; rfl
    have hl3' : l ^ 3 = 1 := mul_right_cancel₀ ha (by linear_combination -h2 - l * h3 - l ^ 2 * h1)
    have hl1 : l = 1 := by
      have : (l - 1) * (l ^ 2 + l + 1) = 0 := by linear_combination hl3'
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · nlinarith [sq_nonneg (l + 1/2)]
    subst hl1
    apply ha
    linarith
