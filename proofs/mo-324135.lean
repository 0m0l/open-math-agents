import OMAStatements.S_mo_324135
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_324135.main := by
  open OMA.S_mo_324135 in
  refine ⟨by simp [omega, a, f], by simp [omega, b, g], fun x hA hB => ?_, fun x => ⟨x 0 - x 2, x 1, x 2, x 3, ?_⟩,
    by simp [volume, omega, a, f, b, g], ?_⟩
  · obtain ⟨h2, h3⟩ := hA
    obtain ⟨h0, h1⟩ := hB
    funext i; fin_cases i <;> simp [h0, h1, h2, h3]
  · funext i; fin_cases i <;> simp [a, f, b, g]
  · rintro ⟨J, ⟨hJ2, hJω, hJpos⟩, hJA, hJB⟩
    have a0 : a 0 = 1 := rfl
    have a1 : a 1 = 0 := rfl
    have a2 : a 2 = 0 := rfl
    have a3 : a 3 = 0 := rfl
    have b0 : b 0 = 1 := rfl
    have b1 : b 1 = 0 := rfl
    have b2 : b 2 = 1 := rfl
    have b3 : b 3 = 0 := rfl
    have g0 : g 0 = 0 := rfl
    have g1 : g 1 = 0 := rfl
    have g2 : g 2 = 0 := rfl
    have g3 : g 3 = 1 := rfl
    have ha := hJA a ⟨a2, a3⟩
    have hb := hJB b ⟨by rw [b0, b2], b1⟩
    have hβ := hJpos a (by intro h; have := congrFun h 0; rw [a0] at this; simp at this)
    have hδ := hJpos b (by intro h; have := congrFun h 0; rw [b0] at this; simp at this)
    simp only [omega, a0, a1, a2, a3, b0, b1, b2, b3] at hβ hδ
    have hab := hJω a b
    simp only [omega, a0, a1, a2, a3, b0, b1, b2, b3] at hab
    obtain ⟨ha2, ha3⟩ := ha
    obtain ⟨hb0, hb1⟩ := hb
    rw [hb1] at hδ
    rw [ha2, ha3, hb1] at hab
    have hβ' : 0 < J a 1 := by linarith
    have hJb0 : J b 0 = 0 := by
      have : J a 1 * J b 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact h
    have hJb : J b = (J b 3) • g := by
      funext i; fin_cases i <;> simp [g0, g1, g2, g3, hJb0, hb1, ← hb0]
    have hJJ := hJ2 b
    rw [hJb, map_smul] at hJJ
    have e0 := congrFun hJJ 0
    have e1 := congrFun hJJ 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, b0, b1] at e0 e1
    have hag := hJω a g
    simp only [omega, a0, a1, a2, a3, g0, g1, g2, g3] at hag
    rw [ha2, ha3] at hag
    have : J a 1 = 0 := by
      linear_combination (J b 3) * hag - (J a 0) * e1 + (J a 1) * e0
    linarith
