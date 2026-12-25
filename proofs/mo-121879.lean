import OMAStatements.S_mo_121879
import Mathlib

open OMA.S_mo_121879 in
theorem OMA.solution : type_of% @OMA.S_mo_121879.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    simp only [M, Prod.mk.injEq]
    constructor <;> ring
  · intro a b c d h1 h2 h3 h4 e1 e2 e3 e4
    subst h1
    subst h3
    by_cases hc : c = 0
    · subst hc
      have : a * (a - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · left; refine ⟨h, by simp, rfl, by rw [h]; ring⟩
      · right; refine ⟨by linarith, by simp, rfl, by linarith⟩
    · exfalso
      have h5 : c * (2 * a - c - 1) = 0 := by linarith
      have h6 : 2 * a - c - 1 = 0 := by
        rcases mul_eq_zero.mp h5 with h | h
        · exact absurd h hc
        · exact h
      have : c = 2 * a - 1 := by linarith
      subst this
      nlinarith [sq_nonneg (2 * a - 1)]
  · intro F V _ _ _ _ z hz
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have key : ∀ p : V × V, line z p → line z (M p) := by
      rintro ⟨a, b⟩ h
      simp only [line, M] at *
      subst h
      have h0 : (z ^ 2 + z + 1) • a = 0 := by rw [hz, zero_smul]
      linear_combination (norm := module) h0
    refine ⟨⟨(v, -(z • v)), rfl, ?_⟩, ⟨(0, v), ?_⟩, ?_, ?_, ?_⟩
    · intro h; exact hv (congrArg Prod.fst h)
    · simp [line, hv]
    · rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
      simp only [line, Prod.fst_add, Prod.snd_add] at *
      rw [h1, h2, smul_add, neg_add]
    · rintro r ⟨a, b⟩ h
      simp only [line, Prod.smul_fst, Prod.smul_snd] at *
      rw [h, smul_neg, smul_smul, smul_smul, mul_comm]
    · intro T n p hp
      have hq : line z (T p.1, T p.2) := by
        simp only [line] at *
        rw [hp, map_neg, map_smul]
      induction n with
      | zero => simpa using hq
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact key _ ih
