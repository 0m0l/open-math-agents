import OMAStatements.S_mo_513186
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_513186.main := by
  refine ⟨fun n => ⟨n+1, ?_⟩, ?_⟩
  · simp [OMA.S_mo_513186.test]
  · intro Center Chart inside eq hcov hemp hsub H
    obtain ⟨p, hp⟩ := H 0 ⟨1, by simp [OMA.S_mo_513186.test]⟩
    obtain ⟨i, hi⟩ := hcov p
    obtain ⟨k, hk⟩ := hemp i
    obtain ⟨q, hq⟩ := H k ⟨k+1, by simp [OMA.S_mo_513186.test]⟩
    have h := hq i (hsub p q ▸ hi) _ _ hk
    simp only [OMA.S_mo_513186.test, mul_one, mul_zero, Nat.zero_mod] at h
    rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))] at h
    exact absurd h (by positivity)
