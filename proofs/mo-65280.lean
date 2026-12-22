import OMAStatements.S_mo_65280
import Mathlib

open DihedralGroup in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65280.main) := by
  rintro ⟨π, -, -, s, hs⟩
  set c : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 0 2 with hc
  have h3 : c ^ 3 = 1 := by decide
  have hc1 : c ≠ 1 := by decide
  have hpi : π (s c) = c := by simpa using congrArg (fun f => f c) hs
  have hg3 : (s c) ^ 3 = 1 := by rw [← map_pow, h3, map_one]
  have hg1 : s c ≠ 1 := by intro h; apply hc1; rw [← hpi, h, map_one]
  generalize s c = g at hg3 hg1
  cases g with
  | r i =>
    have e : r i ^ 3 = r (i + i + i) := by simp [pow_succ, r_mul_r]
    rw [e, one_def] at hg3
    rw [one_def] at hg1
    have : i + i + i = 0 := r.inj hg3
    obtain ⟨j, hj⟩ : ∃ j : ℤ, i = j := ⟨i, rfl⟩
    subst i
    have h2 : j + j + j = 0 := this
    have h4 : j = 0 := by omega
    exact hg1 (congrArg r h4)
  | sr i =>
    have e : sr i ^ 3 = sr (i + 0) := by simp [pow_succ, sr_mul_sr]
    rw [e, one_def] at hg3
    cases hg3
