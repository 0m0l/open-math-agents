import OMAStatements.S_mo_331202
import Mathlib

open OMA.S_mo_331202
open scoped ComplexConjugate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331202.main) := by
  rintro ⟨slope, _, _, h⟩
  have h2 : MaxRootUnit 2 (1 / 6) (3 / 5) := by
    let w : ℂ := ⟨5 / 6, Real.sqrt 11 / 6⟩
    have hn : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [w]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11)]
    have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    have hadd : w + conj w = 5 / 3 := by apply Complex.ext <;> norm_num [w]
    have hmul : w * conj w = 1 := by rw [Complex.mul_conj', hw]; norm_num
    have hf (z : ℂ) : p 2 (1 / 6) (3 / 5) z = (z + 1 / 2) * ((z - w) * (z - conj w)) := by
      norm_num [p]; linear_combination (z + 1 / 2) * (z * hadd - hmul)
    refine ⟨⟨w, by rw [hf]; simp, hw⟩, fun z hz => ?_⟩
    rw [hf] at hz; rcases mul_eq_zero.1 hz with hz | hz
    · norm_num [show z = -1 / 2 by linear_combination hz]
    · rcases mul_eq_zero.1 hz with hz | hz <;> simp [sub_eq_zero.1 hz, hw]
  have htwo := (h 2 (1 / 6) (3 / 5) (by decide) (by norm_num) (by norm_num) (by norm_num)).1 h2
  obtain ⟨⟨z, hz, hn⟩, _⟩ := (h 3 (1 / 6) (3 / 7) (by decide) (by norm_num) (by norm_num) (by norm_num)).2
    (by norm_num at htwo ⊢; linarith)
  have hp : 84 * z ^ 4 - 98 * z ^ 3 + 14 * z ^ 2 + 30 = 0 := by norm_num [p] at hz; linear_combination 84 * hz
  have hpc : 84 * (conj z) ^ 4 - 98 * (conj z) ^ 3 + 14 * (conj z) ^ 2 + 30 = 0 := by
    simpa only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_zero] using congrArg (starRingEnd ℂ) hp
  have hzz : z * conj z = 1 := by rw [Complex.mul_conj', hn]; norm_num
  have hq' : 84 - 98 * z + 14 * z ^ 2 + 30 * z ^ 4 = 0 := by
    linear_combination z ^ 4 * hpc - (84 * ((z * conj z) ^ 3 + (z * conj z) ^ 2 + z * conj z + 1) -
      98 * z * ((z * conj z) ^ 2 + z * conj z + 1) + 14 * z ^ 2 * (z * conj z + 1)) * hzz
  rcases mul_eq_zero.1 (show (z - 1) * (z + 1) * (27 * z ^ 2 - 49 * z + 27) = 0 by linear_combination (hp - hq') / 2) with hu | hq
  · rcases mul_eq_zero.1 hu with he | he
    · norm_num [sub_eq_zero.1 he] at hp
    · norm_num [show z = -1 by linear_combination he] at hp
  · norm_num [show z = 27 / 49 by linear_combination ((20412 * z ^ 2 + 13230 * z + 7000) * hq - 6561 * hp) / 14210] at hq
