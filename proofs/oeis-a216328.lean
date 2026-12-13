import OMAStatements.S_oeis_a216328
import Mathlib

open UniqueFactorizationMonoid OMA.S_oeis_a216328 in
theorem OMA.solution : type_of% @OMA.S_oeis_a216328.main := by
  have h k : 243 ^ (84 * k + 1) ∈ abcValues := by
    obtain ⟨c, hc⟩ : 49 ∣ 243 ^ (84 * k + 1) + 2 := by
      rw [pow_succ, pow_mul]
      exact Nat.modEq_zero_iff_dvd.1 ((((show 243 ^ 84 ≡ 1 [MOD 49] by decide).pow k).mul_right 243).add_right 2 |>.trans (by simp [Nat.ModEq]))
    refine ⟨by positivity, Nat.Coprime.pow_right _ (by norm_num), ?_⟩
    calc _ ≤ radical (2 * 243 ^ (84 * k + 1)) * radical (49 * c) := hc ▸ Nat.le_of_dvd (by positivity) radical_mul_dvd
      _ ≤ 6 * (7 * c) := Nat.mul_le_mul (Nat.le_of_dvd (by norm_num) ((exists_dvd_pow_iff_radical_dvd (by positivity)).1
          ⟨5 * (84 * k + 1), by rw [show 6 = 2 * 3 by rfl, mul_pow]; exact mul_dvd_mul (dvd_pow_self 2 (by omega)) (by rw [pow_mul]; norm_num)⟩))
          (Nat.le_of_dvd (by rcases c with _ | _ <;> simp_all) ((exists_dvd_pow_iff_radical_dvd (by omega)).1 ⟨2, c, by ring⟩))
      _ < _ := by omega
  exact ⟨h, Set.infinite_of_injective_forall_mem (fun a b e => by simpa using e) h⟩
