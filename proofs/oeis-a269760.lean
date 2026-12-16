import OMAStatements.S_oeis_a269760
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A269760Aux

open OMA.S_oeis_a269760 in
def N (m k : ℕ) : ℕ :=
  ∑ x : Fin (m + 1) → Fin 6, if pairsTotallingFive m x = k then 1 else 0

open OMA.S_oeis_a269760 in
lemma a_succ (m : ℕ) : a (m + 1) = N m 1 := by
  unfold N
  rw [a, Finset.card_filter]

open OMA.S_oeis_a269760 in
lemma pairs_succ (m : ℕ) (x : Fin (m + 2) → Fin 6) :
    pairsTotallingFive (m + 1) x =
      (if ((x 0 : Fin 6) : ℕ) + ((x 1 : Fin 6) : ℕ) = 5 then 1 else 0)
        + pairsTotallingFive m (Fin.tail x) := by
  unfold pairsTotallingFive
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.tail, Fin.succ_castSucc]
  rfl

lemma v_one : ∀ c : Fin 6, (Finset.univ.filter (fun v : Fin 6 => (v : ℕ) + (c : ℕ) = 5)).card = 1 := by
  decide

lemma v_five : ∀ c : Fin 6,
    (Finset.univ.filter (fun v : Fin 6 => ¬ ((v : ℕ) + (c : ℕ) = 5))).card = 5 := by
  decide

lemma v_count (c : Fin 6) (p k : ℕ) :
    (∑ v : Fin 6, if (if (v : ℕ) + (c : ℕ) = 5 then 1 else 0) + p = k then 1 else 0) =
      (if p + 1 = k then 1 else 0) + 5 * (if p = k then 1 else 0) := by
  have e : (∑ v : Fin 6, if (if (v : ℕ) + (c : ℕ) = 5 then 1 else 0) + p = k then 1 else 0) =
      ∑ v : Fin 6, (if (v : ℕ) + (c : ℕ) = 5 then (if p + 1 = k then 1 else 0)
        else (if p = k then 1 else 0)) :=
    Finset.sum_congr rfl (fun v _ => by split_ifs <;> omega)
  rw [e, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
    v_one c, v_five c]
  ring

open OMA.S_oeis_a269760 in
lemma N_step (m K : ℕ) : N (m + 1) K =
    (∑ y : Fin (m + 1) → Fin 6, if pairsTotallingFive m y + 1 = K then 1 else 0) + 5 * N m K := by
  unfold N
  rw [← (Fin.consEquiv (fun _ : Fin (m + 2) => Fin 6)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [← v_count (y 0) (pairsTotallingFive m y) K]
  apply Finset.sum_congr rfl
  intro v _
  rw [pairs_succ]
  simp [Fin.consEquiv]

lemma N_zero (m : ℕ) : N m 0 = 6 * 5 ^ m := by
  induction m with
  | zero =>
    unfold N
    simp [OMA.S_oeis_a269760.pairsTotallingFive]
  | succ k ih =>
    have h0 : (∑ y : Fin (k + 1) → Fin 6,
        if OMA.S_oeis_a269760.pairsTotallingFive k y + 1 = 0 then 1 else 0) = 0 := by
      simp
    rw [N_step, ih, h0]
    ring

lemma N_one (m : ℕ) : N (m + 1) 1 = 6 * 5 ^ m * (m + 1) := by
  induction m with
  | zero =>
    rw [N_step]
    have h0 : N 0 1 = 0 := by
      unfold N
      simp [OMA.S_oeis_a269760.pairsTotallingFive]
    have h1 : (∑ y : Fin (0 + 1) → Fin 6, if OMA.S_oeis_a269760.pairsTotallingFive 0 y + 1 = 1 then 1 else 0) = N 0 0 := by
      unfold N
      apply Finset.sum_congr rfl
      intro y _
      simp
    rw [h0, h1, N_zero]
    norm_num
  | succ k ih =>
    rw [N_step, ih]
    have h1 : (∑ y : Fin (k + 1 + 1) → Fin 6, if OMA.S_oeis_a269760.pairsTotallingFive (k + 1) y + 1 = 1 then 1 else 0) = N (k + 1) 0 := by
      unfold N
      apply Finset.sum_congr rfl
      intro y _
      simp
    rw [h1, N_zero]
    ring

open OMA.S_oeis_a269760 in
lemma a_one : a 1 = 0 := by
  rw [a_succ]
  unfold N
  simp [pairsTotallingFive]

open OMA.S_oeis_a269760 in
lemma a_cl (m : ℕ) : a (m + 2) = 6 * 5 ^ m * (m + 1) := by
  rw [a_succ, N_one]

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end A269760Aux

open OMA.S_oeis_a269760 A269760Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a269760.main := by
  have e0 : a 0 = 0 := rfl
  have e1 : a 1 = 0 := a_one
  have e2 : a 2 = 6 := a_cl 0
  have e3 : a 3 = 60 := a_cl 1
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      norm_num [e1, e2, e3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [show m + 4 - 1 = m + 1 + 2 from by omega, show m + 4 - 2 = m + 2 from by omega,
        show m + 4 = m + 2 + 2 from by omega, a_cl, a_cl, a_cl]
      push_cast
      ring
  · have hD : ((1 - 5 * PowerSeries.X) ^ 2 : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-10) * PowerSeries.X ^ 1 + PowerSeries.C 25 * PowerSeries.X ^ 2 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : (6 * PowerSeries.X ^ 2 : PowerSeries ℚ) = PowerSeries.C 6 * PowerSeries.X ^ 2 := by
      simp only [map_ofNat]
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 4 with h | h
    · interval_cases n
      · norm_num [e0]
      · norm_num [e0, e1]
      · norm_num [e0, e1, e2]
      · norm_num [e1, e2, e3]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
      rw [if_pos (show 0 ≤ m + 4 from by omega), if_pos (show 1 ≤ m + 4 from by omega), if_pos (show 2 ≤ m + 4 from by omega)]
      rw [if_neg (show ¬ (m + 4 = 2) from by omega)]
      rw [show m + 4 - 1 = m + 1 + 2 from by omega, show m + 4 - 2 = m + 2 from by omega,
        show m + 4 - 0 = m + 2 + 2 from by omega, a_cl, a_cl, a_cl]
      push_cast
      ring
  · intro n hn
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      simp [e1]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      rw [a_cl, show m + 2 - 2 = m from by omega, show m + 2 - 1 = m + 1 from by omega]
