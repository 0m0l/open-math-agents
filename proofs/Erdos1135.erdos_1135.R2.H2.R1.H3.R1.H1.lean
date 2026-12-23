-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1

namespace OMA.P_Erdos1135_erdos_1135_R2_H2_R1_H3_R1_H1

private def cstep (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def astep (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.2 % 2 = 0 then (st.1 / 2, st.2 / 2) else (3 * (st.1 / 2), (3 * st.2 + 1) / 2)

private def astate (r : ℕ) : ℕ → ℕ × ℕ
  | 0 => (256, r)
  | j + 1 => astep (astate r j)

private def L19 : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

private lemma astate_dvd (r j : ℕ) (hj : j ≤ 8) :
    2 ^ (8 - j) ∣ (astate r j).1 := by
  induction j with
  | zero => exact ⟨1, by simp [astate]⟩
  | succ j ih =>
    have hj' : j ≤ 8 := by omega
    obtain ⟨c, hc⟩ := ih hj'
    have hpow : 2 ^ (8 - j) = 2 ^ (8 - (j + 1)) * 2 := by
      have h1 : 8 - j = 8 - (j + 1) + 1 := by omega
      rw [h1, pow_succ]
    rw [hpow] at hc
    have hdiv : (astate r j).1 / 2 = 2 ^ (8 - (j + 1)) * c := by
      rw [hc, mul_right_comm, Nat.mul_div_cancel _ (by norm_num)]
    simp only [astate, astep]
    split_ifs
    · exact ⟨c, hdiv⟩
    · exact ⟨3 * c, by rw [hdiv]; ring⟩

private lemma cstep_iterate_eq (q r j : ℕ) (hj : j ≤ 8) :
    cstep^[j] (256 * q + r) = (astate r j).1 * q + (astate r j).2 := by
  induction j with
  | zero => simp [astate]
  | succ j ih =>
    have hj' : j ≤ 8 := by omega
    rw [Function.iterate_succ_apply', ih hj']
    have hdvd : 2 ∣ (astate r j).1 := by
      have h1 : 2 ^ (8 - j) ∣ (astate r j).1 := astate_dvd r j hj'
      have h2 : 2 ∣ 2 ^ (8 - j) := dvd_pow_self 2 (by omega)
      exact dvd_trans h2 h1
    obtain ⟨a, ha⟩ := hdvd
    simp only [astate, astep, cstep]
    rw [ha]
    have ha2 : 2 * a / 2 = a := by omega
    by_cases hb : (astate r j).2 % 2 = 0
    · rw [if_pos hb]
      dsimp only
      rw [ha2, mul_assoc 2 a q]
      have hv : (2 * (a * q) + (astate r j).2) % 2 = 0 := by omega
      rw [if_pos hv]
      omega
    · rw [if_neg hb]
      dsimp only
      rw [ha2, mul_assoc 2 a q, mul_assoc 3 a q]
      have hv : (2 * (a * q) + (astate r j).2) % 2 ≠ 0 := by omega
      rw [if_neg hv]
      omega

private lemma cert_ok :
    ∀ r ∈ List.range 256, r % 4 = 3 → r ∉ L19 →
      ∃ j ∈ List.range 8,
        (astate r (j + 1)).1 < 256 ∧
        (astate r (j + 1)).1 * 32 + (astate r (j + 1)).2 < 256 * 32 + r := by
  decide +kernel

end OMA.P_Erdos1135_erdos_1135_R2_H2_R1_H3_R1_H1

open OMA.P_Erdos1135_erdos_1135_R2_H2_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1.H1 := by
  dsimp only [OMA.R_Erdos1135_erdos_1135_R2_H2_R1_H3_R1.H1]
  intro n hn h4 hmem
  set q := n / 256
  set r := n % 256
  have hr256 : r < 256 := Nat.mod_lt n (by norm_num)
  have hr_mem : r ∈ List.range 256 := List.mem_range.mpr hr256
  have hr4 : r % 4 = 3 := by omega
  have hq_ge : 32 ≤ q := by omega
  have hn_eq : 256 * q + r = n := Nat.div_add_mod n 256
  obtain ⟨j, hj_mem, hA, h32⟩ := cert_ok r hr_mem hr4 hmem
  have hj_lt : j < 8 := List.mem_range.mp hj_mem
  refine ⟨j + 1, by omega, by omega, ?_⟩
  change cstep^[j + 1] n < n
  rw [← hn_eq, cstep_iterate_eq q r (j + 1) (by omega)]
  set A := (astate r (j + 1)).1
  set B := (astate r (j + 1)).2
  have hq_eq : q = 32 + (q - 32) := by omega
  have h1 : A * q = A * 32 + A * (q - 32) := by rw [← mul_add, ← hq_eq]
  have h2 : 256 * q = 256 * 32 + 256 * (q - 32) := by rw [← mul_add, ← hq_eq]
  have hmul : A * (q - 32) ≤ 256 * (q - 32) := Nat.mul_le_mul_right (q - 32) (le_of_lt hA)
  calc A * q + B
      = A * 32 + B + A * (q - 32) := by rw [h1]; omega
    _ < 256 * 32 + r + A * (q - 32) := by omega
    _ ≤ 256 * 32 + r + 256 * (q - 32) := by omega
    _ = 256 * q + r := by rw [h2]; omega
