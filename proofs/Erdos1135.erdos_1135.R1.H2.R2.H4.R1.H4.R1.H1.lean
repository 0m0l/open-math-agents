-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1

/-! Certify mod-65536 affine drops and finite base n < 16384 for R1.H2.R2.H4.R1.H4.R1.H1. -/

open CollatzConjecture

private def T (v : ℕ) : ℕ :=
  if v % 2 = 0 then v / 2 else (3 * v + 1) / 2

private def stepTAffine (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1 / 2, (3 * p.2 + 1) / 2)

private lemma T_affine_one {a b q : ℕ} (hd : 2 ∣ a) :
    T (a * q + b) = (stepTAffine (a, b)).1 * q + (stepTAffine (a, b)).2 := by
  rcases hd with ⟨a', rfl⟩
  rw [Nat.mul_assoc 2 a' q]
  by_cases hb : b % 2 = 0
  · have ha2 : 2 * a' / 2 = a' := by omega
    simp only [stepTAffine, if_pos hb, ha2]
    generalize a' * q = m
    have hmod : (2 * m + b) % 2 = 0 := by omega
    have heq : 2 * m + b = 2 * (m + b / 2) := by omega
    simp only [T, if_pos hmod]
    rw [heq, Nat.mul_div_cancel_left _ (by decide)]
  · have h3 : 3 * (2 * a') / 2 = 3 * a' := by
      calc
        3 * (2 * a') / 2 = 2 * (3 * a') / 2 := by congr 1; ring
        _ = 3 * a' := Nat.mul_div_cancel_left _ (by decide)
    simp only [stepTAffine, if_neg hb, h3, Nat.mul_assoc 3 a' q]
    generalize a' * q = m
    have hmod : (2 * m + b) % 2 ≠ 0 := by omega
    have heq : 3 * (2 * m + b) + 1 = 2 * (3 * m + (3 * b + 1) / 2) := by omega
    simp only [T, if_neg hmod]
    rw [heq, Nat.mul_div_cancel_left _ (by decide)]

private lemma stepTAffine_dvd {k a b : ℕ} (hd : 2 ^ (k + 1) ∣ a) :
    2 ^ k ∣ (stepTAffine (a, b)).1 := by
  rcases hd with ⟨c, rfl⟩
  have ha : 2 ^ (k + 1) * c = 2 * (2 ^ k * c) := by rw [pow_succ]; ring
  rw [ha]
  by_cases hb : b % 2 = 0
  · simp only [stepTAffine, if_pos hb]
    rw [Nat.mul_div_cancel_left _ (by decide)]
    exact ⟨c, rfl⟩
  · simp only [stepTAffine, if_neg hb]
    have h3 : 3 * (2 * (2 ^ k * c)) / 2 = 2 ^ k * (3 * c) := by
      calc
        3 * (2 * (2 ^ k * c)) / 2 = (2 * (2 ^ k * (3 * c))) / 2 := by congr 1; ring
        _ = 2 ^ k * (3 * c) := Nat.mul_div_cancel_left _ (by decide)
    rw [h3]
    exact ⟨3 * c, rfl⟩

private lemma T_affine_iter (k a b q : ℕ) (hd : 2 ^ k ∣ a) :
    T^[k] (a * q + b) = (stepTAffine^[k] (a, b)).1 * q + (stepTAffine^[k] (a, b)).2 := by
  induction k generalizing a b with
  | zero => simp
  | succ k ih =>
    have hd2 : 2 ∣ a := dvd_trans (by rw [pow_succ]; exact dvd_mul_left 2 (2 ^ k)) hd
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    rw [T_affine_one hd2]
    exact ih (stepTAffine (a, b)).1 (stepTAffine (a, b)).2 (stepTAffine_dvd hd)

private lemma elim_cert :
    ([6207, 6247, 6555, 6639, 6703, 6975, 7015, 7103, 7231, 7451, 7471, 7551, 7711, 7835, 7871, 7931, 8095, 14383, 14503, 14543, 14747, 15103, 15167, 15207, 15423, 15487, 15515, 15599, 15643, 15743, 15771, 15855, 16191, 22575, 22695, 22887, 23143, 23167, 23583, 23663, 23707, 23711, 23743, 23963, 24047, 24383, 24571, 30971, 30975, 31079, 31199, 31335, 31359, 31471, 31727, 31775, 32223, 32283, 32303, 32703, 32763] : List ℕ).all (fun r =>
      let p := stepTAffine^[16] (65536, r)
      decide (0 < r ∧ p.1 < 65536 ∧ p.2 < r)) = true := by
  decide

private def scanT : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, n, v =>
    let v2 := T v
    if v2 < n then true else scanT fuel n v2

private lemma scanT_sound (fuel n v : ℕ) (h : scanT fuel n v = true) :
    ∃ m : ℕ, T^[m] v < n := by
  induction fuel generalizing v with
  | zero => simp [scanT] at h
  | succ f ih =>
    simp only [scanT] at h
    split at h
    · rename_i hlt
      exact ⟨1, by simpa using hlt⟩
    · obtain ⟨m, hm⟩ := ih (T v) h
      exact ⟨m + 1, by simpa [Function.iterate_succ_apply] using hm⟩

private lemma small_cert :
    ([0, 1] : List ℕ).all (fun q =>
      ([6191, 6207, 6235, 6247, 6255, 6271, 6303, 6311, 6351, 6367, 6383, 6395, 6399, 6427, 6463, 6471, 6503, 6527, 6555, 6591, 6623, 6639, 6655, 6703, 6759, 6767, 6783, 6811, 6823, 6847, 6863, 6887, 6895, 6907, 6911, 6939, 6943, 6975, 7015, 7039, 7103, 7135, 7151, 7163, 7167, 7195, 7199, 7231, 7271, 7279, 7295, 7323, 7327, 7335, 7359, 7407, 7419, 7423, 7451, 7471, 7487, 7527, 7551, 7579, 7583, 7615, 7647, 7663, 7679, 7707, 7711, 7727, 7783, 7807, 7835, 7839, 7871, 7887, 7919, 7931, 7935, 7963, 7999, 8027, 8039, 8063, 8095, 8127, 8175, 8187, 8191] : List ℕ).all (fun r =>
        decide (1 < 8192 * q + r → (8192 * q + r) % 9 = 5 → scanT 90 (8192 * q + r) (8192 * q + r) = true))) = true := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H4_R1.H1 := by
  constructor
  · intro n hn
    have hcert := of_decide_eq_true (List.all_eq_true.mp elim_cert (n % 65536) hn)
    obtain ⟨_hrpos, hp1, hp2⟩ := hcert
    have hdvd : 2 ^ 16 ∣ 65536 := by decide
    have haff := T_affine_iter 16 65536 (n % 65536) (n / 65536) hdvd
    have hdiv : 65536 * (n / 65536) + n % 65536 = n := Nat.div_add_mod n 65536
    rw [hdiv] at haff
    have hltT : T^[16] n < n := by
      rw [haff]
      have hmul : (stepTAffine^[16] (65536, n % 65536)).1 * (n / 65536) ≤ 65536 * (n / 65536) :=
        Nat.mul_le_mul_right _ (le_of_lt hp1)
      omega
    obtain ⟨k, hk⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T (fun _ => rfl) n 16
    exact ⟨k, by rw [hk]; exact hltT⟩
  · intro n hn hlt h9 hL _hE32
    have hq : n / 8192 ∈ ([0, 1] : List ℕ) := by
      have : n / 8192 < 2 := by omega
      interval_cases n / 8192 <;> simp
    have hrow := List.all_eq_true.mp small_cert (n / 8192) hq
    have hcell := of_decide_eq_true (List.all_eq_true.mp hrow (n % 8192) hL)
    have hdiv : 8192 * (n / 8192) + n % 8192 = n := Nat.div_add_mod n 8192
    rw [hdiv] at hcell
    have hscan : scanT 90 n n = true := hcell hn h9
    obtain ⟨m, hm⟩ := scanT_sound 90 n n hscan
    obtain ⟨k, hk⟩ := OMA.R_Erdos1135_erdos_1135_R1.accelerated_iterate T (fun _ => rfl) n m
    exact ⟨k, by rw [hk]; exact hm⟩
