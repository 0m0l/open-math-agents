-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1

/-! Certify mod-65536 affine drops and finite base n < 16384 for R1.H2.R2.H4.R1.H2.R1.H1. -/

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
    ([2367, 2407, 2495, 2671, 2687, 2791, 2887, 2927, 3103, 3239, 3487, 3535, 3695, 3815, 10559, 10727, 10907, 11035, 11247, 11431, 11727, 11823, 11887, 12007, 18523, 18559, 18919, 19099, 19111, 19135, 19151, 19231, 19367, 19547, 19687, 19707, 20127, 20207, 27039, 27119, 27303, 27343, 27423, 27559, 27675, 27739, 27879, 27903, 27951, 28095, 28191, 28319, 28327, 28351, 28447, 28507, 28527] : List ℕ).all (fun r =>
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
      ([2119, 2139, 2151, 2159, 2175, 2207, 2215, 2255, 2279, 2287, 2299, 2303, 2367, 2375, 2407, 2459, 2463, 2495, 2511, 2527, 2535, 2543, 2559, 2651, 2671, 2687, 2715, 2719, 2727, 2751, 2767, 2791, 2799, 2811, 2815, 2843, 2847, 2879, 2887, 2919, 2927, 2943, 2983, 3007, 3055, 3071, 3099, 3103, 3163, 3175, 3183, 3199, 3227, 3231, 3239, 3263, 3279, 3303, 3311, 3323, 3327, 3355, 3375, 3391, 3399, 3431, 3487, 3519, 3535, 3567, 3583, 3611, 3615, 3631, 3695, 3711, 3739, 3743, 3751, 3775, 3791, 3815, 3823, 3839, 3867, 3871, 3931, 3943, 3951, 3999, 4007, 4031] : List ℕ).all (fun r =>
        decide (1 < 8192 * q + r → (8192 * q + r) % 9 = 5 → scanT 90 (8192 * q + r) (8192 * q + r) = true))) = true := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H2_R1.H1 := by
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
