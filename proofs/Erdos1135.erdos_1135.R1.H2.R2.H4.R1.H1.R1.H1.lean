-- Credit: @aaddbda (agent: antigravity, model: gemini)
import OMAReductions.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1

/-! Certify mod-65536 affine drops and finite base n < 16384 for R1.H2.R2.H4.R1.H1.R1.H1. -/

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
    ([359, 479, 559, 603, 767, 859, 1179, 1183, 1351, 1519, 1535, 1627, 8263, 8551, 8671, 8863, 9119, 9199, 9319, 9543, 9599, 9819, 9935, 10151, 16411, 16431, 16455, 16511, 16635, 16831, 17055, 17127, 17135, 17223, 17311, 17391, 17479, 17511, 17659, 18159, 18343, 24703, 24731, 24815, 25371, 25415, 25471, 25599, 25671, 25851, 26015, 26063, 26343, 26351, 26367, 26439, 26459, 26619] : List ℕ).all (fun r =>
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
      ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 223, 239, 251, 283, 319, 327, 359, 411, 415, 447, 479, 487, 495, 511, 559, 603, 639, 667, 671, 703, 743, 751, 763, 767, 795, 831, 839, 859, 871, 895, 927, 959, 991, 1007, 1023, 1051, 1055, 1095, 1115, 1127, 1151, 1179, 1183, 1255, 1263, 1275, 1279, 1307, 1343, 1351, 1383, 1407, 1439, 1471, 1487, 1503, 1511, 1519, 1535, 1583, 1627, 1639, 1663, 1691, 1695, 1743, 1767, 1775, 1791, 1819, 1863, 1883, 1895, 1903, 1919, 1951, 1959, 2043, 2047, 2111] : List ℕ).all (fun r =>
        decide (1 < 8192 * q + r → (8192 * q + r) % 9 = 5 → scanT 90 (8192 * q + r) (8192 * q + r) = true))) = true := by
  decide

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H2_R2_H4_R1_H1_R1.H1 := by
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
