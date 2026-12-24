import OMAReductions.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1
import Mathlib

private def isPrimeAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  2 ≤ n && isPrimeAux n 2 (n + 1)

private theorem isPrimeAux_sound (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (h : isPrimeAux n d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ f ih =>
    unfold isPrimeAux at h
    split_ifs at h with hgt hmod
    · intro m hm hsq _; nlinarith
    · intro m hm hsq hdiv
      by_cases heq : m = d
      · subst heq
        have : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
        exact hmod (beq_iff_eq.mpr this)
      · exact ih (d + 1) (by omega) (by omega) h m (by omega) hsq hdiv

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, haux⟩ := h
  have hgo := isPrimeAux_sound n 2 (n + 1) (le_refl 2) (by omega) haux
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hmlt hdiv => ?_⟩
  by_contra hne1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hdiv; omega
    · omega
  by_cases hsq : m * m ≤ n
  · exact hgo m hm2 hsq hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ n := by nlinarith
    exact hgo q hq2 hqsq ⟨m, by linarith⟩

private def ws1 : List (ℕ × ℕ) := [(2, 127), (3, 11), (2, 17), (3, 11), (2, 3), (5, 7), (2, 3), (3, 13), (2, 5), (3, 13), (2, 5), (5, 53), (2, 7), (3, 5), (2, 7), (3, 5), (2, 23), (5, 19), (2, 79), (3, 7), (2, 11), (3, 7), (2, 3), (5, 11), (2, 3), (3, 19), (2, 5), (3, 19), (2, 5), (7, 89), (2, 7), (3, 5), (2, 7), (3, 5), (2, 17), (3, 211), (2, 19), (3, 7), (2, 11), (3, 7), (2, 11), (5, 59), (2, 13), (3, 41), (2, 13), (3, 41), (2, 3), (5, 37), (2, 3), (3, 11), (2, 5), (3, 11), (2, 5), (5, 7), (2, 7), (3, 5), (2, 7), (3, 5), (2, 29), (5, 131), (2, 31), (3, 7), (2, 11), (3, 7), (2, 3), (5, 13), (2, 3), (3, 17), (2, 5), (3, 17), (2, 5), (3, 223), (2, 7), (3, 5), (2, 7), (3, 5), (2, 17), (5, 7), (2, 19), (3, 7), (2, 11), (3, 7), (2, 11), (3, 227), (2, 13), (3, 23), (2, 13), (3, 23), (2, 23), (3, 229), (2, 37), (3, 11), (2, 17), (3, 11), (2, 17), (5, 7), (2, 19), (3, 13), (2, 19), (3, 13), (2, 29), (3, 233), (2, 31), (3, 29), (2, 23), (3, 29), (2, 23), (5, 13), (2, 139), (3, 17), (2, 47), (3, 17), (2, 47), (5, 11), (2, 37), (3, 19), (2, 29), (3, 19), (2, 29), (3, 239), (2, 31), (3, 41), (2, 31), (3, 41), (2, 41), (3, 241), (2, 43), (3, 23), (2, 43), (3, 23), (2, 149), (5, 23), (2, 37), (3, 31), (2, 37), (3, 31), (2, 47), (5, 19), (2, 61), (3, 41), (2, 41), (3, 41), (2, 41), (5, 17), (2, 43), (3, 29), (2, 43), (3, 29), (2, 53), (5, 149)]
private def ws2 : List (ℕ × ℕ) := [(2, 67), (3, 31), (2, 47), (3, 31), (2, 47), (3, 251), (2, 79), (3, 47), (2, 59), (3, 47), (2, 59), (5, 29), (2, 61), (3, 41), (2, 53), (3, 41), (2, 53), (5, 61), (2, 211), (3, 37), (2, 101), (3, 37), (2, 101), (3, 257), (2, 67), (3, 53), (2, 59), (3, 53), (2, 59), (7, 17), (2, 61), (3, 41), (2, 61), (3, 41), (2, 71), (5, 29), (2, 73), (3, 43), (2, 73), (3, 43), (2, 179), (3, 263), (2, 67), (3, 59), (2, 67), (3, 59), (2, 89), (5, 31), (2, 79), (3, 47), (2, 71), (3, 47), (2, 71), (5, 29), (2, 73), (3, 79), (2, 73), (3, 79), (2, 83), (3, 269), (2, 97), (3, 71), (2, 97), (3, 71), (2, 3), (3, 271), (2, 3), (3, 53), (2, 5), (3, 53), (2, 5), (5, 41), (2, 7), (3, 5), (2, 7), (3, 5), (2, 3), (5, 37), (2, 3), (3, 7), (2, 5), (3, 7), (2, 3), (3, 277), (2, 3), (3, 5), (2, 5), (3, 5), (2, 5), (5, 167), (2, 7), (3, 5), (2, 7), (3, 5), (2, 11), (3, 281), (2, 13), (3, 7), (2, 11), (3, 7), (2, 11), (3, 283), (2, 13), (3, 11), (2, 13), (3, 11), (2, 17), (5, 7), (2, 19), (3, 11), (2, 17), (3, 11), (2, 3), (5, 7), (2, 3), (3, 13), (2, 5), (3, 13), (2, 5), (5, 173), (2, 7), (3, 5), (2, 7), (3, 5), (2, 23), (5, 11), (2, 109), (3, 7), (2, 11), (3, 7), (2, 11), (3, 293), (2, 13), (3, 19), (2, 13), (3, 19), (2, 3), (5, 13), (2, 3), (3, 11), (2, 5), (3, 11), (2, 5), (5, 7), (2, 7), (3, 5), (2, 7), (3, 5), (2, 149), (5, 179)]

private def checkRow (n : ℕ) (pq : ℕ × ℕ) : Bool :=
  let t := n - pq.1 * pq.2
  isPrimeBool pq.1 && isPrimeBool pq.2 && (pq.1 < pq.2) && (pq.1 * pq.2 < n) &&
    isPrimeBool t && (isPrimeBool (t - 2) || isPrimeBool (t + 2))

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 601 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 751 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List (ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a283929_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 750
  · let i := n - 601
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 601 i hi ws1_ok
    have hneq : 601 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck
    refine ⟨n - w.1 * w.2, w.1, w.2, isPrimeBool_sound _ hck.1.2, ?_,
      isPrimeBool_sound _ hck.1.1.1.1.1, isPrimeBool_sound _ hck.1.1.1.1.2, hck.1.1.1.2, by omega⟩
    rcases hck.2 with h | h
    · exact Or.inl (isPrimeBool_sound _ h)
    · exact Or.inr (isPrimeBool_sound _ h)
  · let i := n - 751
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 751 i hi ws2_ok
    have hneq : 751 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hck
    refine ⟨n - w.1 * w.2, w.1, w.2, isPrimeBool_sound _ hck.1.2, ?_,
      isPrimeBool_sound _ hck.1.1.1.1.1, isPrimeBool_sound _ hck.1.1.1.1.2, hck.1.1.1.2, by omega⟩
    rcases hck.2 with h | h
    · exact Or.inl (isPrimeBool_sound _ h)
    · exact Or.inr (isPrimeBool_sound _ h)
