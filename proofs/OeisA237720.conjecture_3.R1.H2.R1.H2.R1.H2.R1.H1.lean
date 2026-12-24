import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [53, 47, 47, 47, 47, 43, 43, 41, 41, 41, 41, 37, 37, 37, 37, 37, 37, 31, 31, 29, 29, 29, 29, 29, 29, 23, 23, 23, 23, 19, 19, 17, 17, 17, 17, 13, 13, 11, 11, 11, 11, 7, 7, 5, 5, 3, 2, 2, 409, 409, 409, 409, 409, 409, 409, 401, 401, 401, 401, 397, 397, 397, 397, 397, 397, 397, 397, 389, 389, 389, 389, 389, 389, 383, 383, 383, 383, 379, 379, 379, 379, 379, 379, 373, 373, 373, 373, 373, 373, 367, 367, 367, 367, 367, 367, 367, 367, 359, 359, 359, 359, 359, 359, 353, 353, 353, 353, 349, 349, 347, 347, 347, 347, 347, 347, 347, 347, 347, 347, 337, 337, 337, 337, 337, 337, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 331, 317, 317, 317, 317, 313, 313, 311, 311, 311, 311, 307]
private def ws2 : List ℕ := [307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 307, 293, 293, 293, 293, 293, 293, 293, 293, 293, 293, 283, 283, 281, 281, 281, 281, 277, 277, 277, 277, 277, 277, 271, 271, 269, 269, 269, 269, 269, 269, 263, 263, 263, 263, 263, 263, 257, 257, 257, 257, 257, 257, 251, 251, 251, 251, 251, 251, 251, 251, 251, 251, 241, 241, 239, 239, 239, 239, 239, 239, 233, 233, 233, 233, 229, 229, 227, 227, 227, 227, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 223, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 211, 199, 199, 197, 197, 197, 197, 193, 193, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 181, 181, 179, 179, 179, 179, 179, 179, 173, 173, 173, 173, 173, 173, 167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  isPrimeBool w && (w < n) && isPrimeBool (Nat.sqrt (n + w))

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 10153 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 10303 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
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

theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn1 hn2
  by_cases hmid : n ≤ 10302
  · let i := n - 10153
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 10153 i hi ws1_ok
    have hneq : 10153 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, isPrimeBool_sound _ hck.1.1, hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 10303
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 10303 i hi ws2_ok
    have hneq : 10303 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, isPrimeBool_sound _ hck.1.1, hck.1.2, isPrimeBool_sound _ hck.2⟩
