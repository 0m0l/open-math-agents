import OMAReductions.R_oeis_a213187_R1_H1_R1_H2_R1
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

private def ws1 : List ℕ := [163, 157, 167, 167, 163, 173, 167, 163, 179, 167, 181, 167, 173, 181, 173, 179, 181, 173, 181, 193, 179, 181, 193, 179, 181, 181, 191, 193, 211, 191, 191, 193, 197, 197, 199, 191, 193, 193, 197, 197, 199, 197, 199, 199, 227, 211, 211, 227, 211, 211, 233, 223, 223, 227, 223, 211, 227, 227, 229, 233, 233, 223, 239, 227, 229, 251, 233, 223, 251, 227, 229, 227, 229, 229, 233, 233, 241, 233, 239, 241, 239, 241, 277, 239, 241, 241, 251, 257, 277, 251, 251, 271, 257, 257, 271, 251, 263, 277, 257, 269, 271, 257, 277, 277, 263, 271, 283, 263, 271, 307, 269, 271, 307, 269, 271, 271, 281, 277, 277, 281, 281, 277, 293, 281, 283, 281, 283, 283, 311, 293, 331, 293, 293, 307, 311, 311, 307, 293, 307, 307, 311, 311, 313, 317, 307, 331, 311, 313, 331, 317]
private def ws2 : List ℕ := [331, 307, 347, 311, 313, 311, 313, 313, 317, 317, 349, 317, 353, 331, 347, 331, 331, 353, 331, 337, 359, 337, 349, 347, 347, 331, 347, 349, 337, 353, 359, 337, 359, 347, 349, 389, 347, 349, 419, 353, 379, 347, 349, 349, 353, 353, 367, 353, 359, 373, 359, 367, 367, 359, 367, 373, 431, 367, 379, 383, 373, 367, 383, 379, 373, 383, 397, 373, 389, 383, 379, 401, 383, 379, 401, 383, 397, 383, 389, 397, 389, 401, 397, 389, 397, 409, 401, 397, 409, 401, 409, 397, 443, 401, 421, 401, 421, 409, 419, 409, 433, 431, 419, 409, 419, 421, 457, 443, 419, 421, 431, 433, 439, 419, 421, 421, 443, 449, 439, 431, 431, 433, 467, 439, 439, 431, 433, 433, 449, 439, 439, 443, 443, 439, 449, 443, 463, 443, 449, 457, 449, 461, 457, 449, 457, 463, 461, 457, 487, 461]

private def checkRow (n q : ℕ) : Bool :=
  (n < q) && isPrimeBool q && isPrimeBool (2 * (n + 1) - q) && ((q + 1) % 4 != 0 || q < 2 * n - 1)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | q :: rest => checkRow n q && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 155 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 305 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons q rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨q, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a213187_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 304
  · let i := n - 155
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 155 i hi ws1_ok
    have hneq : 155 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hck
    refine ⟨w, hck.1.1.1, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, ?_⟩
    intro hdvd
    rcases hck.2 with hne | hlt
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
    · exact hlt
  · let i := n - 305
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 305 i hi ws2_ok
    have hneq : 305 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hck
    refine ⟨w, hck.1.1.1, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, ?_⟩
    intro hdvd
    rcases hck.2 with hne | hlt
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hne
    · exact hlt
