import OMAReductions.R_oeis_a189025_R1_H2_R1_H2_R1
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

private def ws : List ℕ := [151, 151, 157, 157, 157, 163, 163, 167, 167, 167, 173, 173, 173, 179, 181, 181, 181, 181, 181, 191, 193, 193, 197, 199, 199, 199, 199, 199, 199, 211, 211, 211, 211, 211, 211, 223, 223, 227, 229, 229, 233, 233, 233, 239, 241, 241, 241, 241, 241, 251, 251, 251, 257, 257, 257, 263, 263, 263, 269, 271, 271, 271, 277, 277, 281, 283, 283, 283, 283, 283, 293, 293, 293, 293, 293, 293, 293, 307, 307, 311, 313, 313, 317, 317, 317, 317, 317, 317, 317, 331, 331, 331, 337, 337, 337, 337, 337, 347, 349, 349, 353, 353, 353, 359, 359, 359, 359, 367, 367, 367, 373, 373, 373, 379, 379, 383, 383, 383, 389, 389, 389, 389, 397, 397, 401, 401, 401, 401, 409, 409, 409, 409, 409, 419, 421, 421, 421, 421, 421, 431, 433, 433, 433, 439, 439, 443, 443, 443, 449, 449]

private def checkRow (n w : ℕ) : Bool :=
  isPrimeBool w && (w ≤ n) && ((n - w) ^ 2 < 4 * n)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 2) rest

private theorem ws_len : ws.length = 150 := by decide +kernel
private theorem ws_ok : checkAll 153 ws = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + 2 * i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 2) j (by simpa using hi) h.2
      have hidx : s + 2 + 2 * j = s + 2 * (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a189025_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 ho _
  have hmod : n % 2 = 1 := Nat.odd_iff.mp ho
  let i := (n - 153) / 2
  have hi : i < ws.length := by rw [ws_len]; omega
  obtain ⟨w, hck⟩ := checkAll_exists ws 153 i hi ws_ok
  have hneq : 153 + 2 * i = n := by omega
  rw [hneq] at hck
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
  exact ⟨w, isPrimeBool_sound _ hck.1.1, hck.1.2, hck.2⟩
