import OMAReductions.R_oeis_a282135_R1_H1_R1_H2_R1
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

private def ws : List (ℕ × ℕ) :=
  [(3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (2, 2), (2, 2), (3, 3), (3, 5), (3, 7), (3, 11), (2, 2), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (3, 5), (3, 7), (3, 11), (3, 11), (2, 2), (3, 3), (3, 5), (3, 7), (3, 23), (3, 11), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (2, 2), (2, 2), (3, 3), (3, 5), (3, 7), (3, 11), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (2, 2), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (3, 5), (3, 7), (3, 11), (2, 2), (3, 3), (3, 5), (3, 7), (3, 19), (3, 11), (3, 13), (2, 2), (3, 3), (2, 2), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (3, 7), (3, 13), (3, 11), (3, 13), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (3, 7), (3, 29), (2, 2), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (3, 7), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (3, 5), (3, 7), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (3, 7), (2, 2), (3, 3), (3, 5), (3, 7), (3, 17), (2, 2), (2, 2), (3, 3), (3, 5), (3, 7), (3, 11), (2, 2), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3), (2, 2), (3, 3), (3, 5), (2, 2), (3, 3)]

private def checkTriple (idx : ℕ) (ab : ℕ × ℕ) : Bool :=
  let m := 157 + 2 * idx
  let a := ab.1
  let b := ab.2
  isPrimeBool a && isPrimeBool b && isPrimeBool (m - a - b) && (a + b + (m - a - b) == m)

private def checkAll (idx : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | ab :: rest => checkTriple idx ab && checkAll (idx + 1) rest

private theorem ws_len : ws.length = 150 := by decide +kernel
private theorem ws_ok : checkAll 0 ws = true := by decide +kernel

private theorem checkAll_get (l : List (ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : checkTriple (s + i) (l[i]'hi) = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons ab rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      rwa [hidx] at this

theorem OMA.solution : OMA.R_oeis_a282135_R1_H1_R1_H2_R1.H1 := by
  intro m hm1 hm2 ho
  have hmod : m % 2 = 1 := Nat.odd_iff.mp ho
  let i := (m - 157) / 2
  have hi : i < ws.length := by rw [ws_len]; omega
  have hck := checkAll_get ws 0 i hi ws_ok
  simp only [Nat.zero_add, checkTriple, Bool.and_eq_true, beq_iff_eq] at hck
  have hmeq : 157 + 2 * i = m := by omega
  rw [hmeq] at hck
  refine ⟨(ws[i]'hi).1, (ws[i]'hi).2, m - (ws[i]'hi).1 - (ws[i]'hi).2,
    isPrimeBool_sound _ hck.1.1.1, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, hck.2⟩

