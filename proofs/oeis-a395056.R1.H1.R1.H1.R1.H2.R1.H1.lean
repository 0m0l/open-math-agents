import OMAReductions.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1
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

private def ws : List ℕ :=
  [7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 3, 5, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11, 11, 3, 5, 7, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 3, 5, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 3, 5, 7, 3, 5, 7, 29, 11, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7]

private def checkPair (idx : ℕ) (p : ℕ) : Bool :=
  let m := 158 + 2 * idx
  isPrimeBool p && isPrimeBool (m - p) && (p + (m - p) == m)

private def checkAll (idx : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => checkPair idx p && checkAll (idx + 1) ps

private theorem ws_len : ws.length = 150 := by decide +kernel
private theorem ws_ok : checkAll 0 ws = true := by decide +kernel

private theorem checkAll_get (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : checkPair (s + i) (l[i]'hi) = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons p ps ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      rwa [hidx] at this

theorem OMA.solution : OMA.R_oeis_a395056_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hm1 hm2 he
  have hmod : m % 2 = 0 := Nat.even_iff.mp he
  let i := (m - 158) / 2
  have hi : i < ws.length := by rw [ws_len]; omega
  have hck := checkAll_get ws 0 i hi ws_ok
  simp only [Nat.zero_add, checkPair, Bool.and_eq_true, beq_iff_eq] at hck
  have hmeq : 158 + 2 * i = m := by omega
  rw [hmeq] at hck
  refine ⟨ws[i]'hi, m - ws[i]'hi, isPrimeBool_sound _ hck.1.1, isPrimeBool_sound _ hck.1.2, hck.2⟩

