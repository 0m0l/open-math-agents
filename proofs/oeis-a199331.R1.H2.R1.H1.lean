import OMAReductions.R_oeis_a199331_R1_H2_R1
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

private def W : Array (ℕ × ℕ × ℕ × ℕ) := #[(2, 3, 5, 19), (3, 3, 3, 31), (2, 5, 3, 31), (2, 5, 2, 47), (2, 5, 5, 19), (3, 5, 7, 13), (2, 7, 3, 31), (2, 7, 2, 47), (2, 7, 5, 19), (2, 2, 2, 53), (2, 13, 5, 17), (2, 3, 2, 53), (2, 11, 7, 13), (3, 7, 3, 31), (2, 2, 3, 37), (2, 5, 2, 53), (2, 3, 3, 37), (3, 11, 5, 17), (2, 2, 5, 23), (2, 7, 2, 53), (2, 3, 5, 23), (2, 2, 2, 59), (2, 2, 7, 17), (2, 3, 2, 59), (2, 2, 11, 11), (2, 2, 2, 61), (2, 2, 3, 41), (2, 3, 2, 61), (2, 3, 3, 41), (3, 3, 11, 11), (2, 5, 11, 11), (2, 5, 2, 61), (2, 2, 3, 43), (3, 5, 7, 17), (2, 3, 3, 43), (2, 7, 2, 61), (2, 2, 7, 19), (2, 2, 2, 67), (2, 3, 7, 19), (2, 3, 2, 67), (2, 11, 7, 17), (3, 3, 7, 19), (2, 5, 7, 19), (2, 5, 2, 67), (2, 2, 3, 47), (2, 2, 2, 71), (2, 2, 11, 13), (2, 3, 2, 71), (2, 2, 5, 29), (2, 2, 2, 73), (2, 3, 5, 29), (2, 3, 2, 73), (2, 5, 11, 13), (3, 3, 5, 29), (2, 5, 5, 29), (2, 5, 2, 73), (2, 7, 11, 13), (3, 5, 11, 13), (2, 2, 5, 31), (2, 7, 2, 73), (2, 3, 5, 31), (2, 2, 2, 79), (2, 2, 3, 53), (2, 3, 2, 79), (2, 2, 7, 23), (3, 7, 5, 29), (2, 3, 7, 23), (2, 5, 2, 79), (2, 5, 3, 53), (2, 2, 2, 83), (2, 5, 7, 23), (2, 3, 2, 83), (2, 2, 13, 13), (3, 5, 3, 53), (2, 3, 13, 13), (2, 5, 2, 83), (2, 11, 5, 31), (3, 3, 13, 13), (2, 5, 13, 13), (2, 7, 2, 83), (2, 2, 3, 59), (2, 2, 2, 89), (2, 3, 3, 59), (2, 3, 2, 89), (2, 13, 3, 53), (3, 3, 3, 59), (2, 2, 3, 61), (2, 5, 2, 89), (2, 2, 5, 37), (3, 7, 13, 13), (2, 2, 11, 17), (2, 7, 2, 89), (2, 3, 11, 17), (3, 3, 5, 37), (2, 5, 5, 37), (2, 19, 2, 79), (2, 5, 11, 17), (2, 2, 2, 97), (2, 7, 5, 37), (2, 3, 2, 97), (2, 7, 11, 17), (3, 5, 11, 17), (2, 13, 3, 59), (2, 5, 2, 97), (2, 2, 3, 67), (2, 2, 2, 101), (2, 2, 7, 29), (2, 3, 2, 101), (2, 2, 5, 41), (2, 2, 2, 103), (2, 3, 5, 41), (2, 3, 2, 103), (2, 2, 11, 19), (3, 3, 5, 41), (2, 3, 11, 19), (2, 5, 2, 103), (2, 2, 3, 71), (2, 2, 2, 107), (2, 2, 5, 43), (2, 3, 2, 107), (2, 2, 7, 31), (2, 2, 2, 109), (2, 2, 3, 73), (2, 3, 2, 109), (2, 2, 13, 17), (3, 3, 7, 31), (2, 3, 13, 17), (2, 5, 2, 109), (2, 5, 3, 73), (2, 2, 2, 113), (2, 5, 13, 17), (2, 3, 2, 113), (2, 7, 3, 73), (3, 5, 3, 73), (2, 7, 13, 17), (2, 5, 2, 113), (2, 11, 5, 43), (3, 7, 7, 31), (2, 2, 5, 47), (2, 7, 2, 113), (2, 2, 3, 79), (3, 7, 13, 17), (2, 3, 3, 79), (2, 13, 2, 109), (2, 5, 5, 47), (3, 3, 3, 79), (2, 5, 3, 79), (2, 11, 2, 113), (2, 7, 5, 47), (3, 5, 5, 47), (2, 2, 13, 19), (2, 13, 2, 113), (2, 2, 3, 83), (3, 11, 13, 17), (2, 3, 3, 83), (2, 19, 2, 109), (2, 2, 11, 23), (2, 2, 2, 127), (2, 3, 11, 23), (2, 3, 2, 127), (2, 7, 13, 19), (3, 3, 11, 23), (2, 2, 7, 37), (2, 5, 2, 127), (2, 3, 7, 37), (2, 2, 2, 131), (2, 7, 11, 23), (2, 3, 2, 131), (2, 2, 5, 53), (3, 7, 3, 83), (2, 2, 3, 89), (2, 5, 2, 131), (2, 3, 3, 89), (3, 3, 5, 53), (2, 5, 5, 53), (2, 7, 2, 131), (2, 5, 3, 89), (2, 2, 2, 137), (2, 7, 5, 53), (2, 3, 2, 137), (2, 7, 3, 89), (2, 2, 2, 139), (2, 17, 3, 83), (2, 3, 2, 139), (2, 13, 7, 37), (3, 7, 5, 53), (2, 11, 5, 53), (2, 5, 2, 139), (2, 11, 3, 89), (3, 23, 13, 17), (2, 2, 7, 41), (2, 7, 2, 139), (2, 2, 17, 17), (3, 19, 3, 79), (2, 2, 3, 97), (2, 11, 2, 137), (2, 3, 3, 97), (3, 3, 17, 17), (2, 2, 5, 59), (2, 11, 2, 139)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 101
  let t := W.getD idx (0, 0, 0, 0)
  let p1 := t.1
  let q1 := t.2.1
  let p2 := t.2.2.1
  let q2 := t.2.2.2
  isPrimeBool p1 && isPrimeBool q1 && isPrimeBool p2 && isPrimeBool q2 &&
  p1 * q1 + p2 * q2 == n

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a199331_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 101
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 101 = n by omega] at he
  set t := W.getD idx (0, 0, 0, 0)
  simp only [Bool.and_eq_true, beq_iff_eq] at he
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hsum⟩ := he
  exact ⟨t.1 * t.2.1, t.2.2.1 * t.2.2.2,
    ⟨t.1, t.2.1, isPrimeBool_sound _ h1, isPrimeBool_sound _ h2, rfl⟩,
    ⟨t.2.2.1, t.2.2.2, isPrimeBool_sound _ h3, isPrimeBool_sound _ h4, rfl⟩,
    hsum⟩
