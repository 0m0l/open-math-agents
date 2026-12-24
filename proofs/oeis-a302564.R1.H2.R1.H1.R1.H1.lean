import OMAReductions.R_oeis_a302564_R1_H2_R1_H1_R1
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

private def W : Array ℕ := #[5, 7, 6, 1, 7, 2, 17, 3, 1, 11, 2, 5, 1, 1, 2, 1, 3, 1, 6, 1, 5, 2, 6, 3, 1, 1, 2, 1, 3, 1, 1, 2, 1, 3, 1, 5, 2, 1, 3, 1, 5, 2, 5, 1, 1, 1, 2, 1, 3, 2, 1, 3, 1, 5, 1, 5, 2, 1, 1, 1, 2, 2, 3, 3, 6, 5, 5, 1, 6, 2, 7, 3, 10, 1, 1, 2, 2, 3, 1, 1, 2, 2, 3, 1, 6, 1, 5, 2, 6, 3, 1, 5, 2, 5, 3, 1, 10, 2, 5, 3, 1, 10, 1, 1, 1, 2, 2, 1, 3, 2, 5, 3, 5, 1, 6, 2, 7, 1, 10, 2, 1, 3, 2, 6, 1, 1, 2, 2, 3, 3, 6, 10, 1, 5, 2, 1, 3, 2, 10, 3, 5, 13, 6, 1, 1, 1, 2, 2, 3, 1, 1, 2, 2, 3, 3, 6, 7, 5, 1, 6, 1, 7, 2, 10, 1, 1, 2, 2, 3, 1, 6, 2, 5, 1, 6, 2, 7, 3, 1, 6, 1, 5, 2, 1, 1, 2, 2, 3, 1, 11, 2, 5, 3, 6, 6, 1, 5, 1, 1, 2]

private def checkEntry (idx : ℕ) : Bool :=
  let m := idx + 1667
  let b := W.getD idx 0
  2 * b + 1 ≤ m && isPrimeBool (6 * (m - 1 - 2 * b) + 5) && isPrimeBool (6 * b + 1)

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a302564_R1_H2_R1_H1_R1.H1 := by
  intro m hlo hhi
  let idx := m - 1667
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 1667 = m by omega] at he
  set b := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨m - 1 - 2 * b, b, by omega, isPrimeBool_sound _ he.1.2, isPrimeBool_sound _ he.2⟩
