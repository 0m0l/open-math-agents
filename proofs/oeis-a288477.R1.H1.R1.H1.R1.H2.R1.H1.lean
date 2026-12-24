import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1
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

private def W : Array ℕ := #[7, 3, 1, 2, 3, 1, 4, 1, 2, 9, 3, 2, 4, 2, 1, 1, 6, 3, 6, 5, 1, 2, 1, 2, 8, 1, 7, 5, 1, 1, 3, 6, 7, 9, 5, 4, 2, 3, 5, 7, 3, 2, 2, 9, 1, 2, 14, 3, 6, 1, 1, 3, 2, 1, 1, 1, 7, 1, 2, 3, 2, 6, 1, 9, 3, 4, 2, 3, 1, 8, 3, 10, 1, 5, 9, 1, 4, 1, 2, 1, 3, 7, 1, 1, 1, 2, 3, 3, 1, 3, 2, 2, 1, 1, 5, 3, 3, 4, 1, 1]

private def checkEntry (idx : ℕ) : Bool :=
  let m := 16392 + 12 * idx
  let k := W.getD idx 0
  1 ≤ k && isPrimeBool (if k % 2 == 0 then m + 2 ^ k + 1 else m + 2 ^ k - 1)

private def checkAll : Bool := (List.range 100).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi h4 h3
  let idx := (m - 16392) / 12
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show 16392 + 12 * idx = m by omega] at he
  set k := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  refine ⟨k, he.1, ?_⟩
  by_cases hpar : k % 2 = 0
  · rw [if_pos hpar]
    have := he.2
    rw [show (k % 2 == 0) = true by simp [hpar], if_pos rfl] at this
    exact isPrimeBool_sound _ this
  · rw [if_neg hpar]
    have := he.2
    rw [show (k % 2 == 0) = false by simp [hpar], if_neg Bool.false_ne_true] at this
    exact isPrimeBool_sound _ this
