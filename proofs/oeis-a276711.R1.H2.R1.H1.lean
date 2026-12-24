import OMAReductions.R_oeis_a276711_R1_H2_R1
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

private def W : Array (ℕ × ℕ) := #[(8, 2), (3, 2), (2, 2), (1, 2), (6, 2), (7, 2), (2, 2), (3, 2), (4, 2), (1, 2), (30, 2), (1, 2), (2, 2), (9, 2), (2, 2), (7, 2), (24, 2), (3, 2), (4, 2), (3, 2), (8, 2), (1, 2), (6, 2), (1, 2), (2, 2), (15, 2), (2, 2), (5, 2), (6, 2), (3, 2), (8, 2), (3, 2), (8, 2), (5, 2), (6, 2), (5, 2), (4, 2), (9, 2), (4, 2), (1, 2), (12, 3), (7, 2), (2, 2), (21, 2), (6, 2), (5, 2), (6, 2), (3, 2), (16, 2), (9, 2), (8, 2), (1, 2), (12, 2), (9, 2), (2, 2), (15, 2), (6, 2), (7, 2), (6, 2), (1, 2), (38, 2), (21, 2), (2, 2), (5, 2), (36, 2), (25, 2), (4, 2), (3, 2), (10, 2), (7, 2), (42, 2), (7, 2), (8, 2), (9, 2), (4, 2), (5, 2), (12, 2), (1, 2), (20, 2), (9, 2), (2, 2), (1, 2), (18, 2), (5, 2), (2, 2), (3, 2), (6, 2), (1, 2), (24, 2), (3, 2), (2, 2), (9, 2), (4, 2), (11, 2), (6, 2), (3, 2), (4, 2), (21, 2), (10, 2), (1, 2), (12, 2), (1, 2), (2, 2), (9, 2), (2, 2), (5, 2), (18, 2), (1, 2), (10, 2), (3, 2), (2, 2), (5, 2), (6, 2), (1, 2), (4, 2), (3, 2), (2, 2), (25, 2), (30, 2), (1, 2), (10, 2), (3, 2), (2, 2), (5, 2), (18, 2), (5, 2), (14, 2), (3, 2), (4, 2), (7, 2), (12, 2), (5, 2), (14, 2), (15, 2), (4, 2), (7, 2), (6, 2), (5, 2), (10, 2), (9, 2), (8, 2), (11, 2), (6, 2), (5, 2), (8, 2), (33, 2), (12, 2), (1, 2), (6, 2), (7, 2), (2, 2), (27, 2), (12, 2), (1, 2), (6, 2), (3, 2), (2, 2), (9, 2), (10, 2), (11, 2), (30, 2), (3, 2), (4, 2), (21, 2), (8, 2), (17, 2), (12, 2), (1, 2), (4, 2), (21, 2), (2, 2), (1, 2), (24, 2), (19, 2), (2, 2), (3, 2), (8, 2), (5, 2), (24, 2), (1, 2), (10, 2), (9, 2), (2, 2), (5, 3), (18, 2), (23, 2), (4, 2), (3, 2), (6, 2), (1, 2), (48, 2), (5, 2), (2, 2), (9, 2), (4, 2), (5, 2), (24, 2), (1, 2), (10, 2), (9, 2)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 5001
  let t := W.getD idx (0, 0)
  let x := t.1
  let k := t.2
  2 ≤ k && x ^ k ≤ n && isPrimeBool (n - x ^ k)

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a276711_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 5001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 5001 = n by omega] at he
  set t := W.getD idx (0, 0)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨n - t.1 ^ t.2, t.1, t.2, isPrimeBool_sound _ he.2, he.1.1, Nat.sub_add_cancel he.1.2⟩
