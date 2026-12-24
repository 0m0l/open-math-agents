import OMAReductions.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1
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

private def W : Array ℕ := #[199, 197, 197, 197, 197, 193, 193, 191, 191, 191, 191, 191, 191, 191, 191, 191, 191, 181, 181, 179, 179, 179, 179, 179, 179, 173, 173, 173, 173, 173, 173, 167, 167, 167, 167, 163, 163, 163, 163, 163, 163, 157, 157, 157, 157, 157, 157, 151, 151, 149, 149, 149, 149, 149, 149, 149, 149, 149, 149, 139, 139, 137, 137, 137, 137, 137, 137, 131, 131, 131, 131, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 127, 113, 113, 113, 113, 109, 109, 107, 107, 107, 107, 103, 103, 101, 101, 101, 101, 97, 97, 97, 97, 97, 97, 97, 97, 89, 89, 89, 89, 89, 89, 83, 83, 83, 83, 79, 79, 79, 79, 79, 79, 73, 73, 71, 71, 71, 71, 67, 67, 67, 67, 67, 67, 61, 61, 59, 59, 59, 59, 59, 59, 53, 53, 53, 53, 53]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 10003
  let p := W.getD idx 0
  p < n && isPrimeBool p && isPrimeBool (Nat.sqrt (n + p))

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA237720_conjecture_3_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 10003
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 10003 = n by omega] at he
  set p := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨p, isPrimeBool_sound _ he.1.2, he.1.1, isPrimeBool_sound _ he.2⟩
