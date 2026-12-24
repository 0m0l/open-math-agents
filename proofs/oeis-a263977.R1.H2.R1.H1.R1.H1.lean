import OMAReductions.R_oeis_a263977_R1_H2_R1_H1_R1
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

private def W : Array (ℕ × ℕ) := #[(2, 11), (2, 3), (2, 13), (2, 19), (2, 43), (2, 5), (2, 3), (2, 3), (2, 41), (2, 3), (2, 11), (2, 5), (2, 13), (2, 19), (2, 7), (2, 19), (2, 7), (2, 5), (2, 5), (2, 3), (2, 5), (2, 3), (2, 7), (2, 19), (2, 11), (2, 41), (2, 37), (2, 7), (2, 19), (2, 11), (2, 5), (2, 23), (2, 5), (2, 5), (2, 3), (2, 5), (2, 3), (2, 7), (2, 11), (2, 11), (2, 19), (2, 7), (2, 5), (2, 5), (2, 11), (2, 29), (2, 13), (2, 13), (2, 31), (2, 3), (2, 11), (2, 7), (2, 3), (2, 29), (2, 11), (2, 41), (2, 5), (2, 5), (2, 41), (2, 13), (2, 19), (2, 7), (2, 5), (2, 5), (2, 7), (2, 31), (2, 43), (2, 7), (2, 41), (2, 23), (2, 5), (2, 5), (2, 7), (2, 41), (2, 7), (2, 11), (2, 5), (2, 5), (2, 29), (2, 17), (2, 29), (2, 13), (2, 13), (2, 5), (2, 11), (2, 5), (2, 7), (2, 3), (2, 29), (2, 17), (2, 11), (2, 3), (2, 7), (2, 19), (2, 11), (2, 11), (2, 7), (2, 17), (2, 29), (2, 11), (2, 5), (2, 5), (2, 13), (2, 11), (2, 7), (2, 5), (2, 3), (2, 7), (2, 5), (2, 11), (2, 5), (2, 3), (2, 17), (2, 19), (2, 19), (2, 41), (2, 17), (2, 3), (2, 29), (2, 13), (2, 19), (2, 3), (2, 17), (2, 5), (2, 7), (2, 19), (2, 7), (2, 3), (2, 19), (2, 17), (2, 31), (2, 5), (2, 3), (2, 19), (2, 11), (2, 41), (2, 5), (2, 37), (2, 11), (2, 7), (2, 31), (2, 47), (2, 17), (2, 31), (2, 7), (2, 11), (2, 5), (2, 17), (2, 5), (2, 31)]

private def checkEntry (idx : ℕ) : Bool :=
  let d := 302 + 2 * idx
  let tp := W.getD idx (0, 0)
  let t := tp.1
  let p := tp.2
  1 < t && isPrimeBool p && isPrimeBool ((d * t) ^ 2 + p ^ 2)

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a263977_R1_H2_R1_H1_R1.H1 := by
  intro d hlo hhi hpar
  have hmod : d % 2 = 0 := Nat.even_iff.mp hpar
  let idx := (d - 302) / 2
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show 302 + 2 * idx = d by omega] at he
  set tp := W.getD idx (0, 0)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨tp.1, tp.2, he.1.1, isPrimeBool_sound _ he.1.2, isPrimeBool_sound _ he.2⟩
