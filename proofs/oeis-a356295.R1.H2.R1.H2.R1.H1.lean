import OMAReductions.R_oeis_a356295_R1_H2_R1_H2_R1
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

private def W : Array ℕ := #[424, 427, 416, 421, 428, 417, 420, 425, 426, 427, 418, 423, 420, 401, 402, 427, 400, 425, 418, 427, 428, 415, 404, 425, 418, 421, 422, 421, 428, 381, 412, 427, 404, 423, 428, 411, 334, 427, 426, 427, 424, 399, 426, 409, 428, 427, 424, 419, 414, 401, 318, 423, 412, 425, 426, 421, 414, 327, 388, 401, 426, 409, 414, 421, 398, 423, 420, 427, 428, 427, 422, 377, 354, 389, 428, 411, 410, 401, 426, 427, 422, 387, 422, 413, 412, 419, 428, 409, 418, 425, 414, 409, 404, 421, 428, 419, 420, 427, 428, 411, 428, 423, 406, 421, 428, 421, 418, 377, 414, 413, 426, 345, 424, 425, 372, 419, 420, 427, 424, 401, 378, 425, 426, 423, 428, 357, 390, 427, 414, 423, 424, 423, 424, 391, 416, 423, 404, 425, 424, 427, 422, 427, 424, 381, 426, 409, 422, 421, 404, 423]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 78526385
  let j := W.getD idx 0
  j ^ 3 ≤ n && isPrimeBool (n - j ^ 3)

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a356295_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 78526385
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 78526385 = n by omega] at he
  set j := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact Or.inr ⟨j, n - j ^ 3, isPrimeBool_sound _ he.2, (Nat.add_sub_cancel' he.1).symm⟩
