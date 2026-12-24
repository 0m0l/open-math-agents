import OMAReductions.R_mse_2751545_R1_H2_R1_H1_R1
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

private def W : Array ℤ := #[(-1 : ℤ), 3, 0, 0, 3, 0, (-2 : ℤ), 0, 0, (-2 : ℤ), 2, 2, 0, (-1 : ℤ), (-4 : ℤ), 1, 2, (-1 : ℤ), 5, 0, 0, (-6 : ℤ), 0, 0, 0, (-4 : ℤ), (-2 : ℤ), 2, (-1 : ℤ), 3, 0, (-1 : ℤ), (-1 : ℤ), 0, 0, 0, 4, 0, 2, 1, (-1 : ℤ), 2, 0, 2, 0, 0, (-2 : ℤ), 0, 0, 0, 0, (-1 : ℤ), 0, 1, (-2 : ℤ), 2, 2, 0, (-1 : ℤ), 0, 1, (-1 : ℤ), 0, 1, 0, 1, (-1 : ℤ), 2, 0, 0, 0, (-3 : ℤ), 2, 0, (-2 : ℤ), (-1 : ℤ), (-1 : ℤ), 1, 1, 3, 0, (-1 : ℤ), 1, 0, (-2 : ℤ), 0, (-3 : ℤ), (-2 : ℤ), (-1 : ℤ), (-2 : ℤ), 0, (-1 : ℤ), 3, 1, (-2 : ℤ), (-1 : ℤ), (-1 : ℤ), 0, 1, 1, 1, (-1 : ℤ), 6, 0, 3, (-1 : ℤ), (-3 : ℤ), 0, 0, 1, (-1 : ℤ), (-1 : ℤ), 1, 1, 0, 2, (-1 : ℤ), 0, 1, 0, (-3 : ℤ), (-2 : ℤ), 0, (-2 : ℤ), 6, 0, (-2 : ℤ), 0, (-4 : ℤ), (-2 : ℤ), (-1 : ℤ), (-2 : ℤ), 0, 2, 1, 0, (-2 : ℤ), 1, 0, 0, 0, 7, 1, 0, 1, 1, (-1 : ℤ), 2, 0, 5, (-1 : ℤ), 2, 1, (-3 : ℤ), 1, 0, (-1 : ℤ), 6, 1, 0, 0, 7, 3, (-1 : ℤ), (-2 : ℤ), 1, (-1 : ℤ), (-1 : ℤ), 0, 1, (-6 : ℤ), 4, (-1 : ℤ), (-1 : ℤ), 1, 1, 2, 1, 0, 3, 0, 7, 0, 3, 0, (-3 : ℤ), 2, (-1 : ℤ), 2, 0, 0, 3, 2, (-1 : ℤ), 0, 1, 4, 1, 0, 0]

private def checkEntry (idx : ℕ) : Bool :=
  let k := idx + 1001
  let t : ℤ := W.getD idx 0
  let p : ℤ := 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2
  0 ≤ p && isPrimeBool p.toNat

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi _
  let idx := k - 1001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 1001 = k by omega] at he
  set t : ℤ := W.getD idx 0
  set p : ℤ := 12 * (k : ℤ) + 3 - 2 * (3 * t + 1) ^ 2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨t, p.toNat, isPrimeBool_sound _ he.2, Int.toNat_of_nonneg he.1⟩
