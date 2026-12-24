import OMAReductions.R_oeis_a144590_R1_H1_R1_H2_R1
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

private def W : Array ℕ := #[10, 2, 0, 1, 3, 2, 7, 0, 1, 10, 0, 1, 4, 0, 1, 7, 2, 0, 1, 0, 1, 7, 0, 0, 1, 2, 2, 4, 0, 0, 1, 2, 2, 4, 3, 0, 1, 0, 1, 4, 0, 1, 10, 0, 0, 1, 2, 2, 10, 3, 0, 1, 0, 1, 4, 2, 3, 7, 3, 0, 1, 6, 2, 7, 6, 3, 22, 5, 0, 1, 0, 1, 7, 0, 1, 28, 2, 10, 4, 3, 4, 16, 9, 0, 1, 0, 1, 7, 2, 0, 1, 3, 0, 1, 0, 1, 7, 2, 0, 1]

private def checkEntry (idx : ℕ) : Bool :=
  let D := 30013 + 8 * idx
  let k := W.getD idx 0
  let s := (2 * k + 1) ^ 2
  s ≤ D && (D - s) % 4 == 0 && isPrimeBool ((D - s) / 4)

private def checkAll : Bool := (List.range 100).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a144590_R1_H1_R1_H2_R1.H1 := by
  intro D hlo hhi hmod
  let idx := (D - 30013) / 8
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show 30013 + 8 * idx = D by omega] at he
  set k := W.getD idx 0
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨hle, hdiv⟩, hpr⟩ := he
  exact ⟨k, (D - (2 * k + 1) ^ 2) / 4, by omega, Or.inl (isPrimeBool_sound _ hpr)⟩
