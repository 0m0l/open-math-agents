import OMAReductions.R_oeis_a083338_R1_H2_R1_H1_R1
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

private def W : Array (ℕ × ℕ) := #[(0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 13), (0, 0), (0, 0), (0, 0), (3, 13), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 7), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 11), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 7), (0, 0), (0, 0), (0, 0), (3, 11), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 7), (0, 0), (0, 0), (0, 0), (3, 11), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 11), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 5), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0), (3, 3), (0, 0), (0, 0), (0, 0), (3, 7), (0, 0), (0, 0), (0, 0), (2, 2), (0, 0), (0, 0), (0, 0)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 7
  if n % 4 == 1 then
    let t := W.getD idx (0, 0)
    t.1 + t.2 ≤ n && isPrimeBool t.1 && isPrimeBool t.2 && isPrimeBool (n - t.1 - t.2)
  else true

private def checkAll : Bool := (List.range 294).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a083338_R1_H2_R1_H1_R1.H1 := by
  intro n _ hlo hhi hmod
  let idx := n - 7
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 7 = n by omega] at he
  simp only [hmod, beq_self_eq_true, ite_true] at he
  set t := W.getD idx (0, 0)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨hle, h1⟩, h2⟩, h3⟩ := he
  exact ⟨t.1, t.2, n - t.1 - t.2, isPrimeBool_sound _ h1, isPrimeBool_sound _ h2, isPrimeBool_sound _ h3, by omega⟩
