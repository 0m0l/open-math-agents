import OMAReductions.R_OeisA234642_conjecture_R2_H1_R2_H1_R1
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

private def W : Array ℕ := #[0, 5, 0, 0, 5, 0, 5, 7, 0, 0, 5, 0, 0, 5, 0, 0, 5, 0, 5, 7, 0, 0, 7, 0, 0, 5, 7, 0, 5, 0, 0, 5, 7, 0, 5, 0, 5, 7, 0, 0, 7, 19, 0, 5, 0, 0, 5, 0, 0, 5, 0, 0, 7, 0, 11, 13, 19, 0, 5, 0, 5, 7, 0, 0, 5, 0, 11, 11, 0, 0, 5, 0, 0, 5, 7, 0, 5, 0, 5, 7, 0, 0, 7, 0, 0, 5, 7, 11, 11, 0, 0, 5, 0, 0, 5, 0, 11, 11, 13, 0, 5, 0, 23, 11, 13, 0, 5, 0, 0, 5, 0, 5, 7, 0, 0, 5, 7, 11, 11, 0, 5, 7, 0, 0, 7, 0, 5, 7, 0, 0, 5, 0, 0, 5, 0, 0, 5, 7, 11, 11, 0, 0, 7, 0, 11, 13, 31, 0, 5, 0, 0, 5, 0, 5, 7, 0, 11, 13, 19, 0, 5, 7, 0, 5, 7, 0, 11, 0, 0, 5, 0, 0, 7, 0, 5, 7, 19, 0, 5, 7, 0, 5, 7, 0, 5, 0, 5, 7, 0, 0, 7, 0, 0]

private def checkEntry (idx : ℕ) : Bool :=
  let t := idx + 8
  if isPrimeBool t || isPrimeBool (2 * t - 3) then true
  else
    let p := W.getD idx 0
    p ≤ 2 * t - p && isPrimeBool p && isPrimeBool (2 * t - p)

private def checkAll : Bool := (List.range 193).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_OeisA234642_conjecture_R2_H1_R2_H1_R1.H1 := by
  intro t hlo hhi hnp1 hnp2
  let idx := t - 8
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 8 = t by omega] at he
  have h1 : isPrimeBool t = false := by
    cases hv : isPrimeBool t
    · rfl
    · exact absurd (isPrimeBool_sound _ hv) hnp1
  have h2 : isPrimeBool (2 * t - 3) = false := by
    cases hv : isPrimeBool (2 * t - 3)
    · rfl
    · exact absurd (isPrimeBool_sound _ hv) hnp2
  simp only [h1, h2, Bool.or_false, Bool.false_eq_true, ite_false] at he
  set p := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨p, 2 * t - p, he.1.1, isPrimeBool_sound _ he.1.2, isPrimeBool_sound _ he.2, by omega⟩
