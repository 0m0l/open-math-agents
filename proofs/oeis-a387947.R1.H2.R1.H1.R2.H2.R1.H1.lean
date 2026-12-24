import OMAReductions.R_oeis_a387947_R1_H2_R1_H1_R2_H2_R1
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

private theorem isPrimeAux_complete (n d fuel : ℕ) (hd : 2 ≤ d) (hnd : d ≤ n) (hfuel : n < d + fuel)
    (hp : n.Prime) : isPrimeAux n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold isPrimeAux
    split_ifs with hgt hmod
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
      have hlt : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · have hlt : d < n := by
        have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
        nlinarith
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have := isPrimeAux_complete n 2 (n + 1) (le_refl 2) hp.two_le (by omega) hp
  exact ⟨hp.two_le, this⟩

private def W : Array ℕ := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 3, 0, 2, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 0, 0, 0, 5, 2, 0, 6, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 7, 0, 0, 0, 3, 5, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 3, 5, 0, 0, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def checkEntry (idx : ℕ) : Bool :=
  let k := idx + 8
  if isPrimeBool (6 * k + 5) && !isPrimeBool (12 * k + 7) && !isPrimeBool (12 * k + 5) then
    let a := W.getD idx 0
    2 ≤ a && a ≤ 2 * k && isPrimeBool (6 * a + 1) && isPrimeBool (6 * (2 * k + 1 - a) + 5)
  else true

private def checkAll : Bool := (List.range 293).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a387947_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro k hlo hhi hp1 hnp1 hnp2
  let idx := k - 8
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 8 = k by omega] at he
  have h1 : isPrimeBool (6 * k + 5) = true := isPrimeBool_complete _ hp1
  have h2 : isPrimeBool (12 * k + 7) = false := by
    cases hv : isPrimeBool (12 * k + 7)
    · rfl
    · exact absurd (isPrimeBool_sound _ hv) hnp1
  have h3 : isPrimeBool (12 * k + 5) = false := by
    cases hv : isPrimeBool (12 * k + 5)
    · rfl
    · exact absurd (isPrimeBool_sound _ hv) hnp2
  simp only [h1, h2, h3, Bool.not_false, Bool.and_true, ite_true] at he
  set a := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨a, he.1.1.1, he.1.1.2, isPrimeBool_sound _ he.1.2, isPrimeBool_sound _ he.2⟩
