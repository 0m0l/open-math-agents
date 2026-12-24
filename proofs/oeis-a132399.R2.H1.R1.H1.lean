import OMAReductions.R_oeis_a132399_R2_H1_R1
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

private def W : Array ℕ := #[0, 6, 0, 6, 0, 10, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 1, 0, 1, 0, 2, 0, 10, 0, 5, 0, 6, 0, 1, 0, 2, 0, 5, 0, 1, 0, 2, 0, 6, 0, 1, 0, 2, 0, 9, 0, 1, 0, 1, 0, 2, 0, 22, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 10, 0, 6, 0, 5, 0, 1, 0, 2, 0, 5, 0, 22, 0, 6, 0, 6, 0, 10, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 10, 0, 5, 0, 5, 0, 13, 0, 1, 0, 2, 0, 10, 0, 1, 0, 2, 0, 13, 0, 14, 0, 5, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 6, 0, 1, 0, 2, 0, 5, 0, 10, 0, 1, 0, 2, 0, 10, 0, 1, 0, 2, 0, 25, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 1, 0, 2, 0, 5, 0, 25, 0, 1, 0, 2, 0, 1, 0, 2, 0, 28, 0, 10, 0, 1, 0, 2, 0, 10, 0, 5, 0, 6, 0, 1, 0, 1, 0, 2, 0, 22, 0, 9, 0, 6, 0, 1, 0, 1, 0, 2, 0, 10, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 1, 0, 2, 0, 5, 0, 10, 0, 1, 0, 2, 0, 1, 0, 1, 0, 2, 0, 1, 0, 2, 0, 5, 0, 10, 0, 5, 0, 5, 0, 1, 0, 2, 0, 6, 0, 10, 0, 1, 0, 2, 0, 1, 0, 2, 0, 29, 0, 10, 0, 1, 0, 2, 0, 1, 0, 2, 0, 6, 0, 1, 0, 2, 0, 5, 0, 10]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 217
  if n % 2 == 0 then
    let k := W.getD idx 0
    let t := k * (k + 1) / 2
    t ≤ n && (n - t == 0 || isPrimeBool (n - t))
  else true

private def checkAll : Bool := (List.range 300).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a132399_R2_H1_R1.H1 := by
  intro n hlo hhi hpar
  let idx := n - 217
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 217 = n by omega] at he
  have hmod : n % 2 = 0 := (Nat.even_iff.mp hpar)
  rw [show (n % 2 == 0) = true by simp [hmod], if_pos rfl] at he
  set k := W.getD idx 0
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨hle, hp⟩ := he
  refine ⟨n - k * (k + 1) / 2, k, ?_, ?_⟩
  · rcases hp with h0 | hpr
    · exact Or.inl h0
    · exact Or.inr (isPrimeBool_sound _ hpr)
  · unfold OMA.S_oeis_a132399.T; omega
