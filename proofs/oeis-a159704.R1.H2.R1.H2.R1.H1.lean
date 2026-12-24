import OMAReductions.R_oeis_a159704_R1_H2_R1_H2_R1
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

private def W : Array ℕ := #[0, 0, 0, 0, 127, 0, 0, 7, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 673, 0, 0, 37, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 757, 0, 0, 67, 0, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0, 1783, 0, 0, 97, 0, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 127, 0, 0, 19, 0, 0, 0, 0, 0, 0, 0, 0, 37, 0, 0, 499, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 67, 0, 0, 7, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0, 0, 97, 0, 0, 37, 0, 0, 43, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 19, 0, 0, 379, 0, 0, 0, 0, 0, 0, 0, 0, 43, 0, 0, 97, 0, 0, 103, 0, 0, 0, 0, 0, 0, 0, 0, 643, 0, 0, 79, 0, 0, 313, 0, 0, 0, 0, 0, 0, 0, 0, 103, 0, 0, 109, 0, 0, 163, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 19, 0, 0, 193, 0, 0, 0, 0, 0, 0, 0, 0, 43]

private def goodRes (x : ℕ) : Bool := x % 30 == 7 || x % 30 == 13 || x % 30 == 19

private def checkEntry (idx : ℕ) : Bool :=
  let m := idx + 20001
  if m % 3 == 1 && (2 * m) % 5 < 3 then
    let p := W.getD idx 0
    let q := 2 * m - p
    p < q && goodRes p && goodRes q && p % 30 != q % 30 &&
    isPrimeBool p && isPrimeBool (p + 4) && isPrimeBool q && isPrimeBool (q + 4)
  else true

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a159704_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi h3 h5
  let idx := m - 20001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 20001 = m by omega] at he
  have hcond : (m % 3 == 1 && (2 * m) % 5 < 3) = true := by
    simp [h3, h5]
  rw [hcond, if_pos rfl] at he
  set p := W.getD idx 0
  set q := 2 * m - p
  simp only [goodRes, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨⟨hlt, hgp⟩, hgq⟩, hne⟩, hp1⟩, hp2⟩, hq1⟩, hq2⟩ := he
  exact ⟨p, q, hlt, by omega,
    by rcases hgp with (h | h) | h <;> simp [h],
    by rcases hgq with (h | h) | h <;> simp [h],
    hne, isPrimeBool_sound _ hp1, isPrimeBool_sound _ hp2, isPrimeBool_sound _ hq1, isPrimeBool_sound _ hq2⟩
