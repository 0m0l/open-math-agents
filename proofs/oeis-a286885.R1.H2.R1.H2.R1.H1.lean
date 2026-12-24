import OMAReductions.R_oeis_a286885_R1_H2_R1_H2_R1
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

private def W : Array (ℕ × ℕ × ℕ) := #[(0, 0, 0), (86, 39, 1), (79, 42, 3), (85, 40, 0), (58, 51, 4), (0, 0, 0), (0, 0, 0), (0, 0, 0), (26, 61, 2), (103, 22, 0), (88, 37, 2), (0, 0, 0), (85, 40, 1), (106, 11, 3), (107, 14, 1), (0, 0, 0), (110, 1, 0), (0, 0, 0), (103, 22, 1), (43, 56, 4), (110, 3, 0), (62, 51, 3), (104, 21, 0), (109, 4, 2), (95, 32, 1), (0, 0, 0), (0, 0, 0), (91, 36, 0), (110, 5, 0), (109, 10, 0), (100, 27, 0), (104, 21, 1), (71, 44, 5), (109, 6, 2), (0, 0, 0), (107, 16, 0), (91, 36, 1), (101, 26, 0), (109, 10, 1), (0, 0, 0), (110, 7, 0), (0, 0, 0), (40, 59, 2), (56, 55, 1), (82, 43, 0), (0, 0, 0), (101, 26, 1), (0, 0, 0), (73, 48, 1), (0, 0, 0), (88, 39, 0), (109, 12, 0), (106, 19, 0), (82, 43, 1), (77, 46, 1), (103, 24, 0), (0, 0, 0), (46, 57, 3), (47, 58, 1), (88, 39, 1), (109, 12, 1), (0, 0, 0), (0, 0, 0), (91, 36, 2), (0, 0, 0), (110, 9, 1), (104, 23, 0), (0, 0, 0), (109, 4, 3), (0, 0, 0), (68, 51, 0), (0, 0, 0), (86, 41, 0), (22, 63, 1), (0, 0, 0), (0, 0, 0), (110, 11, 0), (109, 14, 0), (80, 45, 0), (97, 32, 0), (0, 0, 0), (95, 34, 0), (49, 54, 5), (52, 57, 1), (0, 0, 0), (0, 0, 0), (100, 29, 0), (80, 45, 1), (97, 32, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (106, 21, 0), (94, 35, 1), (112, 3, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (71, 50, 1), (0, 0, 0), (110, 13, 0), (0, 0, 0), (0, 0, 0), (112, 3, 1), (17, 64, 1), (0, 0, 0), (79, 46, 1), (109, 16, 0), (67, 52, 1), (110, 13, 1), (91, 38, 1), (112, 5, 1), (74, 49, 0), (109, 14, 2), (112, 7, 0), (0, 0, 0), (0, 0, 0), (95, 34, 2), (101, 26, 3), (0, 0, 0), (94, 35, 2), (74, 49, 1), (0, 0, 0), (112, 7, 1), (83, 44, 1), (0, 0, 0), (0, 0, 0), (113, 0, 0), (110, 15, 0), (0, 0, 0), (112, 9, 0), (8, 65, 1), (0, 0, 0), (79, 46, 2), (35, 62, 1), (113, 4, 0), (0, 0, 0), (0, 0, 0), (113, 2, 1), (0, 0, 0), (107, 4, 5), (0, 0, 0), (29, 62, 3), (109, 16, 2), (98, 33, 0), (113, 6, 0), (100, 31, 0), (0, 0, 0), (77, 48, 1), (107, 22, 0), (0, 0, 0), (95, 36, 0), (0, 0, 0), (98, 33, 1), (32, 63, 0), (100, 31, 1), (94, 37, 0), (110, 11, 3), (107, 22, 1), (113, 8, 0), (0, 0, 0), (0, 0, 0), (0, 0, 0), (32, 63, 1), (110, 15, 2), (94, 37, 1), (0, 0, 0), (0, 0, 0), (113, 8, 1), (110, 17, 1), (92, 39, 0), (0, 0, 0), (106, 23, 2), (73, 50, 2), (112, 13, 0), (104, 27, 1), (0, 0, 0), (113, 10, 0), (20, 65, 0), (109, 20, 0), (85, 44, 1), (0, 0, 0), (0, 0, 0), (112, 13, 1), (106, 25, 0), (55, 58, 0), (113, 10, 1), (61, 56, 0), (109, 20, 1), (77, 46, 4), (0, 0, 0), (79, 48, 0), (0, 0, 0), (106, 25, 1), (0, 0, 0), (0, 0, 0), (0, 0, 0), (11, 66, 0), (76, 49, 2), (113, 12, 0)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 2001
  if isPrimeBool (6 * n + 1) then true
  else
    let t := W.getD idx (0, 0, 0)
    t.1 ^ 2 + 3 * t.2.1 ^ 2 + 54 * t.2.2 ^ 2 == 6 * n + 1

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a286885_R1_H2_R1_H2_R1.H1 := by
  intro n _ hnp hlo hhi
  let idx := n - 2001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 2001 = n by omega] at he
  have hf : isPrimeBool (6 * n + 1) = false := by
    cases hv : isPrimeBool (6 * n + 1)
    · rfl
    · exact absurd (isPrimeBool_sound _ hv) hnp
  simp only [hf, Bool.false_eq_true, ite_false, beq_iff_eq] at he
  exact ⟨(W.getD idx (0, 0, 0)).1, (W.getD idx (0, 0, 0)).2.1, (W.getD idx (0, 0, 0)).2.2, he⟩
