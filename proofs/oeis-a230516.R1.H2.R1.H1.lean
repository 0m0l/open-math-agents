import OMAReductions.R_oeis_a230516_R1_H2_R1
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

private def isTPBool (x : ℕ) : Bool :=
  isPrimeBool (x ^ 2 + x - 1) && isPrimeBool (x ^ 2 + x + 1)

private theorem isTPBool_sound (x : ℕ) (h : isTPBool x = true) :
    OMA.S_oeis_a230516.IsTwinPair x := by
  simp only [isTPBool, Bool.and_eq_true] at h
  exact ⟨isPrimeBool_sound _ h.1, isPrimeBool_sound _ h.2⟩

private def W : Array (ℕ × ℕ × ℕ) := #[(3, 24, 974), (2, 50, 950), (2, 20, 981), (2, 21, 981), (2, 2, 1001), (2, 3, 1001), (2, 24, 981), (2, 5, 1001), (2, 6, 1001), (2, 288, 720), (2, 8, 1001), (2, 290, 720), (3, 290, 720), (2, 38, 974), (2, 188, 825), (3, 188, 825), (2, 41, 974), (2, 15, 1001), (3, 15, 1001), (2, 2, 1016), (2, 3, 1016), (3, 3, 1016), (2, 5, 1016), (2, 6, 1016), (3, 6, 1016), (2, 8, 1016), (2, 24, 1001), (3, 24, 1001), (5, 8, 1016), (2, 54, 974), (2, 231, 798), (2, 500, 530), (2, 15, 1016), (3, 15, 1016), (2, 59, 974), (2, 209, 825), (2, 54, 981), (2, 20, 1016), (2, 21, 1016), (3, 21, 1016), (2, 38, 1001), (2, 24, 1016), (3, 24, 1016), (2, 41, 1001), (2, 153, 890), (2, 246, 798), (2, 155, 890), (2, 131, 915), (2, 66, 981), (2, 518, 530), (2, 288, 761), (3, 288, 761), (2, 50, 1001), (2, 309, 743), (2, 138, 915), (2, 38, 1016), (2, 54, 1001), (2, 141, 915), (2, 41, 1016), (3, 41, 1016), (5, 141, 915), (2, 59, 1001), (2, 236, 825), (3, 236, 825), (2, 89, 974), (2, 378, 686), (3, 378, 686), (2, 50, 1016), (2, 66, 1001), (2, 153, 915), (2, 518, 551), (2, 54, 1016), (2, 246, 825), (3, 246, 825), (2, 405, 668), (3, 405, 668), (2, 59, 1016), (3, 59, 1016), (2, 453, 624), (2, 188, 890), (2, 164, 915), (2, 456, 624), (2, 131, 950), (2, 66, 1016), (3, 66, 1016), (5, 131, 950), (5, 66, 1016), (2, 288, 798), (3, 288, 798), (2, 138, 950), (3, 138, 950), (2, 89, 1001), (2, 141, 950), (3, 141, 950), (2, 203, 890), (2, 351, 743), (3, 351, 743), (2, 206, 890), (2, 453, 644), (2, 378, 720), (2, 209, 890), (2, 2, 1098), (2, 3, 1098), (2, 101, 1001), (2, 5, 1098), (2, 6, 1098), (2, 89, 1016), (2, 8, 1098), (2, 309, 798), (2, 218, 890), (3, 218, 890), (5, 309, 798), (2, 551, 560), (2, 131, 981), (2, 15, 1098), (2, 164, 950), (2, 141, 974), (3, 141, 974), (2, 101, 1016), (2, 20, 1098), (2, 21, 1098), (2, 560, 560), (2, 206, 915), (2, 24, 1098), (2, 395, 728), (2, 209, 915), (2, 405, 720), (2, 176, 950), (2, 153, 974), (3, 153, 974), (2, 155, 974), (2, 215, 915), (3, 215, 915), (2, 2, 1130), (2, 3, 1130), (2, 153, 981), (2, 5, 1130), (2, 6, 1130), (3, 6, 1130), (2, 8, 1130), (2, 41, 1098), (3, 41, 1098), (2, 455, 686), (2, 141, 1001), (3, 141, 1001), (2, 500, 644), (2, 15, 1130), (2, 231, 915), (2, 131, 1016), (2, 50, 1098), (2, 351, 798), (2, 20, 1130), (2, 2, 1149), (2, 3, 1149), (2, 203, 950), (2, 5, 1149), (2, 6, 1149), (2, 155, 1001), (2, 8, 1149), (3, 8, 1149), (2, 209, 950), (3, 209, 950), (2, 246, 915), (2, 188, 974), (2, 495, 668), (2, 15, 1149), (2, 164, 1001), (2, 405, 761), (3, 405, 761), (2, 38, 1130), (2, 20, 1149), (2, 21, 1149), (2, 41, 1130), (3, 41, 1130), (2, 24, 1149), (2, 530, 644), (2, 455, 720), (2, 351, 825), (2, 176, 1001), (2, 288, 890), (3, 288, 890), (2, 50, 1130), (2, 231, 950), (3, 231, 950), (2, 209, 974), (2, 54, 1130), (3, 54, 1130), (2, 236, 950), (2, 38, 1149), (3, 38, 1149), (2, 59, 1130), (2, 41, 1149), (3, 41, 1149), (2, 176, 1016), (2, 395, 798), (3, 395, 798), (2, 2, 1193), (2, 3, 1193), (3, 3, 1193), (2, 5, 1193)]

private def checkEntry (idx : ℕ) : Bool :=
  let n := idx + 1001
  let t := W.getD idx (0, 0, 0)
  let a := t.1
  let b := t.2.1
  let c := t.2.2
  0 < a && a ≤ b && b ≤ c && a + b + c == n &&
  isTPBool a && isTPBool b && isTPBool c

private def checkAll : Bool := (List.range 200).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a230516_R1_H2_R1.H1 := by
  intro n hlo hhi
  let idx := n - 1001
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 1001 = n by omega] at he
  set t := W.getD idx (0, 0, 0)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨⟨ha, hab⟩, hbc⟩, hsum⟩, hta⟩, htb⟩, htc⟩ := he
  exact ⟨t.1, t.2.1, t.2.2, ha, hab, hbc, hsum,
    isTPBool_sound _ hta, isTPBool_sound _ htb, isTPBool_sound _ htc⟩
