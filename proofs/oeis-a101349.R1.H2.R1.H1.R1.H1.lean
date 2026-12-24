import OMAReductions.R_oeis_a101349_R1_H2_R1_H1_R1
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

private def W : Array ℕ := #[2, 11, 29, 67, 127, 223, 347, 521, 733, 1009, 1361, 1733, 2203, 2749, 3389, 4099, 4919, 5839, 6863, 8009, 9277, 10651, 12197, 13829, 15629, 17579, 19687, 21961, 24391, 27011, 29803, 32771, 35951, 39313, 42899, 46663, 50671, 54877, 59333, 64007, 68927, 74093, 79531, 85193, 91127, 97367, 103837, 110597, 117659, 125003, 132661, 140611, 148891, 157477, 166393, 175621, 185221, 195121, 205391, 216023, 226991, 238331, 250049, 262147, 274627, 287501, 300779, 314441, 328511, 343019, 357913, 373273, 389023, 405227, 421891, 438979, 456539, 474557, 493043, 512009, 531457, 551381, 571789, 592723, 614129, 636059, 658507, 681481, 704983, 729019, 753583, 778693, 804367, 830587, 857407, 884743, 912727, 941201, 970303, 1000003, 1030307, 1061227, 1092731, 1124867, 1157627, 1191019, 1225061, 1259737, 1295033, 1331023, 1367647, 1404937, 1442899, 1481551, 1520879, 1560901, 1601617, 1643039, 1685171, 1728017, 1771607, 1815859, 1860869, 1906627, 1953151, 2000381, 2048413, 2097169, 2146691, 2197021, 2248117, 2300003, 2352641, 2406121, 2460397, 2515477, 2571409, 2628077, 2685629, 2744003, 2803253, 2863291, 2924209, 2985991, 3048629, 3112141, 3176533, 3241801, 3307973, 3375007]

private def checkEntry (idx : ℕ) : Bool :=
  let k := idx + 1
  let p := W.getD idx 0
  k ^ 3 < p && p < (k + 1) ^ 3 && isPrimeBool p

private def checkAll : Bool := (List.range 150).all checkEntry
private theorem checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a101349_R1_H2_R1_H1_R1.H1 := by
  intro k hlo hhi
  let idx := k - 1
  have he := List.all_eq_true.mp checkAll_ok idx (List.mem_range.mpr (by omega))
  unfold checkEntry at he; dsimp only at he
  rw [show idx + 1 = k by omega] at he
  set p := W.getD idx 0
  simp only [Bool.and_eq_true, decide_eq_true_eq] at he
  exact ⟨p, isPrimeBool_sound _ he.2, he.1.1, he.1.2⟩
