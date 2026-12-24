import OMAReductions.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a177356

namespace OMA.RumorVec2047

private def dupMask (m w : ℕ) : ℕ → ℕ
  | 0 => m
  | k + 1 => dupMask (m ||| (m <<< w)) (2 * w) k

private def mkMask (s : ℕ) : ℕ :=
  dupMask ((1 <<< (1 <<< s)) - 1) (1 <<< (s + 1)) (14 - s)

private def m0 : ℕ := mkMask 0
private def m1 : ℕ := mkMask 1
private def m2 : ℕ := mkMask 2
private def m3 : ℕ := mkMask 3
private def m4 : ℕ := mkMask 4
private def m5 : ℕ := mkMask 5
private def m6 : ℕ := mkMask 6
private def m7 : ℕ := mkMask 7
private def m8 : ℕ := mkMask 8
private def m9 : ℕ := mkMask 9
private def m10 : ℕ := mkMask 10
private def m11 : ℕ := mkMask 11
private def m12 : ℕ := mkMask 12
private def m13 : ℕ := mkMask 13

private def maskVal : ℕ → ℕ
  | 0 => m0
  | 1 => m1
  | 2 => m2
  | 3 => m3
  | 4 => m4
  | 5 => m5
  | 6 => m6
  | 7 => m7
  | 8 => m8
  | 9 => m9
  | 10 => m10
  | 11 => m11
  | 12 => m12
  | 13 => m13
  | _ => 0

private theorem maskVal_eq (s : ℕ) (hs : s < 14) : maskVal s = mkMask s := by
  interval_cases s <;> rfl

private theorem dupMask_testBit (m w k i : ℕ) (hw : 0 < w)
    (hm : ∀ j, m.testBit j = true → j < w)
    (hi : i < w * 2 ^ k) :
    (dupMask m w k).testBit i = m.testBit (i % w) := by
  induction k generalizing m w i with
  | zero =>
    simp only [dupMask, pow_zero, mul_one] at hi ⊢
    rw [Nat.mod_eq_of_lt hi]
  | succ k ih =>
    unfold dupMask
    have hstep : ∀ j, (m ||| (m <<< w)).testBit j = true → j < 2 * w := by
      intro j hj
      rw [Nat.testBit_or] at hj
      rcases Bool.or_eq_true_iff.mp hj with h1 | h2
      · have := hm j h1; omega
      · rw [Nat.testBit_shiftLeft] at h2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        have := hm (j - w) h2.2
        omega
    have hi' : i < 2 * w * 2 ^ k := by
      have : 2 * w * 2 ^ k = w * 2 ^ (k + 1) := by ring
      omega
    rw [ih (m ||| (m <<< w)) (2 * w) i (by omega) hstep hi']
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hlt : i % (2 * w) < w
    · have hmod : i % (2 * w) = i % w := by
        rw [← Nat.mod_mul_left_mod i 2 w, Nat.mod_eq_of_lt hlt]
      have hsub : ¬ (w ≤ i % (2 * w)) := by omega
      rw [hmod] at hsub
      simp [hmod, hsub]
    · have hge : w ≤ i % (2 * w) := by omega
      have hmod : i % (2 * w) - w = i % w := by
        have hm : (i % (2 * w)) % w = i % w := Nat.mod_mul_left_mod i 2 w
        have h2 := Nat.mod_lt i (by omega : 0 < 2 * w)
        calc i % (2 * w) - w
            = (i % (2 * w) - w) % w := (Nat.mod_eq_of_lt (by omega)).symm
          _ = (i % (2 * w)) % w := (Nat.mod_eq_sub_mod hge).symm
          _ = i % w := hm
      have hzero : m.testBit (i % (2 * w)) = false := by
        by_contra h
        have ht : m.testBit (i % (2 * w)) = true := by cases hv : m.testBit _ <;> simp_all
        have := hm _ ht; omega
      simp [hge, hmod, hzero]

private theorem mkMask_testBit (s i : ℕ) (hs : s < 14) (hi : i < 2 ^ 15) :
    (mkMask s).testBit i = !(i.testBit s) := by
  unfold mkMask
  have hw : 0 < 1 <<< (s + 1) := by
    rw [Nat.shiftLeft_eq, one_mul]; exact pow_pos (by omega) (s + 1)
  have hm : ∀ j, ((1 <<< (1 <<< s)) - 1).testBit j = true → j < 1 <<< (s + 1) := by
    intro j hj
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one] at hj
    simp only [decide_eq_true_eq] at hj
    rw [Nat.shiftLeft_eq, one_mul]
    have : 2 ^ s < 2 ^ (s + 1) := by
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) (by omega : s < s + 1); exact this
    omega
  have hi' : i < (1 <<< (s + 1)) * 2 ^ (14 - s) := by
    rw [Nat.shiftLeft_eq, one_mul, ← pow_add]
    have : s + 1 + (14 - s) = 15 := by omega
    rw [this]; exact hi
  rw [dupMask_testBit _ _ _ _ hw hm hi']
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_eq_decide_div_mod_eq]
  have hpow : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
  rw [hpow]
  have hmod_div : (i % (2 * 2 ^ s)) / 2 ^ s = (i / 2 ^ s) % 2 := by
    rw [mul_comm 2 (2 ^ s), Nat.mod_mul_right_div_self]
  have hiff : (i % (2 * 2 ^ s) < 2 ^ s) ↔ ((i / 2 ^ s) % 2 = 0) := by
    have hpos : 0 < 2 ^ s := pow_pos (by omega) s
    rw [← hmod_div]
    constructor
    · intro h; exact Nat.div_eq_of_lt h
    · intro h
      have hd := Nat.div_add_mod (i % (2 * 2 ^ s)) (2 ^ s)
      have hm2 := Nat.mod_lt (i % (2 * 2 ^ s)) hpos
      rw [h, mul_zero, zero_add] at hd
      omega
  rw [show (1 <<< s) = 2 ^ s by rw [Nat.shiftLeft_eq, one_mul]]
  by_cases h0 : (i / 2 ^ s) % 2 = 0
  · rw [decide_eq_true (hiff.mpr h0), show decide ((i / 2 ^ s) % 2 = 1) = false by
      rw [h0]; decide]; rfl
  · have h1 : (i / 2 ^ s) % 2 = 1 := by omega
    have hnlt : ¬ (i % (2 * 2 ^ s) < 2 ^ s) := fun h => h0 (hiff.mp h)
    rw [decide_eq_false hnlt, show decide ((i / 2 ^ s) % 2 = 1) = true by
      rw [h1]; decide]; rfl

private def mortonRound (s x : ℕ) : ℕ :=
  (x ||| (x <<< (1 <<< s))) &&& maskVal s

private def spreadAux : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x => spreadAux s (mortonRound s x)

private def spread14 (x : ℕ) : ℕ := spreadAux 14 x

private def pos (s j : ℕ) : ℕ :=
  ((j / 2 ^ s) * 2 ^ (s + 1)) + (j % 2 ^ s)

private theorem mortonRound_sound (s x j : ℕ) (hs : s < 14) (hj : j < 2 ^ 14)
    (hx : x.testBit (pos (s + 1) j) = true) :
    (mortonRound s x).testBit (pos s j) = true := by
  unfold mortonRound
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
  have hps_lt : pos s j < 2 ^ 15 := by
    unfold pos
    have hdiv : j / 2 ^ s < 2 ^ (14 - s) := by
      have hp : 0 < 2 ^ s := pow_pos (by omega) s
      rw [Nat.div_lt_iff_lt_mul hp]
      rw [← pow_add]
      have : 14 - s + s = 14 := by omega
      rw [this]; exact hj
    have hmod := Nat.mod_lt j (pow_pos (by omega : 0 < 2) s)
    have hmul : (j / 2 ^ s) * 2 ^ (s + 1) + 2 ^ (s + 1) ≤ 2 ^ (14 - s) * 2 ^ (s + 1) := by
      have := Nat.mul_le_mul_right (2 ^ (s + 1)) (Nat.succ_le_of_lt hdiv)
      linarith
    have hp15 : 2 ^ (14 - s) * 2 ^ (s + 1) = 2 ^ 15 := by
      rw [← pow_add]; congr 1; omega
    have hps2 : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  rw [maskVal_eq s hs, mkMask_testBit s (pos s j) hs hps_lt]
  have hbit_zero : (pos s j).testBit s = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold pos
    have hp : 0 < 2 ^ s := pow_pos (by omega) s
    have hmod := Nat.mod_lt j hp
    have hdiv_eq : ((j / 2 ^ s) * 2 ^ (s + 1) + j % 2 ^ s) / 2 ^ s = 2 * (j / 2 ^ s) := by
      have hrw : (j / 2 ^ s) * 2 ^ (s + 1) + j % 2 ^ s = (j % 2 ^ s) + 2 ^ s * (2 * (j / 2 ^ s)) := by ring
      rw [hrw, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hmod, zero_add]
    rw [hdiv_eq]
    simp
  rw [hbit_zero]; simp only [Bool.not_false, Bool.and_true]
  -- Now prove (x.testBit (pos s j) || (decide (2^s ≤ pos s j) && x.testBit (pos s j - 2^s))) = true
  have hp : 0 < 2 ^ s := pow_pos (by omega) s
  have hrel : pos (s + 1) j = pos s j ∨ pos (s + 1) j + 2 ^ s = pos s j := by
    unfold pos
    have h2 : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
    have h2s : 2 ^ (s + 2) = 4 * 2 ^ s := by ring
    have hq := Nat.div_add_mod j (2 ^ s)
    have hq2 := Nat.div_add_mod (j / 2 ^ s) 2
    have hdm : j / 2 ^ (s + 1) = (j / 2 ^ s) / 2 := by
      rw [h2, mul_comm, Nat.div_div_eq_div_mul]
    have hmm : j % 2 ^ (s + 1) = ((j / 2 ^ s) % 2) * 2 ^ s + j % 2 ^ s := by
      have := Nat.mod_mul_right_mod j (2 ^ s) 2
      have hd1 := Nat.div_add_mod j (2 ^ s)
      have hd2 := Nat.div_add_mod j (2 ^ (s + 1))
      have hm1 := Nat.mod_lt j hp
      have hm2 := Nat.mod_lt j (by rw [h2]; omega : 0 < 2 ^ (s + 1))
      rw [hdm] at hd2
      rw [h2] at hd2 ⊢
      nlinarith
    rw [hdm, hmm, h2, h2s]
    have hb : (j / 2 ^ s) % 2 = 0 ∨ (j / 2 ^ s) % 2 = 1 := by omega
    rcases hb with h0 | h1
    · left; rw [h0]; nlinarith
    · right; rw [h1]; nlinarith
  rcases hrel with h_eq | h_shift
  · rw [← h_eq, hx]; simp
  · have hge : 1 <<< s ≤ pos s j := by rw [Nat.shiftLeft_eq, one_mul]; omega
    have hsub : pos s j - (1 <<< s) = pos (s + 1) j := by rw [Nat.shiftLeft_eq, one_mul]; omega
    simp [hge, hsub, hx]

private theorem spreadAux_sound (s x j : ℕ) (hs : s ≤ 14) (hj : j < 2 ^ 14)
    (hx : x.testBit (pos s j) = true) :
    (spreadAux s x).testBit (2 * j) = true := by
  induction s generalizing x with
  | zero =>
    unfold spreadAux
    unfold pos at hx
    simpa [mul_comm, Nat.mod_one] using hx
  | succ s ih =>
    unfold spreadAux
    exact ih (mortonRound s x) (by omega) (mortonRound_sound s x j (by omega) hj hx)

private theorem spread14_sound (x j : ℕ) (hj : j < 2 ^ 14) (hx : x.testBit j = true) :
    (spread14 x).testBit (2 * j) = true := by
  apply spreadAux_sound 14 x j (le_refl 14) hj
  unfold pos
  rw [Nat.div_eq_of_lt hj, zero_mul, zero_add, Nat.mod_eq_of_lt hj]
  exact hx

private def bitStep (m S : ℕ) : ℕ :=
  if m % 2 = 0 then
    let k := m / 2
    let lo := S &&& ((1 <<< k) - 1)
    let hi := S >>> k
    spread14 (lo ||| hi) &&& (((1 <<< m) - 2))
  else
    let k := m / 2
    let lo := S &&& ((1 <<< (k + 1)) - 1)
    let hi := S >>> (k + 1)
    (spread14 lo ||| (spread14 hi <<< 1)) &&& (((1 <<< m) - 2))

private theorem bitStep_sound (m S z : ℕ) (hm : m < 2 ^ 14) (hz : z < m)
    (hS : S.testBit z = true) (hnz : (2 * z) % m ≠ 0) :
    (bitStep m S).testBit ((2 * z) % m) = true := by
  unfold bitStep
  have hlt : (2 * z) % m < m := Nat.mod_lt _ (by omega)
  have hmask_bit : ((1 <<< m) - 2).testBit ((2 * z) % m) = true := by
    have hsub : (1 <<< m) - 2 = ((1 <<< m) - 1) - 1 := by
      rw [Nat.shiftLeft_eq, one_mul]; omega
    rw [Nat.shiftLeft_eq, one_mul]
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : 2 ^ m - 2 = 2 * (2 ^ (m - 1) - 1) := by
      have : 2 ^ m = 2 * 2 ^ (m - 1) := by
        cases m with
        | zero => omega
        | succ m' => simp [pow_succ, mul_comm]
      omega
    have hpos : 0 < (2 * z) % m := Nat.pos_of_ne_zero hnz
    cases hidx : (2 * z) % m with
    | zero => omega
    | succ r =>
      have hr : r < m - 1 := by omega
      have hdiv : (2 ^ m - 2) / 2 ^ (r + 1) = (2 ^ (m - 1) - 1) / 2 ^ r := by
        rw [h2, pow_succ, mul_comm (2 ^ r) 2, Nat.mul_div_mul_left _ _ (by omega)]
      rw [hdiv, ← Nat.testBit_eq_decide_div_mod_eq]
      exact (Nat.testBit_two_pow_sub_one (m - 1) r).trans (by simp [hr])
  split_ifs with hpar
  · set k := m / 2
    have hm_eq : m = 2 * k := by omega
    rw [Nat.testBit_and, hmask_bit, Bool.and_true]
    by_cases hzk : z < k
    · have hmod : (2 * z) % m = 2 * z := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      apply spread14_sound _ _ (by omega)
      rw [Nat.testBit_or, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
      simp [hzk, hS]
    · have hmod : (2 * z) % m = 2 * (z - k) := by
        have h1 : 2 * z = 2 * (z - k) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      apply spread14_sound _ _ (by omega)
      rw [Nat.testBit_or, Nat.testBit_shiftRight]
      have hadd : k + (z - k) = z := by omega
      rw [hadd, hS]; simp
  · set k := m / 2
    have hm_eq : m = 2 * k + 1 := by omega
    rw [Nat.testBit_and, hmask_bit, Bool.and_true, Nat.testBit_or]
    by_cases hzk : z < k + 1
    · have hmod : (2 * z) % m = 2 * z := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hl : (spread14 (S &&& ((1 <<< (k + 1)) - 1))).testBit (2 * z) = true := by
        apply spread14_sound _ _ (by omega)
        rw [Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
        simp [hzk, hS]
      simp [hl]
    · have hmod : (2 * z) % m = 2 * (z - (k + 1)) + 1 := by
        have h1 : 2 * z = (2 * (z - (k + 1)) + 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod, Nat.testBit_shiftLeft]
      have hhi : (spread14 (S >>> (k + 1))).testBit (2 * (z - (k + 1))) = true := by
        apply spread14_sound _ _ (by omega)
        rw [Nat.testBit_shiftRight]
        have hadd : k + 1 + (z - (k + 1)) = z := by omega
        rw [hadd, hS]
      simp [hhi]

private def runSteps (m S : ℕ) : ℕ → ℕ
  | 0 => S
  | j + 1 => runSteps (m + 1) (bitStep (m + 1) S) j

private theorem runSteps_sound (m S n z0 k j : ℕ) (hmk : m = k + n)
    (hbound : m + j < 2 ^ 14)
    (hz : rumorSeq 2 n z0 k < m)
    (hS : S.testBit (rumorSeq 2 n z0 k) = true)
    (hnz : rumorSeq 2 n z0 (k + j) ≠ 0) :
    (runSteps m S j).testBit (rumorSeq 2 n z0 (k + j)) = true := by
  induction j generalizing m S k with
  | zero => simpa [runSteps] using hS
  | succ j ih =>
    unfold runSteps
    have hstep_eq : rumorSeq 2 n z0 (k + 1) = (2 * rumorSeq 2 n z0 k) % (m + 1) := by
      change (2 * rumorSeq 2 n z0 k) % (k + 1 + n) = (2 * rumorSeq 2 n z0 k) % (m + 1)
      congr 1; omega
    have hnz1 : rumorSeq 2 n z0 (k + 1) ≠ 0 := by
      intro hz1
      apply hnz
      have : ∀ f, rumorSeq 2 n z0 (k + 1 + f) = 0 := by
        intro f
        induction f with
        | zero => exact hz1
        | succ f ihf =>
          change (2 * rumorSeq 2 n z0 (k + 1 + f)) % (k + 1 + f + 1 + n) = 0
          simp [ihf]
      have := this j
      rwa [show k + 1 + j = k + (j + 1) by omega] at this
    have hbit1 : (bitStep (m + 1) S).testBit (rumorSeq 2 n z0 (k + 1)) = true := by
      rw [hstep_eq]
      exact bitStep_sound (m + 1) S _ (by omega) (by omega) hS (by rwa [← hstep_eq])
    have hlt1 : rumorSeq 2 n z0 (k + 1) < m + 1 := by
      rw [hstep_eq]; exact Nat.mod_lt _ (by omega)
    have hres := ih (m + 1) (bitStep (m + 1) S) (k + 1) (by omega) (by omega) hlt1 hbit1
      (by rwa [show k + 1 + j = k + (j + 1) by omega])
    rwa [show k + 1 + j = k + (j + 1) by omega] at hres

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem dead_at_12230 : runSteps 2048 ((1 <<< 2048) - 2) 10182 = 0 := by
  decide +kernel

end OMA.RumorVec2047

theorem OMA.solution : OMA.R_oeis_a177356_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n z0 hn_lo hn_hi hz_lo hz_hi
  by_contra hnone
  push Not at hnone
  set k := 2048 - n
  have hlt : rumorSeq 2 n z0 k < 2048 := by
    have hk : k = (k - 1) + 1 := by omega
    rw [hk]
    change (2 * rumorSeq 2 n z0 (k - 1)) % (k - 1 + 1 + n) < 2048
    have hmod_eq : k - 1 + 1 + n = 2048 := by omega
    rw [hmod_eq]
    exact Nat.mod_lt _ (by omega)
  have hne0 : rumorSeq 2 n z0 k ≠ 0 := hnone k
  have hinit : ((1 <<< 2048) - 2).testBit (rumorSeq 2 n z0 k) = true := by
    have hpos : 0 < rumorSeq 2 n z0 k := Nat.pos_of_ne_zero hne0
    rw [Nat.shiftLeft_eq, one_mul]
    cases hv : rumorSeq 2 n z0 k with
    | zero => omega
    | succ r =>
      have hr : r < 2047 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have h2 : 2 ^ 2048 - 2 = 2 * (2 ^ 2047 - 1) := by
        have hp : 2 ^ 2048 = 2 * 2 ^ 2047 := by rw [← pow_succ']
        have hpos : 1 ≤ 2 ^ 2047 := Nat.one_le_pow _ _ (by omega)
        omega
      have hdiv : (2 ^ 2048 - 2) / 2 ^ (r + 1) = (2 ^ 2047 - 1) / 2 ^ r := by
        rw [h2, pow_succ' 2 r, Nat.mul_div_mul_left _ _ (by omega)]
      rw [hdiv, ← Nat.testBit_eq_decide_div_mod_eq]
      rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true hr
  have hbit := OMA.RumorVec2047.runSteps_sound 2048 ((1 <<< 2048) - 2) n z0 k 10182
    (by omega) (by norm_num) hlt hinit (hnone (k + 10182))
  rw [OMA.RumorVec2047.dead_at_12230] at hbit
  simp at hbit
