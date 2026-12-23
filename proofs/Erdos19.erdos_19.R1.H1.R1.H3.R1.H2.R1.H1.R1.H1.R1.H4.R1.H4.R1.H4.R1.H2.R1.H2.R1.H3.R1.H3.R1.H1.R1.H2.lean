import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Proof of `BASE.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2` (Case 2' for `|L_3| = 13`, `|T| = 12`)

Closes Case 2' (`∀ c, (b₁ ∩ S c).Nonempty`, no isolated triple) by sorting the 6 colors by
raw weight `w_raw`, sorting the `≤ 6` active vertices (`d_3 ≤ 2`) descending by code, dispatching
Special `#2` (`4 × (d_3 = 1, u = 32)`) to `close_4_d1_u32_n6`, and verifying all remaining `7,215`
feasible tuples in lockstep (`walkA`, `walkB`, `walkC`) against the `12,623` packed schedule
witnesses (`chkEntries_ok`) via `good2P_sound`, `hit_of_3_d1_same_col`, `hit_2x2_of_3_d1_tot12`,
`hit_exists_of_d3_1`, `hit_exists_of_d3_2`, and `hit_2x2_of_4_shared`.
-/

open Finset
open E19H3Bal6Engine
open E19H1Engine

namespace E19H1C2

noncomputable def forceB (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun n _ => k (n + 1)) x
noncomputable def forceN (x : ℕ) (k : ℕ → ℕ) : ℕ := Nat.rec (k 0) (fun n _ => k (n + 1)) x
noncomputable def allLt (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun k ih => p k && ih) n
noncomputable def allFrom (lo n : ℕ) (p : ℕ → Bool) : Bool :=
  Nat.rec (fun _ => true) (fun _ ih j => p j && ih (j + 1)) n lo
noncomputable def anyLt (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec false (fun k ih => p k || ih) n
def skipIf (b x : Bool) : Bool := bif b then true else x

def WFAIL : ℕ := 99999
noncomputable def walkFrom (lo n : ℕ) (f : ℕ → ℕ → ℕ) (acc : ℕ) : ℕ :=
  Nat.rec (fun _ a => a) (fun _ ih j a =>
    bif Nat.beq a WFAIL then WFAIL else forceN (f j a) fun a' => ih (j + 1) a') n lo acc

lemma forceB_eq (x : ℕ) (k : ℕ → Bool) : forceB x k = k x := by cases x <;> rfl
lemma forceN_eq (x : ℕ) (k : ℕ → ℕ) : forceN x k = k x := by cases x <;> rfl

lemma allLt_true {n : ℕ} {p : ℕ → Bool} (h : allLt n p = true) : ∀ k < n, p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true] at h
    intro k hk
    by_cases hkm : k = m
    · exact hkm ▸ h.1
    · exact ih h.2 k (by omega)

lemma allFrom_true {lo n : ℕ} {p : ℕ → Bool} (h : allFrom lo n p = true) :
    ∀ k, lo ≤ k → k < lo + n → p k = true := by
  induction n generalizing lo with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    simp only [allFrom, Bool.and_eq_true] at h
    intro k h1 h2
    by_cases hk : k = lo
    · exact hk ▸ h.1
    · exact ih h.2 k (by omega) (by omega)

lemma anyLt_true {n : ℕ} {p : ℕ → Bool} (h : anyLt n p = true) : ∃ k < n, p k = true := by
  induction n with
  | zero => simp [anyLt] at h
  | succ m ih =>
    simp only [anyLt, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact ⟨m, Nat.lt_succ_self m, h1⟩
    · obtain ⟨k, hk, hp⟩ := ih h2; exact ⟨k, Nat.lt_succ_of_lt hk, hp⟩

lemma walkFrom_ne_fail {lo n : ℕ} {f : ℕ → ℕ → ℕ} {acc : ℕ}
    (h : walkFrom lo n f acc ≠ WFAIL) :
    acc ≠ WFAIL ∧ ∀ j, lo ≤ j → j < lo + n → ∃ a, a ≠ WFAIL ∧ f j a ≠ WFAIL := by
  induction n generalizing lo acc with
  | zero => exact ⟨h, fun j h1 h2 => by omega⟩
  | succ m ih =>
    by_cases hacc : acc = WFAIL
    · have hstep : walkFrom lo (m + 1) f acc = WFAIL := by
        change (bif Nat.beq acc WFAIL then WFAIL else _) = WFAIL
        rw [hacc, show Nat.beq WFAIL WFAIL = true by decide]; rfl
      exact absurd hstep h
    · have hbeq : Nat.beq acc WFAIL = false := by
        cases hq : Nat.beq acc WFAIL
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hq) hacc
      have hstep : walkFrom lo (m + 1) f acc = walkFrom (lo + 1) m f (f lo acc) := by
        change (bif Nat.beq acc WFAIL then WFAIL else forceN (f lo acc) fun a' => walkFrom (lo + 1) m f a') = _
        rw [hbeq, cond_false, forceN_eq]
      rw [hstep] at h
      obtain ⟨hf0, hrest⟩ := ih h
      refine ⟨hacc, fun j h1 h2 => ?_⟩
      by_cases hj : j = lo
      · exact ⟨acc, hacc, hj ▸ hf0⟩
      · exact hrest j (by omega) (by omega)

def TAB : ℕ := 0x111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100010000000000000000000111001100000000100000000000000111001100000000100000000000000111001100000000100000000000000111001100000000100000000000000111001100000000000001000000000111001100000000000001000000000111001100000000000000000010000111001100000000000000000000000111000000011000100000000000000111000000011000100000000000000111000000011000100000000000000111000000011000100000000000000111000000011000000001000000000111000000011000000001000000000111000000011000000000000010000111000000011000000000000000000111000000000000110001000000000111000000000000110001000000000111000000000000110000000010000111000000000000110000000000000111000000000000000001100010000111000000000000000001100000000111000000000000000000000011000111000000000000000000000000000000001110011000100000000000000000001110011000100000000000000000001110011000100000000000000000001110011000100000000000000000001110011000000001000000000000001110011000000001000000000000001110011000000000000010000000001110011000000000000000000000001110000000110001000000000000001110000000110001000000000000001110000000110000000010000000001110000000110000000000000000001110000000000001100010000000001110000000000001100000000000001110000000000000000011000000001110000000000000000000000000000000011100110001000000000000000000011100110001000000000000000000011100110000000010000000000000011100110000000000000000000000011100000001100010000000000000011100000001100000000000000000011100000000000011000000000000011100000000000000000000000000000000111001100010000000000000000000111001100000000000000000000000111000000011000000000000000000111000000000000000000000000000000001110011000000000000000000000001110000000000000000000000000000000011100000000000000000000000000000000111101110011000100000000000000111101110011000100000000000000111101110011000100000000000000111101110011000100000000000000111101110011000000001000000000111101110011000000001000000000111101110011000000000000010000111101110011000000000000000000111101110000000110001000000000111101110000000110001000000000111101110000000110000000010000111101110000000110000000000000111101110000000000001100010000111101110000000000001100000000111101110000000000000000011000111101110000000000000000000000111100000011100110001000000000111100000011100110001000000000111100000011100110000000010000111100000011100110000000000000111100000011100000001100010000111100000011100000001100000000111100000011100000000000011000111100000011100000000000000000111100000000000111001100010000111100000000000111001100000000111100000000000111000000011000111100000000000111000000000000111100000000000000001110011000111100000000000000001110000000111100000000000000000000011100111100000000000000000000000000000001111011100110001000000000000001111011100110001000000000000001111011100110000000010000000001111011100110000000000000000001111011100000001100010000000001111011100000001100000000000001111011100000000000011000000001111011100000000000000000000001111000000111001100010000000001111000000111001100000000000001111000000111000000011000000001111000000111000000000000000001111000000000001110011000000001111000000000001110000000000001111000000000000000011100000001111000000000000000000000000000000011110111001100010000000000000011110111001100000000000000000011110111000000011000000000000011110111000000000000000000000011110000001110011000000000000011110000001110000000000000000011110000000000011100000000000011110000000000000000000000000000000111101110011000000000000000000111101110000000000000000000000111100000011100000000000000000111100000000000000000000000000000001111011100000000000000000000001111000000000000000000000000000000011110000000000000000000000000000000111111111011100110001000000000111111111011100110001000000000111111111011100110000000010000111111111011100110000000000000111111111011100000001100010000111111111011100000001100000000111111111011100000000000011000111111111011100000000000000000111111111000000111001100010000111111111000000111001100000000111111111000000111000000011000111111111000000111000000000000111111111000000000001110011000111111111000000000001110000000111111111000000000000000011100111111111000000000000000000000111110000011110111001100010000111110000011110111001100000000111110000011110111000000011000111110000011110111000000000000111110000011110000001110011000111110000011110000001110000000111110000011110000000000011100111110000011110000000000000000111110000000000111101110011000111110000000000111101110000000111110000000000111100000011100111110000000000111100000000000111110000000000000001111011100111110000000000000001111000000111110000000000000000000011110111110000000000000000000000000000001111111110111001100010000000001111111110111001100000000000001111111110111000000011000000001111111110111000000000000000001111111110000001110011000000001111111110000001110000000000001111111110000000000011100000001111111110000000000000000000001111100000111101110011000000001111100000111101110000000000001111100000111100000011100000001111100000111100000000000000001111100000000001111011100000001111100000000001111000000000001111100000000000000011110000001111100000000000000000000000000000011111111101110011000000000000011111111101110000000000000000011111111100000011100000000000011111111100000000000000000000011111000001111011100000000000011111000001111000000000000000011111000000000011110000000000011111000000000000000000000000000000111111111011100000000000000000111111111000000000000000000000111110000011110000000000000000111110000000000000000000000000000001111111110000000000000000000001111100000000000000000000000000000011111000000000000000000000000000000
def BMASK : ℕ := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff00000ffffffffffffffffffff00000fffffffffffffffffffffffff0000000000fffffffffffffff00000fffffffffffffffffffffffff00000fffff00000fffffffffffffff0000000000ffffffffffffffffffff000000000000000ffffffffff00000fffffffffffffffffffffffff00000ffffffffff00000ffffffffff00000fffff00000fffffffffffffff00000fffff0000000000ffffffffff0000000000ffffffffffffffffffff0000000000fffff00000ffffffffff000000000000000fffffffffffffff00000000000000000000fffff00000fffffffffffffffffffffffff00000fffffffffffffff00000fffff00000ffffffffff00000ffffffffff00000ffffffffff0000000000fffff00000fffff00000fffffffffffffff00000fffff00000fffff00000fffff00000fffff0000000000ffffffffff00000fffff000000000000000fffff0000000000ffffffffffffffffffff0000000000ffffffffff00000fffff0000000000fffff00000ffffffffff0000000000fffff0000000000fffff000000000000000fffffffffffffff000000000000000fffff00000fffff00000000000000000000ffffffffff000000000000000000000000000000fffffffffffffffffffffffff00000ffffffffffffffffffff0000000000fffffffffffffff00000fffff00000fffffffffffffff000000000000000ffffffffff00000ffffffffff00000ffffffffff00000fffff0000000000ffffffffff0000000000fffff00000ffffffffff00000000000000000000fffff00000fffffffffffffff00000fffff00000ffffffffff0000000000fffff00000fffff00000fffff00000fffff00000fffff000000000000000fffff0000000000ffffffffff00000fffff0000000000fffff0000000000fffff000000000000000fffff00000fffff000000000000000000000000000000ffffffffffffffffffff0000000000fffffffffffffff000000000000000ffffffffff00000fffff0000000000ffffffffff00000000000000000000fffff00000ffffffffff0000000000fffff00000fffff000000000000000fffff0000000000fffff0000000000fffff000000000000000000000000000000fffffffffffffff000000000000000ffffffffff00000000000000000000fffff00000fffff000000000000000fffff000000000000000000000000000000ffffffffff00000000000000000000fffff000000000000000000000000000000fffff000000000000000000000000000000
def MASK30 : ℕ := 0xffffffffffffffffffffffffffffff
def tabE (isS m : ℕ) : ℕ := TAB / 16 ^ (30 * (64 * isS + m)) % 16 ^ 30
def bmaskE (bon : ℕ) : ℕ := BMASK / 16 ^ (30 * bon) % 16 ^ 30
def tabB (isS m bon : ℕ) : ℕ :=
  bif Nat.beq bon 0 then tabE isS m
  else
    let bm := bmaskE bon
    Nat.lor (Nat.land (tabE isS m) (MASK30 - bm)) (Nat.land (tabE (isS + 1) m) bm)
def pop6 (m : ℕ) : ℕ := m % 2 + m / 2 % 2 + m / 4 % 2 + m / 8 % 2 + m / 16 % 2 + m / 32 % 2
lemma tabE_spec (isS : Fin 3) (m : Fin 64) (t : Fin 6) (b : Fin 5) :
    tabE isS.1 m.1 / 16 ^ (5 * t.1 + b.1) % 16 =
      if m.1.testBit t.1 ∧ 1 + isS.1 + pop6 (m.1 / 2 ^ (t.1 + 1)) ≤ b.1 + 1 then 1 else 0 := by
  revert isS m t b; decide +kernel

lemma tabE_lt (isS : Fin 3) (m : Fin 64) : tabE isS.1 m.1 ≤ MASK30 := by
  revert isS m; decide +kernel

lemma bmaskE_spec (bon : Fin 64) (t : Fin 6) (b : Fin 5) :
    bmaskE bon.1 / 16 ^ (5 * t.1 + b.1) % 16 = if bon.1.testBit t.1 then 15 else 0 := by
  revert bon t b; decide +kernel

lemma bmaskE_comp_spec (bon : Fin 64) (t : Fin 6) (b : Fin 5) :
    (MASK30 - bmaskE bon.1) / 16 ^ (5 * t.1 + b.1) % 16 = if bon.1.testBit t.1 then 0 else 15 := by
  revert bon t b; decide +kernel

lemma bmaskE_le (bon : Fin 64) : bmaskE bon.1 ≤ MASK30 := by
  revert bon; decide +kernel
private lemma nibble_eq_of_bits (x y j : ℕ)
    (h : ∀ r < 4, x.testBit (4 * j + r) = y.testBit (4 * j + r)) :
    x / 16 ^ j % 16 = y / 16 ^ j % 16 := by
  have h16 : (16 : ℕ) = 2 ^ 4 := rfl
  rw [h16, ← Nat.pow_mul]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hr : r < 4
  · rw [decide_eq_true hr, Bool.true_and, Bool.true_and, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]
    exact h r hr
  · rw [decide_eq_false hr, Bool.false_and, Bool.false_and]

private lemma testBit_of_nibble (x j r : ℕ) (hr : r < 4) :
    x.testBit (4 * j + r) = (x / 16 ^ j % 16).testBit r := by
  have h16 : (16 : ℕ) = 2 ^ 4 := rfl
  rw [h16, ← Nat.pow_mul, Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and, Nat.testBit_div_two_pow, Nat.add_comm]

lemma tabB_nibble (isS : Fin 2) (m bon : Fin 64) (t : Fin 6) (b : Fin 5) :
    tabB isS.1 m.1 bon.1 / 16 ^ (5 * t.1 + b.1) % 16 =
      if m.1.testBit t.1 ∧ 1 + isS.1 + (if bon.1.testBit t.1 then 1 else 0) + pop6 (m.1 / 2 ^ (t.1 + 1)) ≤ b.1 + 1
      then 1 else 0 := by
  unfold tabB
  by_cases hbon0 : bon.1 = 0
  · rw [hbon0, show Nat.beq 0 0 = true by decide, cond_true]
    have htb : (0 : ℕ).testBit t.1 = false := Nat.zero_testBit t.1
    rw [htb]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact tabE_spec ⟨isS.1, by omega⟩ m t b
  · have hbeq : Nat.beq bon.1 0 = false := by
      cases hq : Nat.beq bon.1 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) hbon0
    rw [hbeq, cond_false]
    let j := 5 * t.1 + b.1
    have hbm_nib := bmaskE_spec bon t b
    have hbmc_nib := bmaskE_comp_spec bon t b
    by_cases hbt : bon.1.testBit t.1 = true
    · rw [hbt] at hbm_nib hbmc_nib ⊢
      simp only [↓reduceIte] at hbm_nib hbmc_nib ⊢
      have heq : (Nat.lor (Nat.land (tabE isS.1 m.1) (MASK30 - bmaskE bon.1))
          (Nat.land (tabE (isS.1 + 1) m.1) (bmaskE bon.1))) / 16 ^ j % 16 =
          tabE (isS.1 + 1) m.1 / 16 ^ j % 16 := by
        apply nibble_eq_of_bits; intro r hr
        change (((tabE isS.1 m.1 &&& (MASK30 - bmaskE bon.1)) |||
            (tabE (isS.1 + 1) m.1 &&& bmaskE bon.1))).testBit (4 * j + r) = _
        rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
            testBit_of_nibble (MASK30 - bmaskE bon.1) j r hr, hbmc_nib,
            testBit_of_nibble (bmaskE bon.1) j r hr, hbm_nib, Nat.zero_testBit]
        have h15 : (15 : ℕ).testBit r = true := by interval_cases r <;> decide
        rw [h15]; simp
      rw [heq]
      have hs := tabE_spec ⟨isS.1 + 1, by omega⟩ m t b
      simpa only [Nat.add_assoc] using hs
    · have hbtf : bon.1.testBit t.1 = false := Bool.eq_false_iff.mpr hbt
      rw [hbtf] at hbm_nib hbmc_nib ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hbm_nib hbmc_nib ⊢
      have heq : (Nat.lor (Nat.land (tabE isS.1 m.1) (MASK30 - bmaskE bon.1))
          (Nat.land (tabE (isS.1 + 1) m.1) (bmaskE bon.1))) / 16 ^ j % 16 =
          tabE isS.1 m.1 / 16 ^ j % 16 := by
        apply nibble_eq_of_bits; intro r hr
        change (((tabE isS.1 m.1 &&& (MASK30 - bmaskE bon.1)) |||
            (tabE (isS.1 + 1) m.1 &&& bmaskE bon.1))).testBit (4 * j + r) = _
        rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
            testBit_of_nibble (MASK30 - bmaskE bon.1) j r hr, hbmc_nib,
            testBit_of_nibble (bmaskE bon.1) j r hr, hbm_nib, Nat.zero_testBit]
        have h15 : (15 : ℕ).testBit r = true := by interval_cases r <;> decide
        rw [h15]; simp
      rw [heq]
      exact tabE_spec ⟨isS.1, by omega⟩ m t b

lemma tabB_nibble_le1 (isS : Fin 2) (m bon : Fin 64) (j : ℕ) :
    tabB isS.1 m.1 bon.1 / 16 ^ j % 16 ≤ 1 := by
  by_cases hj : j < 30
  · let t : Fin 6 := ⟨j / 5, by omega⟩
    let b : Fin 5 := ⟨j % 5, by omega⟩
    have hj_eq : 5 * t.1 + b.1 = j := by dsimp [t, b]; omega
    rw [← hj_eq, tabB_nibble isS m bon t b]; split_ifs <;> omega
  · have hlt : tabB isS.1 m.1 bon.1 < 16 ^ 30 := by
      have hM : MASK30 < 16 ^ 30 := by decide
      unfold tabB
      by_cases hbon0 : bon.1 = 0
      · rw [hbon0, show Nat.beq 0 0 = true by decide, cond_true]
        exact lt_of_le_of_lt (tabE_lt ⟨isS.1, by omega⟩ m) hM
      · have hbeq : Nat.beq bon.1 0 = false := by
          cases hq : Nat.beq bon.1 0; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) hbon0
        rw [hbeq, cond_false]
        have h3 : MASK30 - bmaskE bon.1 < 2 ^ 120 := lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
        have h4 : bmaskE bon.1 < 2 ^ 120 := lt_of_le_of_lt (bmaskE_le bon) (by decide)
        have h120 : (16 : ℕ) ^ 30 = 2 ^ 120 := by decide
        rw [h120]
        change ((tabE isS.1 m.1 &&& (MASK30 - bmaskE bon.1)) ||| (tabE (isS.1 + 1) m.1 &&& bmaskE bon.1)) < 2 ^ 120
        exact Nat.or_lt_two_pow (Nat.and_lt_two_pow _ h3) (Nat.and_lt_two_pow _ h4)
    have hge : 16 ^ 30 ≤ 16 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hge)]; omega

lemma base_sum_no_carry (B : ℕ) (hB : 0 < B) {r : ℕ} (f : Fin r → ℕ)
    (hcarry : ∀ j : ℕ, ∑ k : Fin r, (f k / B ^ j % B) < B) :
    ∀ j : ℕ, (∑ k : Fin r, f k) / B ^ j % B = ∑ k : Fin r, (f k / B ^ j % B) := by
  have hdiv : ∀ j : ℕ, (∑ k : Fin r, f k) / B ^ j = ∑ k : Fin r, (f k / B ^ j) := by
    intro j; induction j with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih]
      have hsplit : ∑ k : Fin r, f k / B ^ m =
          (∑ k : Fin r, (f k / B ^ m % B)) + B * ∑ k : Fin r, (f k / B ^ m / B) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ => (Nat.mod_add_div _ B).symm
      rw [hsplit, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hcarry m), zero_add]
      exact sum_congr rfl fun k _ => by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
  intro j; rw [hdiv j]
  have hsplit : ∑ k : Fin r, f k / B ^ j =
      (∑ k : Fin r, (f k / B ^ j % B)) + B * ∑ k : Fin r, (f k / B ^ j / B) := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => (Nat.mod_add_div _ B).symm
  rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hcarry j)]
def PMAP6 : ℕ := 0xffdfbcdf5db4bedbac9e59a4ef9eb8cf1cb0ae9aa88e18a07dd79c5d55943cd38c1c51846d96984d14902c92880c1080feffaede7da6f6df2cd65d24eebeaace3ca2e69e28c61c207cf78e5c758674d70c5455046cb68a4c3482649608441400ffdfbcdf5db4ef9eb8cf1cb0bedbac9e59a4ae9aa88e18a07dd79c5d55946d96984d14903cd38c1c51842c92880c1080fefeebfaeeaaf6de69f2ce28de7ce3da6ca2d65c61d24c207cf6cb78e68a74d64970c6085c74c3586482545441504400ff7be7f75b65fb6ba6f34b24ef3ae3e71a61eb2aa2e30a207d73c77553457963867143046d32c3651241692282610200ffef7cbeeb6c7de75c3ce34cefae78aeaa686da6582ca248df6d749e69645d65541c6144cf2c708e28604d24500c2040ffebeef7cb6c7de3ce75c34cefaaeae78a686da2ca658248df69e6d749645d61c6554144cf28e2c708604d20c2450040ffebee7de3cef7cb6c75c34cefaaea6da2cae78a68658248df69e65d61c6d74964554144cf28e24d20c2c70860450040feffaef6df2c7cf78e74d70ceebeaae69e286cb68a649608de7da6d65d245c7586545504ce3ca2c61c204c3482441400feffae7cf78ef6df2c74d70ceebeaa6cb68ae69e28649608de7da65c7586d65d24545504ce3ca24c3482c61c20441400fef7cffae78ef6d74df2c70ceeb6cbeaa68ae69649e28608de75c7da6586d65545d24504ce34c3ca2482c61441c20400fefde7eebce3f6dd65e69c617cf5c76cb4c374d545649441faeda6eaaca2f2cd24e28c2078e58668a48270c504608400fefde7eebce37cf5c76cb4c3f6dd65e69c6174d545649441faeda6eaaca278e58668a482f2cd24e28c2070c504608400fefde77cf5c7eebce36cb4c3f6dd6574d545e69c61649441faeda678e586eaaca268a482f2cd2470c504e28c20608400fef7cfde75c7eeb6cbce34c3f6d74dd65545e69649c61441fae78eda6586eaa68aca2482f2c70cd24504e28608c20400ffef7cefae78df6d74cf2c707de75c6da6585d65544d2450beeb6caeaa689e69648e28603ce34c2ca2481c61440c2040ffef7cefae787de75c6da658df6d74cf2c705d65544d2450beeb6caeaa683ce34c2ca2489e69648e28601c61440c2040ffef7c7de75cefae786da658df6d745d6554cf2c704d2450beeb6c3ce34caeaa682ca2489e69641c61448e28600c2040ffe7def7c75cefa6dae78658df65d6d74554cf24d2c70450bee3ceb6c34caea2caa682489e61c69641448e20c2860040fdff9ef5df1cedbe9ae59e18dd7d96d55d14cd3c92c51c10bcfb8eb4db0cacba8aa49a089c79869459048c3882841800ffeefabeeaeadf6cf29e68e2f7ce78b6ca68d74c709648607de6da3ce2ca5d64d21c60c275c65834c248554450144040fdfbcfdd79c7edbacbcd38c3f5db4dd55945e59a49c51841f9eb8ed96986e9aa8ac92882f1cb0cd14904e18a08c10800ffef7cefae78df6d74cf2c70beeb6caeaa689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2040
def TK2 : ℕ := 480464456452450449432424420418417408404402401396394393390389387320288272264260258257128000
def RW2 : ℕ := 0x40000000001000000000040000000001000000000040000000001041000000040040000040001000040000040040000001001040000001001000001000040001000001000041000000040040000040001000001040000001001000000041000000000200000000008000000000200000000008000000000200000000008000000000000000000
def pmap6 (p u : ℕ) : ℕ := PMAP6 / 64 ^ (64 * p + u) % 64
def tbl2 (j : ℕ) : ℕ := TK2 / 1000 ^ j % 1000
def rw2E (j : ℕ) : ℕ := RW2 / 2 ^ (36 * j) % 68719476736
def p6fn (p : Fin 23) (t : Fin 6) : Fin 6 :=
  match p with
  | ⟨0, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨4, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨1, _⟩ => match t with | ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩ => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨2, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨3, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨4, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨5, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨6, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨7, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨5, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨8, _⟩ => match t with | ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨9, _⟩ => match t with | ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨10, _⟩ => match t with | ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩ => ⟨4, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨11, _⟩ => match t with | ⟨0, _⟩ => ⟨5, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨12, _⟩ => match t with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨13, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨14, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨15, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨16, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨17, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨5, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩ | ⟨5, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨18, _⟩ => match t with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨19, _⟩ => match t with | ⟨0, _⟩ => ⟨2, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨20, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨4, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨21, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨22, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨0, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨2, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩ | ⟨5, _⟩ => ⟨5, by decide⟩ | _ => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
lemma p6fn_inj (p : Fin 23) : Function.Injective (p6fn p) := by
  revert p; decide +kernel
lemma pmap6_bit (p : Fin 23) (u : Fin 64) (t : Fin 6) :
    (pmap6 p.1 u.1).testBit t.1 = u.1.testBit (p6fn p t).1 := by
  revert p u t; decide +kernel

lemma pmap6_lt (p : Fin 23) (u : Fin 64) : pmap6 p.1 u.1 < 64 := by
  revert p u; decide +kernel
lemma rw2E_spec (j : Fin 30) (col : Fin 6) :
    rw2E j.1 / 64 ^ col.1 % 64 =
      if (tbl2 j.1 % 64).testBit col.1 then
        (if tbl2 j.1 / 128 = 2 then 8 else if tbl2 j.1 / 128 = 3 then 1 else 0)
      else 0 := by
  revert j col; decide +kernel
lemma pop6_eq_card6 (m : Fin 64) :
    pop6 m.1 = (univ.filter fun t : Fin 6 => m.1.testBit t.1).card := by
  revert m; decide +kernel
lemma pop6_fut6 (m : Fin 64) (t : Fin 6) :
    pop6 (m.1 / 2 ^ (t.1 + 1)) = (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ m.1.testBit t'.1).card := by
  revert m t; decide +kernel
-- Case 2' kernel functions
def rem2Of (c sN k : ℕ) : ℕ :=
  if c = 0 then 0 else 6 - 2 * (c / 128 - 1) - (if k = sN then 1 else 0)
def isS2Of (c sN k : ℕ) : ℕ :=
  if c = 0 then 0 else if k = sN then 1 else 0
def isInb2 (c : ℕ) : Bool := Nat.ble 128 c && Nat.beq (c / 64 % 2) 1
def cost2 (c : ℕ) : ℕ := if c = 0 then 0 else 5 - c / 128

def slot2G (c m sN k p : ℕ) : Bool :=
  Nat.beq (Nat.land m (pmap6 p (c % 64))) 0 && Nat.beq (pop6 m) (rem2Of c sN k) &&
  (Nat.ble 128 c || Nat.beq m 0) && Nat.ble m 63

noncomputable def good2P (c0 c1 c2 c3 c4 c5 sN p b0 b1 b2 b3 b4 b5 m0 m1 m2 m3 m4 m5 : ℕ) : Bool :=
  slot2G c0 m0 sN 0 p && slot2G c1 m1 sN 1 p && slot2G c2 m2 sN 2 p &&
  slot2G c3 m3 sN 3 p && slot2G c4 m4 sN 4 p && slot2G c5 m5 sN 5 p &&
  forceB (tabB (isS2Of c0 sN 0) m0 (pmap6 p b0) + tabB (isS2Of c1 sN 1) m1 (pmap6 p b1) +
      tabB (isS2Of c2 sN 2) m2 (pmap6 p b2) + tabB (isS2Of c3 sN 3) m3 (pmap6 p b3) +
      tabB (isS2Of c4 sN 4) m4 (pmap6 p b4) + tabB (isS2Of c5 sN 5) m5 (pmap6 p b5)) fun S =>
    allLt 30 fun j => Nat.ble (S / 16 ^ j % 16) (j % 5 + 1)
set_option maxHeartbeats 800000 in
/-- Soundness of `good2P`: any passing `good2P` schedule closes Case 2' via `close_of_k7_beta_precover`. -/
theorem good2P_sound (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (hmeet : ∀ c : Fin 6, (b₁ ∩ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).Nonempty)
    (cols0 : Fin 6 → Fin 6) (hcols0_inj : Function.Injective cols0)
    (vs : Fin 6 → Option (Fin 13))
    (hvs_inj : ∀ i j : Fin 6, ∀ x : Fin 13, vs i = some x → vs j = some x → i = j)
    (hvs_cov : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ∃ i : Fin 6, vs i = some v)
    (cs bon ms : Fin 6 → ℕ)
    (hcs_ok : ∀ i : Fin 6, match vs i with
      | none => cs i = 0
      | some v => 128 ≤ cs i ∧ cs i / 128 - 1 = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ∧
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 ∧
          (cs i / 64 % 2 = 1 ↔ v ∈ b₁) ∧
          ∀ j : Fin 6, v ∈ ((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1) → (cs i % 64).testBit j.1 = true)
    (hbon_lt : ∀ i : Fin 6, bon i < 64)
    (hbon_ok : ∀ i : Fin 6, ∀ v : Fin 13, vs i = some v → ∀ j : Fin 6, (bon i).testBit j.1 = true →
      v ∉ b₁ ∧ 1 ≤ (((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card)
    (sN : ℕ) (p : Fin 23)
    (hsN_ok : sN = 6 ∨ ∃ i : Fin 6, i.1 = sN ∧ ∃ v : Fin 13, vs i = some v ∧ v ∈ b₁)
    (hgood : good2P (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) sN p.1
      (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) (bon 5) (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) (ms 5) = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let S (c : Fin 6) : Finset (Fin 13) := (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  simp only [good2P, forceB_eq, Bool.and_eq_true] at hgood
  have hslot : ∀ i : Fin 6, slot2G (cs i) (ms i) sN i.1 p.1 = true := fun i => by
    fin_cases i
    · exact hgood.1.1.1.1.1.1
    · exact hgood.1.1.1.1.1.2
    · exact hgood.1.1.1.1.2
    · exact hgood.1.1.1.2
    · exact hgood.1.1.2
    · exact hgood.1.2
  have hall := hgood.2
  have hm_lt64 : ∀ i : Fin 6, ms i < 64 := fun i => by
    have h := hslot i; simp only [slot2G, Bool.and_eq_true, Nat.ble_eq] at h; omega
  have hm_pop : ∀ i : Fin 6, pop6 (ms i) = rem2Of (cs i) sN i.1 := fun i => by
    have h := hslot i; simp only [slot2G, Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.1.2
  have hm_disj : ∀ i : Fin 6, Nat.land (ms i) (pmap6 p.1 (cs i % 64)) = 0 := fun i => by
    have h := hslot i; simp only [slot2G, Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.1.1
  let cols : Fin 6 → Fin 6 := fun t => cols0 (p6fn p t)
  have hcols_inj : Function.Injective cols := hcols0_inj.comp (p6fn_inj p)
  let A (t : Fin 6) : Finset (Fin 13) :=
    univ.filter fun v : Fin 13 => ∃ i : Fin 6, vs i = some v ∧ (ms i).testBit t.1 = true
  let needV (v : Fin 13) : ℕ :=
    if h : ∃ i : Fin 6, vs i = some v then rem2Of (cs h.choose) sN h.choose.1 else 0
  have hneed_eq : ∀ i : Fin 6, ∀ v : Fin 13, vs i = some v → needV v = rem2Of (cs i) sN i.1 := by
    intro i v hvi
    have hex : ∃ j : Fin 6, vs j = some v := ⟨i, hvi⟩
    dsimp only [needV]; rw [dif_pos hex]
    have heq : hex.choose = i := hvs_inj hex.choose i v hex.choose_spec hvi
    rw [heq]
  have hneed_le : ∀ v : Fin 13, needV v ≤ (univ.filter fun t : Fin 6 => v ∈ A t).card := by
    intro v; by_cases hex : ∃ i : Fin 6, vs i = some v
    · obtain ⟨i, hvi⟩ := hex
      rw [hneed_eq i v hvi, ← hm_pop i, pop6_eq_card6 ⟨ms i, hm_lt64 i⟩]
      refine card_le_card fun t ht => mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, i, hvi, (mem_filter.mp ht).2⟩⟩
    · dsimp only [needV]; rw [dif_neg hex]; exact Nat.zero_le _
  have hstair : ∀ t : Fin 6, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = univ.image f ∧
      ∀ k : Fin r,
        (k.1 + 1) + min
          (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f k ∉ S (cols t')).card
          (needV (f k) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f k ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f k ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t
    let score (v : Fin 13) : ℕ :=
      if h : ∃ i : Fin 6, vs i = some v then
        1 + isS2Of (cs h.choose) sN h.choose.1 +
        (if (pmap6 p.1 (bon h.choose)).testBit t.1 then 1 else 0) +
        pop6 (ms h.choose / 2 ^ (t.1 + 1))
      else 1
    have hscore_eq : ∀ i : Fin 6, ∀ v : Fin 13, vs i = some v →
        score v = 1 + isS2Of (cs i) sN i.1 +
          (if (pmap6 p.1 (bon i)).testBit t.1 then 1 else 0) + pop6 (ms i / 2 ^ (t.1 + 1)) := by
      intro i v hvi
      have hex : ∃ j : Fin 6, vs j = some v := ⟨i, hvi⟩
      dsimp only [score]; rw [dif_pos hex]
      have heq : hex.choose = i := hvs_inj hex.choose i v hex.choose_spec hvi
      rw [heq]
    have hcnt : ∀ b : ℕ, ((A t).filter fun v => score v ≤ b).card ≤ b := by
      intro b
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : ((A t).filter fun v => score v ≤ 0) = ∅ := by
          rw [eq_empty_iff_forall_notMem]; intro v hv
          have hle := (mem_filter.mp hv).2; dsimp only [score] at hle; split_ifs at hle <;> omega
        rw [hemp, card_empty]
      · by_cases hb6 : 6 ≤ b
        · have hsub : (A t).filter (fun v => score v ≤ b) ⊆ univ.image fun i : Fin 6 => (vs i).getD 0 := by
            intro v hv; obtain ⟨i, hvi, _⟩ := (mem_filter.mp (mem_filter.mp hv).1).2
            exact mem_image.mpr ⟨i, mem_univ _, by simp [hvi]⟩
          have h6 : (univ.image fun i : Fin 6 => (vs i).getD 0).card ≤ 6 := card_image_le.trans (by simp)
          exact (card_le_card hsub).trans (h6.trans hb6)
        · let bf : Fin 5 := ⟨b - 1, by omega⟩
          have hj_lt : 5 * t.1 + bf.1 < 30 := by dsimp [bf]; omega
          have hble := allLt_true hall (5 * t.1 + bf.1) hj_lt
          rw [Nat.ble_eq] at hble
          have hmod5 : (5 * t.1 + bf.1) % 5 + 1 = b := by dsimp [bf]; omega
          rw [hmod5] at hble
          let term : Fin 6 → ℕ := fun i => tabB (isS2Of (cs i) sN i.1) (ms i) (pmap6 p.1 (bon i))
          have hsum_eq : term 0 + term 1 + term 2 + term 3 + term 4 + term 5 = ∑ i : Fin 6, term i := by
            rw [Fin.sum_univ_six]
          have hisS_lt : ∀ i : Fin 6, isS2Of (cs i) sN i.1 < 2 := fun i => by
            dsimp only [isS2Of]; split_ifs <;> omega
          have hbon_p_lt : ∀ i : Fin 6, pmap6 p.1 (bon i) < 64 := fun i => pmap6_lt p ⟨bon i, hbon_lt i⟩
          have hcarry : ∀ j : ℕ, ∑ i : Fin 6, (term i / 16 ^ j % 16) < 16 := fun j => by
            have hle1 : ∑ i : Fin 6, (term i / 16 ^ j % 16) ≤ ∑ _i : Fin 6, 1 :=
              sum_le_sum fun i _ => tabB_nibble_le1 ⟨isS2Of (cs i) sN i.1, hisS_lt i⟩
                ⟨ms i, hm_lt64 i⟩ ⟨pmap6 p.1 (bon i), hbon_p_lt i⟩ j
            rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle1; omega
          have hnib := base_sum_no_carry 16 (by decide) term hcarry (5 * t.1 + bf.1)
          change (term 0 + term 1 + term 2 + term 3 + term 4 + term 5) / 16 ^ (5 * t.1 + bf.1) % 16 ≤ b at hble
          rw [hsum_eq, hnib] at hble
          have hcard_le : ((A t).filter fun v => score v ≤ b).card ≤ ∑ i : Fin 6, (term i / 16 ^ (5 * t.1 + bf.1) % 16) := by
            let I : Finset (Fin 6) := univ.filter fun i =>
              (ms i).testBit t.1 = true ∧ 1 + isS2Of (cs i) sN i.1 +
                (if (pmap6 p.1 (bon i)).testBit t.1 then 1 else 0) + pop6 (ms i / 2 ^ (t.1 + 1)) ≤ bf.1 + 1
            have hI_eq : ∑ i : Fin 6, (term i / 16 ^ (5 * t.1 + bf.1) % 16) = I.card := by
              rw [card_filter]
              refine sum_congr rfl fun i _ =>
                tabB_nibble ⟨isS2Of (cs i) sN i.1, hisS_lt i⟩ ⟨ms i, hm_lt64 i⟩ ⟨pmap6 p.1 (bon i), hbon_p_lt i⟩ t bf
            rw [hI_eq]
            refine Finset.card_le_card_of_injOn (fun v => if h : ∃ i : Fin 6, vs i = some v then h.choose else 0) ?_ ?_
            · intro v hv
              obtain ⟨hvA, hsc⟩ := mem_filter.mp hv
              obtain ⟨i, hvi, hbit⟩ := (mem_filter.mp hvA).2
              have hex : ∃ j : Fin 6, vs j = some v := ⟨i, hvi⟩
              dsimp only; rw [dif_pos hex]
              have heq : hex.choose = i := hvs_inj hex.choose i v hex.choose_spec hvi
              rw [heq]; refine mem_filter.mpr ⟨mem_univ _, hbit, ?_⟩
              rw [hscore_eq i v hvi] at hsc; dsimp [bf]; omega
            · intro v1 hv1 v2 hv2 heq
              obtain ⟨i1, hvi1, _⟩ := (mem_filter.mp (mem_filter.mp hv1).1).2
              obtain ⟨i2, hvi2, _⟩ := (mem_filter.mp (mem_filter.mp hv2).1).2
              have hx1 : ∃ j : Fin 6, vs j = some v1 := ⟨i1, hvi1⟩
              have hx2 : ∃ j : Fin 6, vs j = some v2 := ⟨i2, hvi2⟩
              dsimp only at heq; rw [dif_pos hx1, dif_pos hx2] at heq
              have h1 := hx1.choose_spec; rw [heq] at h1
              exact Option.some.inj (h1.symm.trans hx2.choose_spec)
          exact hcard_le.trans hble
    obtain ⟨r, f, hf_inj, hf_img, hf_sc⟩ := exists_staircase_enum (A t) score hcnt
    refine ⟨r, f, hf_inj, hf_img, fun k => ?_⟩
    have hfkA : f k ∈ A t := hf_img.symm ▸ mem_image_of_mem f (mem_univ k)
    obtain ⟨i, hvi, hbit⟩ := (mem_filter.mp hfkA).2
    have hsc := hf_sc k
    rw [hscore_eq i (f k) hvi] at hsc
    have hnotS : f k ∉ S (cols t) := by
      intro hin
      have hcs := hcs_ok i; rw [hvi] at hcs
      have htb_u : (cs i % 64).testBit (p6fn p t).1 = true := hcs.2.2.2.2 (p6fn p t) hin
      have htb_p : (pmap6 p.1 (cs i % 64)).testBit t.1 = true := by
        rw [pmap6_bit p ⟨cs i % 64, Nat.mod_lt _ (by decide)⟩ t]; exact htb_u
      have h0 := congrArg (fun n => n.testBit t.1) (hm_disj i)
      change (ms i &&& pmap6 p.1 (cs i % 64)).testBit t.1 = Nat.testBit 0 t.1 at h0
      rw [Nat.testBit_and, hbit, htb_p, Nat.zero_testBit] at h0; exact Bool.noConfusion h0
    have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) (f k) hnotS
    rw [hS6 (cols t)] at hlb
    have hhit_ge : (if f k ∈ b₁ then 1 else 0) + (if (pmap6 p.1 (bon i)).testBit t.1 then 1 else 0) ≤
        ((S (cols t)).filter fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), f k ∈ B ∧ u ∈ B).card := by
      by_cases hfb : f k ∈ b₁
      · have hbn : (pmap6 p.1 (bon i)).testBit t.1 = false := by
          cases htb : (pmap6 p.1 (bon i)).testBit t.1
          · rfl
          · exfalso; rw [pmap6_bit p ⟨bon i, hbon_lt i⟩ t] at htb
            exact (hbon_ok i (f k) hvi (p6fn p t) htb).1 hfb
        rw [if_pos hfb, hbn]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        obtain ⟨u, hu⟩ := hmeet (cols t)
        rw [Finset.one_le_card]; refine ⟨u, ?_⟩; simp only [mem_filter]
        exact ⟨(mem_inter.mp hu).2, b₁, ⟨hb₁L, by omega⟩, hfb, (mem_inter.mp hu).1⟩
      · rw [if_neg hfb, zero_add]
        split_ifs with hb
        · rw [pmap6_bit p ⟨bon i, hbon_lt i⟩ t] at hb
          exact (hbon_ok i (f k) hvi (p6fn p t) hb).2
        · exact Nat.zero_le _
    have hfut_eq : pop6 (ms i / 2 ^ (t.1 + 1)) =
        (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f k ∈ A t').card := by
      rw [pop6_fut6 ⟨ms i, hm_lt64 i⟩ t]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, A]
      constructor
      · rintro ⟨hlt, hbt⟩; exact ⟨hlt, i, hvi, hbt⟩
      · rintro ⟨hlt, j, hvj, hbt⟩; rw [hvs_inj j i (f k) hvj hvi] at hbt; exact ⟨hlt, hbt⟩
    have hfut_lt : pop6 (ms i / 2 ^ (t.1 + 1)) + 1 ≤ rem2Of (cs i) sN i.1 := by
      rw [← hm_pop i, pop6_eq_card6 ⟨ms i, hm_lt64 i⟩, pop6_fut6 ⟨ms i, hm_lt64 i⟩ t]
      have hsub : insert t (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ (ms i).testBit t'.1 = true) ⊆
          univ.filter fun t' : Fin 6 => (ms i).testBit t'.1 = true := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨mem_univ _, hbit⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx').2.2⟩
      have hnot : t ∉ univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ (ms i).testBit t'.1 = true := by simp
      have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega
    have hcs := hcs_ok i; rw [hvi] at hcs
    obtain ⟨hge128, hd3eq, hd3le2, _, _⟩ := hcs
    have hneed_fk := hneed_eq i (f k) hvi
    have hc_ne0 : cs i ≠ 0 := by omega
    have hni_eq : rem2Of (cs i) sN i.1 + isS2Of (cs i) sN i.1 = 6 - 2 * d3 (f k) := by
      dsimp only [rem2Of, isS2Of]; rw [if_neg hc_ne0, if_neg hc_ne0]
      change (6 - 2 * (cs i / 128 - 1) - if i.1 = sN then 1 else 0) + (if i.1 = sN then 1 else 0) =
        6 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => f k ∈ b).card
      split_ifs <;> omega
    have hmin_le : min (univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f k ∉ S (cols t')).card
        (needV (f k) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f k ∈ A t').card) ≤
        needV (f k) - 1 - (univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f k ∈ A t').card := Nat.min_le_right _ _
    rw [hneed_fk, ← hfut_eq] at hmin_le ⊢
    change _ ≤ _
    have hni_eq' : rem2Of (cs i) sN i.1 + isS2Of (cs i) sN i.1 =
        6 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => f k ∈ b).card := hni_eq
    split_ifs at hlb hhit_ge hsc <;> omega
  obtain ⟨N6, hN6_sub, hN6_match, hN6_disjS, hN6_pdisj, hN6_cov⟩ :=
    build_precover_dynamic_future L S cols hcols_inj needV A hneed_le hstair
  let c3' : ↑L3 → Fin 7 := fun B =>
    if h : B.1 = b₁ then 6 else (c3 ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨h, B.2⟩⟩).castSucc
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c => if h : c.val < 6 then N6 ⟨c.val, h⟩ else ∅
  have hbi0 : Finset.univ.biUnion N0 = Finset.univ.biUnion N6 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, N0]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h; exact ⟨⟨c.val, h⟩, hc⟩; exact absurd hc (notMem_empty _)
    · rintro ⟨c, hc⟩; exact ⟨c.castSucc, by simp [c.isLt, hc]⟩
  let s : Fin 13 :=
    if h : ∃ i : Fin 6, i.1 = sN ∧ ∃ v : Fin 13, vs i = some v ∧ v ∈ b₁ then h.choose_spec.2.choose else 0
  have hs_eq : ∀ i : Fin 6, i.1 = sN → ∀ v : Fin 13, vs i = some v → v ∈ b₁ → s = v := by
    intro i hi v hvi hvb
    have hex : ∃ j : Fin 6, j.1 = sN ∧ ∃ w : Fin 13, vs j = some w ∧ w ∈ b₁ := ⟨i, hi, v, hvi, hvb⟩
    dsimp only [s]; rw [dif_pos hex]
    have hj : hex.choose = i := Fin.ext (hex.choose_spec.1.trans hi.symm)
    have hsp : vs hex.choose = some hex.choose_spec.2.choose := hex.choose_spec.2.choose_spec.1
    have hsp' : vs i = some hex.choose_spec.2.choose := hj ▸ hsp
    exact Option.some.inj (hsp'.symm.trans hvi)
  exact close_of_k7_beta_precover L hsize hlin hcov b₁ hb₁L hb₁4 hb3 hMcore c3'
    (fun A B hAB hint => by
      dsimp only [c3']; split_ifs with hA hB hB
      · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
      · exact Fin.ne_of_val_ne (by simp; omega)
      · exact Fin.ne_of_val_ne (by simp; omega)
      · intro heq; exact hc3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩
          ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩ (fun h => hAB (Subtype.ext (Subtype.mk.inj h))) hint
          (Fin.castSucc_inj.mp heq))
    (fun A hA => by dsimp only [c3'] at hA; split_ifs at hA with h; exact h; exact absurd (congrArg Fin.val hA) (by simp; omega))
    N0
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_sub ⟨c.val, h⟩; exact empty_subset _)
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_match ⟨c.val, h⟩; exact fun _ he => absurd he (notMem_empty _))
    (fun A e he => by
      dsimp only [c3', N0] at he; split_ifs at he with hA hlt hlt
      · omega
      · exact absurd he (notMem_empty _)
      · have hdj := hN6_disjS (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩) e he
        exact disjoint_left.mpr fun z hzA hze =>
          disjoint_left.mp hdj hze (mem_biUnion.mpr ⟨⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩,
            mem_filter.mpr ⟨mem_univ _, rfl⟩, hzA⟩)
      · exfalso; have := (c3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩).isLt
        simp only [Fin.val_castSucc] at hlt; omega)
    (fun c₁ c₂ hne => by
      dsimp only [N0]; split_ifs with h1 h2
      · exact hN6_pdisj ⟨c₁.val, h1⟩ ⟨c₂.val, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _)
    (by simp [N0]) s
    (fun v hv => by
      rw [hbi0]
      obtain ⟨i, hvi⟩ := hvs_cov v hv
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N6)
      have hcv := hN6_cov v; rw [hneed_eq i v hvi] at hcv
      have hcs := hcs_ok i; rw [hvi] at hcs
      obtain ⟨hge128, hd3eq, _, _, _⟩ := hcs
      have hc_ne0 : cs i ≠ 0 := by omega
      dsimp only [rem2Of] at hcv; rw [if_neg hc_ne0] at hcv
      by_cases hvb : v ∈ b₁
      · rw [if_pos hvb] at hdeg; split_ifs at hcv <;> omega
      · have hisN : i.1 ≠ sN := by
          rcases hsN_ok with rfl | ⟨j, hj, w, hw, hwb⟩
          · omega
          · intro h; have hji : j = i := Fin.ext (hj.trans h.symm)
            rw [hji, hvi] at hw; exact hvb (Option.some.inj hw ▸ hwb)
        rw [if_neg hisN] at hcv; rw [if_neg hvb] at hdeg; omega)
    (fun v hv hvs hvb => by
      rw [hbi0]
      obtain ⟨i, hvi⟩ := hvs_cov v hv
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N6)
      have hcv := hN6_cov v; rw [hneed_eq i v hvi] at hcv
      have hcs := hcs_ok i; rw [hvi] at hcs
      obtain ⟨hge128, hd3eq, _, _, _⟩ := hcs
      have hc_ne0 : cs i ≠ 0 := by omega
      have hisN : i.1 ≠ sN := fun h => hvs (hs_eq i h v hvi hvb).symm
      dsimp only [rem2Of] at hcv; rw [if_neg hc_ne0, if_neg hisN] at hcv
      rw [if_pos hvb] at hdeg; omega)


def NALL : ℕ := 7215
def ENDA : ℕ := 3732
def ENDB : ℕ := 6643

def hk_0 : ℕ := 0x2e7380002e7314002e7304002e7300002e7080002e7000002e1000002e0000002d6b1cc02d6ac6002d6ac1e02d6a9cc02d6a46202d6a45e02d69c6002d691cc02d68c5202d68c5002d68c4e02d68c4202d68c4002d68c1602d68c1402d68c1002d68c0e02d68c0202d68c0002d68bd602d689cc02d671cc02d659cc02d6398002d5aca002d5a4a202d5a49e02d5a3d002d5a3ce02d5a3c202d5a3c002d5a1cc02d59ca002d59c1002d59c0e02d59c0202d59c0002d5945202d5945002d5944e02d5944202d5944002d5941602d5941402d5941002d5940e02d5940202d5940002d593d602d591cc02d58c1a02d58c1802d58bda02d5841c02d583dc02d583d002d583ce02d583c202d583c002d5821002d5820e02d5820002d581ce02d581cc02d581c002d5804002d5800002d571cc02d569cc02d549cc02d5398002d49ca202d49c5002d49c4e02d49c4202d49c4002d4945602d4945402d4945002d4944e02d4944202d4944002d48c5a02d48c5802d48c1c02d48bdc02d48bd002d48bce02d48bc202d48bc002d48a1002d48a0e02d48a0002d489ce02d489cc02d489c002d4884002d4880002d471cc02d451cc02d3945602d38c5a02d38c1c02d38c1002d38c0e02d38c0202d38c0002d359cc02d2944e02d28c4e02d28c0e02d28ace02d28a4e02d28a0e02d289ce02d289c002d2828e02d27ace02d271cc02d259cc02d2398002d18b4e02d183ce02d1838e02d1830e02d1820e02d181ce02d181c002d17b4e02d171cc02d169cc02d14a1002d14a0e02d14a0002d149ce02d149cc02d149c002d1484002d1480002d1420002d141c002d1404002d1400002d139c002d1398002d1384002d1380002d1080002d1000002d07b8e02d071cc02d0521002d0520e02d0520002d051ce02d051cc02d051c002d0504002d0500002cf5a1002cf5a0e02cf5a0002cf59ce02cf59cc02cf59c002cf584002cf580002ce71cc02ce69cc02ce59cc02ce49cc02ce398002cd51cc02cc59cc02cb398002c8398002c7398002c7304002c7300002b5a4a402b5949202b5949002b5948e02b5948202b5948002b5941a02b5941802b593da02b49ca402b49c9002b49c8e02b49c8202b49c8002b4949602b4949402b4949002b4948e02b4948202b4948002b4945a02b4945802b4941c02b493dc02b493d002b493ce02b493c202b493c002b4921002b4920e02b4920002b491ce02b491cc02b491c002b4904002b4900002b461cc02b3949602b3945a02b3941c02b3941002b3940e02b3940202b3940002b369cc02b2948e02b2944e02b2940e02b292ce02b2924e02b2920e02b291ce02b291c002b28b4e02b283ce02b2838e02b2830e02b2820e02b281ce02b281c002b27b4e02b271cc02b269cc02b24a1002b24a0e02b24a0002b249ce02b249cc02b249c002b2484002b2480002b2420002b241c002b2404002b2400002b239c002b2398002b2384002b2380002b2080002b2000002b0621002b0620e02b0620002b061ce02b061cc02b061c002b0604002b0600002af6a1002af6a0e02af6a0002af69ce02af69cc02af69c002af684002af680002ae69cc02ad61cc02ad398002a731400294945c0293945c029394500293944e0293944202939440029371cc0292944e0292928e02928bce02928b8e02928b0e02928a0e029289ce029289c002927b8e029271cc029252100292520e02925200029251ce029251cc029251c00292504002925000029162100291620e02916200029161ce029161cc029161c00291604002916000028f7210028f720e028f7200028f71ce028f71cc028f71c0028f7040028f7000028e71cc028e61cc028e3980027292ce02728c0e02728b4e0272838e02725a1002725a0e02725a00027259ce027259cc027259c0027258400272580002716a1002716a0e02716a00027169ce027169cc027169c00271684002716800027072100270720e02707200027071ce027071cc027071c00270704002707000026e69cc0252948e0252944e025292ce0252920e025291ce025291c002528c4e02528c0e02528b8e02528b4e02528ace02528a4e02528a0e025289ce025289c00252838e0252828e02527ace02525ace02525a8e02525a0e025259ce025259c0025241c0025239c0025238400252380002518b4e025183ce0251838e0251830e0251820e025181ce025181c002517b4e0251724e0251720e025171ce025171c002516ace02516a8e02516a0e025169ce025169c0025162ce02514a0e025149ce025149c0025141c0025139c0025138400251380002507b8e025072ce0250728e0250720e025071ce025071c00250520e025051ce025051c0024f72ce024f5a0e024f59ce024f59c0024b41c0024b39c0024b3840024b3800024841c0024839c00248384002483800024739c0024739800247384002473800024708000247000002316b4e02316b0e0230734e0230730e0230620e023061ce023061c0022f734e022f6a0e022f69ce022f69c0022d41c0022d39c0022d3840022d38000210738e020f738e020f720e020f71ce020f71c0020e41c0020e39c0020e3840020e380001ce71cc01ce69cc01ce49cc01ce398001cd61cc01cd59cc01cd51cc01cd398001cc59cc01c9398001c8398001c7398001c7304001c7300001aa3980018b39800167314001084200010841c001084000010839c001083980010838000108080001080000010739c0010739800107380001073140010730000107080001070000010100000100000000e7398000e7380000e7318000e7314000e7300000e7080000e7000000e6290000e6280000e6080000e6000000e1000000e00000002000000
def hk_1 : ℕ := 0x2f7b9cc02f7b9c002f7b84002f7b80002f7b5aa02f7b5a402f7b5a202f7b59602f7b59002f7b58e02f7b58202f7b58002f7b56802f7b56402f7b56002f7b55c02f7b55a02f7b55202f7b55002f7b54e02f7b54202f7b54002f7b52202f7b51c02f7b51402f7b4d602f7b49c02f7b49602f7b49002f7b48e02f7b48202f7b48002f7b45c02f7b45a02f7b45202f7b45002f7b44e02f7b44202f7b44002f7b41c02f7b41402f7b3d602f7b39602f7b39202f7b39002f7b38e02f7b38202f7b38002f7b35402f7b31602f7b2d002f7b2ce02f7b2c202f7b2c002f7b21002f7b20e02f7b20002f7b1ce02f7b1cc02f7b1c002f7b04002f7b00002f7ad2402f7ad1802f7acda02f7ac9c02f7ac9a02f7ac9202f7ac9002f7ac8e02f7ac8202f7ac8002f7ac1802f7abda02f7ab9a02f7ab5802f7ab5002f7ab4e02f7ab4202f7ab4002f7a4dc02f7a49c02f7a49402f7a45802f7a3dc02f7a39c02f7a39802f7a39002f7a38e02f7a38202f7a38002f79c9602f79c5a02f79c1c02f79b9a02f7948e02f7944e02f7938e02f792ce02f7920e02f791ce02f791c002f78b4e02f7838e02f7739202f7739002f7738e02f7738202f7738002f7735602f7735402f7735002f7734e02f7734202f7734002f7731602f7725002f7724e02f7724202f7724002f7721002f7720e02f7720002f771ce02f771cc02f771c002f7704002f7700002f76a9002f76a8e02f76a8202f76a8002f762d002f762ce02f762c202f762c002f7420002f741c002f7404002f7400002f739c002f7398002f7384002f7380002f7080002f7000002f6b56202f6b56002f6b52202f6b4a202f6b46202f6b46002f6b45602f6b45202f6b45002f6b44e02f6b44202f6b44002f6b41402f6b3d602f6b1cc02f6ad6402f6ad2602f6ad2402f6ad1e02f6ad1002f6ad0e02f6ad0202f6ad0002f6ace002f6aca402f6aca202f6aca002f6ac9602f6ac9202f6ac9002f6ac8e02f6ac8202f6ac8002f6ac5a02f6ac1e02f6ac1c02f6ac1802f6ac1002f6ac0e02f6ac0202f6ac0002f6abda02f6aa5002f6aa4e02f6aa4202f6aa4002f6aa1002f6aa0e02f6aa0002f6a9ce02f6a9cc02f6a9c002f6a84002f6a80002f6a4e202f6a4a202f6a49402f6a45e02f6a45c02f6a45802f6a45002f6a44e02f6a44202f6a44002f6a3dc02f6a29002f6a28e02f6a28202f6a28002f69c9602f69c6002f69c5a02f69c1c02f69ad002f69ace02f69ac202f69ac002f6948e02f6944e02f692d602f692d402f692d002f692ce02f692c202f692c002f6921002f6920e02f6920002f691ce02f691cc02f691c002f6904002f6900002f68c0e02f68b9202f68b9002f68b8e02f68b8202f68b8002f68b5602f68b5402f68b5002f68b4e02f68b4202f68b4002f68b1602f68a5002f68a4e02f68a4202f68a4002f68a1002f68a0e02f68a0002f689ce02f689cc02f689c002f6884002f6880002f6839602f6839402f6839002f6838e02f6838202f6838002f6829002f6828e02f6828202f6828002f67b9602f67ad002f67ace02f67ac202f67ac002f671cc02f65a1002f65a0e02f65a0002f659ce02f659cc02f659c002f6584002f6580002f6420002f641c002f6404002f6400002f639c002f6398002f6384002f6380002f6080002f6000002f5aca402f5ac9a02f5a4e402f5a4a402f5a49e02f5a49c02f5a49802f5a49002f5a48e02f5a48202f5a48002f5a31002f5a30e02f5a30202f5a30002f59ca002f59c9a02f59b5002f59b4e02f59b4202f59b4002f5948e02f5940e02f5939202f5939002f5938e02f5938202f5938002f5935602f5935402f5935002f5934e02f5934202f5934002f5931602f5925002f5924e02f5924202f5924002f5921002f5920e02f5920002f591ce02f591cc02f591c002f5904002f5900002f58b5a02f58b5802f5839a02f5839802f5831002f5830e02f5830202f5830002f57b9a02f57b5002f57b4e02f57b4202f57b4002f56a1002f56a0e02f56a0002f569ce02f569cc02f569c002f5684002f5680002f49ca202f49c9c02f49b9002f49b8e02f49b8202f49b8002f4944e02f4939602f4939402f4939002f4938e02f4938202f4938002f4929002f4928e02f4928202f4928002f48b9a02f48b9802f48b1002f48b0e02f48b0202f48b0002f4839c02f47b9c02f47b9002f47b8e02f47b8202f47b8002f4721002f4720e02f4720002f471ce02f471cc02f471c002f4704002f4700002f3939602f392d002f392ce02f392c202f392c002f38b9a02f38b5002f38b4e02f38b4202f38b4002f3839c02f3839002f3838e02f3838202f3838002f2948e02f2944e02f2938e02f292ce02f2920e02f291ce02f291c002f28c0e02f28b8e02f28b4e02f28a4e02f28a0e02f289ce02f289c002f2838e02f2828e02f27ace02f272ce02f2724e02f2720e02f271ce02f271c002f26a8e02f262ce02f25a0e02f259ce02f259c002f241c002f239c002f2384002f2380002f1830e02f17b4e02f1734e02f16b0e02f16a0e02f169ce02f169c002f07b8e02f0738e02f0730e02f0720e02f071ce02f071c002ef734e02ee71cc02ee69cc02ee4a1002ee4a0e02ee4a0002ee49ce02ee49cc02ee49c002ee484002ee480002ee420002ee41c002ee404002ee400002ee39c002ee398002ee384002ee380002ee080002ee000002ed521002ed520e02ed520002ed51ce02ed51cc02ed51c002ed504002ed500002ec5a1002ec5a0e02ec5a0002ec59ce02ec59cc02ec59c002ec584002ec580002e8420002e841c002e8404002e8400002e839c002e8398002e8384002e8380002e8080002e8000002e739c002e7398002e738400
def hk_2 : ℕ := 0x3727ace03718b4e037183ce0371838e0371830e0371820e037181ce037181c003717b4e03714a0e037149ce037149c0037141c0037139c0037138400371380003707b8e0370520e037051ce037051c0036f5a0e036f59ce036f59c0036e71cc036e69cc036e59cc036e49cc036e3980036d51cc036c59cc036b398003683980036739800367304003673000035abda4035a948e0359c5ec0359c48e0359bdec0359bdd80359bda60359bda40359bd9e0359bd900359bd8e0359bd820359bd800359bce40359bc8e0359bb100359bb0e0359bb020359bb000359b3d00359b3ce0359b3c20359b3c00359b1cc03599c9003599c8e03599c8203599c800359948e035993ce0359920e035991ce035991c0035961cc0358bdda0358bda80358bda00358bd240358bb500358bb4e0358bb420358bb400358b4100358b40e0358b4020358b4000358a4900358a48e0358a4820358a4800358940e035869cc0357bdec0357bdda0357bdac0357bda80357bda40357bda00357bd9c0357bd9a0357bd920357bd900357bd8e0357bd820357bd800357bd240357bd180357bcda0357bc8e0357bb9a0357bb580357bb500357bb4e0357bb420357bb400357b5a20357b5a00357b5640357b5260357b5240357b51e0357b5100357b50e0357b5020357b5000357b4e00357b4960357b4920357b4900357b48e0357b4820357b4800357b45a0357b41c0357b4180357b4100357b40e0357b4020357b4000357b3da0357b2500357b24e0357b2420357b2400357b2100357b20e0357b2000357b1ce0357b1cc0357b1c00357b0400357b0000357ac9a0357a4e40357a49c0357a4980357a4900357a48e0357a4820357a4800357a3100357a30e0357a3020357a30003579c9a03579b5003579b4e03579b4203579b400357948e0357940e0357938e0357934e0357924e0357920e035791ce035791c00357830e03577b4e03576a1003576a0e03576a00035769ce035769cc035769c003576840035768000356b4600356b41e0356b1cc0356aca00356a4a20356a49e0356a3d00356a3ce0356a3c20356a3c00356a1cc03569ca003569c1003569c0e03569c0203569c000356944e0356940e035691cc035683ce035682100356820e03568200035681ce035681cc035681c00356804003568000035671cc035669cc035649cc035639800355a4a40355948e03549ca403549c9003549c8e03549c8203549c800354948e035493ce035492100354920e03549200035491ce035491cc035491c00354904003549000035461cc0353940e035369cc0352948e0352944e0352940e035292ce0352924e0352920e035291ce035291c003528b4e035283ce0352838e0352830e0352820e035281ce035281c003527b4e03524a0e035249ce035249c0035241c0035239c003523840035238000350620e035061ce035061c0034f6a0e034f69ce034f69c0034e69cc034d61cc034d3980034731400338bddc0338bdaa0338bda20338bd640338bb900338bb8e0338bb820338bb800338b4500338b44e0338b4420338b4400338ac900338ac8e0338ac820338ac800338944e033871cc0337bddc0337bdaa0337bda20337bd9c0337bd940337bd640337bd580337bcdc0337bb9c0337bb980337bb900337bb8e0337bb820337bb800337b5a20337b5660337b5640337b55e0337b5500337b54e0337b5420337b5400337b4e20337b4940337b45c0337b4580337b4500337b44e0337b4420337b4400337b3dc0337b2900337b28e0337b2820337b2800337ace40337ac9c0337ac980337ac900337ac8e0337ac820337ac800337ab100337ab0e0337ab020337ab0003379c9c03379b9003379b8e03379b8203379b800337944e0337938e0337928e03378b0e03377b8e033772100337720e03377200033771ce033771cc033771c003377040033770000336b4620336b45e0336aca20336ac9e0336abd00336abce0336abc20336abc00336a9cc03369ca203369c5003369c4e03369c4203369c400336944e03368bce03368a1003368a0e03368a00033689ce033689cc033689c00336884003368800033671cc033651cc0335aca403359ca403359c9003359c8e03359c8203359c800335948e033593ce033592100335920e03359200033591ce033591cc033591c00335904003359000033561cc0333944e033371cc0332944e0332928e03328bce03328b8e03328b0e03328a0e033289ce033289c003327b8e0332520e033251ce033251c00331620e033161ce033161c0032f720e032f71ce032f71c0032e71cc032e61cc032e39800317bd960317bd5a0317bd1c0317bb9a0317b5680317b5600317b5220317b4960317b45a0317b41c0317b2d00317b2ce0317b2c20317b2c00317ad240317ac9a0317ab500317ab4e0317ab420317ab400317a49c0317a3900317a38e0317a3820317a380031792ce03178b4e0317838e0316b4600316aca00316ac100316ac0e0316ac020316ac000316a4a20316a4500316a44e0316a4420316a44003168c0e031659cc0315a4a40315a4900315a48e0315a4820315a4800315940e031569cc0314944e031471cc031292ce03128c0e03128b4e0312838e03125a0e031259ce031259c003116a0e031169ce031169c00310720e031071ce031071c0030e69cc02f7bdec02f7bddc02f7bdd002f7bdce02f7bdc202f7bdc002f7bdac02f7bdaa02f7bda402f7bda202f7bd9c02f7bd9602f7bd9002f7bd8e02f7bd8202f7bd8002f7bd6402f7bd5a02f7bd1c02f7bc8e02f7bb9c02f7bb9a02f7bb9202f7bb9002f7bb8e02f7bb8202f7bb8002f7bb5402f7bb1602f7ba1002f7ba0e02f7ba0002f7b9ce0
def hk_3 : ℕ := 0x396838e0396828e03967ace039671cc03965a1003965a0e03965a00039659ce039659cc039659c0039658400396580003964200039641c00396404003964000039639c003963980039638400396380003960800039600000395ac9a0395a4e40395a49c0395a4980395a4900395a48e0395a4820395a4800395a3100395a30e0395a3020395a30003959c9a03959b5003959b4e03959b4203959b400395948e0395940e0395938e0395934e0395924e0395920e039591ce039591c00395830e03957b4e03956a1003956a0e03956a00039569ce039569cc039569c0039568400395680003949c9c03949b9003949b8e03949b8203949b800394944e0394938e0394928e03948b0e03947b8e039472100394720e03947200039471ce039471cc039471c00394704003947000039392ce03938b4e0393838e0392948e0392944e0392938e039292ce0392920e039291ce039291c003928c0e03928b8e03928b4e03928a4e03928a0e039289ce039289c00392838e0392828e03927ace039272ce0392724e0392720e039271ce039271c003926a8e039262ce03925a0e039259ce039259c0039241c0039239c003923840039238000391830e03917b4e0391734e03916b0e03916a0e039169ce039169c003907b8e0390738e0390730e0390720e039071ce039071c0038f734e038e4a0e038e49ce038e49c0038e41c0038e39c0038e3840038e3800038d520e038d51ce038d51c0038c5a0e038c59ce038c59c0038841c0038839c00388384003883800038739c00387398003873840038738000387080003870000037bd5ee037bd1cc037bbdee037bbdea037bbdd6037bbdd0037bbdce037bbdc2037bbdc0037bbd62037bbd60037bbd22037bbc4e037bb9cc037bb1cc037ba9cc037b8c4e037b8c0e037b71cc037b59cc037b3980037ace2e037acdee037acde6037acdd0037acdce037acdc2037acdc0037acbce037ac9cc037ac5e8037ac40e037abdee037abdec037abde8037abddc037abdda037abdd2037abdd0037abdce037abdc2037abdc0037abda2037abda0037abd64037abd26037abd24037abd1e037abd10037abd0e037abd02037abd00037abce0037abc8e037abc0e037aba50037aba4e037aba42037aba40037aba10037aba0e037aba00037ab9ce037ab9cc037ab9c0037ab840037ab800037ab1cc037aa3d0037aa3ce037aa3c2037aa3c0037aa1cc037a9c10037a9c0e037a9c02037a9c00037a944e037a940e037a83ce037a820e037a81ce037a81c0037a71cc037a69cc037a49cc037a39800379c5ea0379c44e0379bdea0379bddc0379bdd40379bda20379bd660379bd640379bd5e0379bd500379bd4e0379bd420379bd400379bce20379bc4e0379ba900379ba8e0379ba820379ba800379abd00379abce0379abc20379abc00379a9cc03799c5003799c4e03799c4203799c400379944e03798bce03798a0e037989ce037989c0037971cc037951cc0378bdd60378bd680378bd600378bd220378bad00378bace0378bac20378bac00378ac100378ac0e0378ac020378ac000378a4500378a44e0378a4420378a44003788c0e037859cc0377bdee0377bdec0377bdea0377bddc0377bdd60377bdd00377bdce0377bdc20377bdc00377bdaa0377bda40377bda20377bd960377bd900377bd8e0377bd820377bd800377bd680377bd640377bd600377bd5c0377bd5a0377bd520377bd500377bd4e0377bd420377bd400377bd220377bd1c0377bd140377bcd60377bc8e0377bc4e0377bb960377bb920377bb900377bb8e0377bb820377bb800377bb540377bb160377bad00377bace0377bac20377bac00377ba100377ba0e0377ba000377b9ce0377b9cc0377b9c00377b8400377b8000377b5620377b5600377b5220377b4560377b4520377b4500377b44e0377b4420377b4400377b4140377b3d60377b1cc0377ad640377ad260377ad240377ad1e0377ad100377ad0e0377ad020377ad000377ace00377ac960377ac920377ac900377ac8e0377ac820377ac800377ac5a0377ac1c0377ac180377ac100377ac0e0377ac020377ac000377abda0377aa500377aa4e0377aa420377aa400377aa100377aa0e0377aa000377a9ce0377a9cc0377a9c00377a8400377a8000377a4e20377a4940377a45c0377a4580377a4500377a44e0377a4420377a4400377a3dc0377a2900377a28e0377a2820377a28003779c9603779c5a03779c1c03779ad003779ace03779ac203779ac00377948e0377944e037792ce0377920e037791ce037791c003778c0e03778b8e03778b4e03778a4e03778a0e037789ce037789c00377838e0377828e03777ace037771cc03775a1003775a0e03775a00037759ce037759cc037759c0037758400377580003774200037741c00377404003774000037739c003773980037738400377380003770800037700000376b1cc0376ac600376ac1e0376a9cc0376a4620376a45e03769c60037691cc03768c4e03768c0e037689cc037671cc037659cc037639800375aca00375a4a20375a49e0375a3d00375a3ce0375a3c20375a3c00375a1cc03759ca003759c1003759c0e03759c0203759c000375944e0375940e037591cc037583ce037582100375820e03758200037581ce037581cc037581c00375804003758000037571cc037569cc037549cc0375398003749ca203749c5003749c4e03749c4203749c400374944e03748bce03748a1003748a0e03748a00037489ce037489cc037489c00374884003748800037471cc037451cc03738c0e037359cc0372944e03728c4e03728c0e03728ace03728a4e03728a0e037289ce037289c00372828e0
def hk_4 : ℕ := 0x39cddaa039cdd8e039cdd68039cdd4e039cdc8e039cdc4e039cdb8e039cdace039cda0e039cd9ce039cd9c0039cd5ac039cd5a8039cd58e039cd48e039cd34e039ccdaa039ccb8e039cbdce039cbdac039cbdaa039cbd8e039cbc8e039cbb8e039cba0e039cb9ce039cb9c0039cb5aa039cb596039cb590039cb58e039cb582039cb580039cb568039cb55c039cb55a039cb552039cb550039cb54e039cb542039cb540039cb51c039cb514039cb4d6039cb48e039cb44e039cb38e039cb2ce039cb20e039cb1ce039cb1c0039cad18039cacda039cac8e039cab4e039ca4dc039ca38e039c948e039c944e039c938e039c92ce039c920e039c91ce039c91c0039c8b4e039c838e039c738e039c734e039c724e039c720e039c71ce039c71c0039c6a8e039c62ce039c41c0039c39c0039c3840039c3800039bddea039bddce039bdc4e039bd666039bd64e039bd628039bd5ec039bd5e8039bd5ce039bd526039bd510039bd50e039bd502039bd500039bd48e039bd40e039bd24e039bd20e039bd1ce039bd1c0039bce2a039bcdea039bcd66039bcd50039bcd4e039bcd42039bcd40039bcc4e039bca8e039bc568039bc2ce039bbdec039bbdea039bbdce039bbdaa039bbd96039bbd90039bbd8e039bbd82039bbd80039bbd68039bbd5c039bbd5a039bbd52039bbd50039bbd4e039bbd42039bbd40039bbd1c039bbd14039bbcd6039bbc8e039bbc4e039bbb8e039bbace039bba0e039bb9ce039bb9c0039bb562039bb560039bb522039bb44e039bb1cc039bad64039bad26039bad24039bad1e039bad10039bad0e039bad02039bad00039bace0039bac8e039bac0e039baa50039baa4e039baa42039baa40039baa10039baa0e039baa00039ba9ce039ba9cc039ba9c0039ba840039ba800039ba4e2039ba44e039ba290039ba28e039ba282039ba280039b9ad0039b9ace039b9ac2039b9ac0039b948e039b944e039b92ce039b920e039b91ce039b91c0039b8c0e039b8b8e039b8b4e039b8a4e039b8a0e039b89ce039b89c0039b838e039b828e039b7ace039b5a0e039b59ce039b59c0039b41c0039b39c0039b3840039b3800039ace2c039acdec039acda6039acd90039acd8e039acd82039acd80039acc8e039acb0e039ac5a8039ac34e039abdec039abdac039abda8039abd9c039abd9a039abd92039abd90039abd8e039abd82039abd80039abd18039abcda039abc8e039abb4e039ab5a2039ab5a0039ab564039ab526039ab524039ab51e039ab510039ab50e039ab502039ab500039ab4e0039ab48e039ab40e039ab250039ab24e039ab242039ab240039ab210039ab20e039ab200039ab1ce039ab1cc039ab1c0039ab040039ab000039aa4e4039aa48e039aa310039aa30e039aa302039aa300039a9b50039a9b4e039a9b42039a9b40039a948e039a940e039a938e039a934e039a924e039a920e039a91ce039a91c0039a830e039a7b4e039a6a0e039a69ce039a69c00399c5aa0399c38e0399bdaa0399bd9c0399bd940399bd580399bcdc0399bb8e0399b5a20399b5660399b5640399b55e0399b5500399b54e0399b5420399b5400399b4e20399b44e0399b2900399b28e0399b2820399b2800399ace40399ac8e0399ab100399ab0e0399ab020399ab0003999b9003999b8e03999b8203999b800399944e0399938e0399928e03998b0e03997b8e0399720e039971ce039971c00398bd960398bd5a0398bd1c0398b5680398b5600398b5220398b2d00398b2ce0398b2c20398b2c00398ad240398ab500398ab4e0398ab420398ab400398a3900398a38e0398a3820398a380039892ce03988b4e0398838e0397bdec0397bdce0397bdac0397bdaa0397bd9c0397bd960397bd900397bd8e0397bd820397bd800397bd5a0397bd1c0397bc8e0397bb8e0397ba0e0397b9ce0397b9c00397b5aa0397b5a40397b5a20397b5960397b5900397b58e0397b5820397b5800397b5680397b5640397b5600397b55c0397b55a0397b5520397b5500397b54e0397b5420397b5400397b5220397b51c0397b5140397b4d60397b48e0397b44e0397b3960397b3920397b3900397b38e0397b3820397b3800397b3540397b3160397b2d00397b2ce0397b2c20397b2c00397b2100397b20e0397b2000397b1ce0397b1cc0397b1c00397b0400397b0000397ad240397ad180397acda0397ac8e0397ab9a0397ab580397ab500397ab4e0397ab420397ab400397a4dc0397a39c0397a3980397a3900397a38e0397a3820397a38003979b9a0397948e0397944e0397938e039792ce0397920e039791ce039791c003978b4e0397838e0397738e0397734e0397724e0397720e039771ce039771c003976a8e039762ce039741c0039739c003973840039738000396b5620396b5600396b5220396b4560396b4520396b4500396b44e0396b4420396b4400396b4140396b3d60396b1cc0396ad640396ad260396ad240396ad1e0396ad100396ad0e0396ad020396ad000396ace00396ac960396ac920396ac900396ac8e0396ac820396ac800396ac5a0396ac1c0396ac180396ac100396ac0e0396ac020396ac000396abda0396aa500396aa4e0396aa420396aa400396aa100396aa0e0396aa000396a9ce0396a9cc0396a9c00396a8400396a8000396a4e20396a4940396a45c0396a4580396a4500396a44e0396a4420396a4400396a3dc0396a2900396a28e0396a2820396a28003969c9603969c5a03969c1c03969ad003969ace03969ac203969ac00396948e0396944e039692ce0396920e039691ce039691c003968c0e03968b8e03968b4e03968a4e03968a0e039689ce039689c00
def hk_5 : ℕ := 0x3baa49e03baa49003baa48e03baa48203baa48003ba9ca003ba948e03ba940e03ba925003ba924e03ba924203ba924003ba921003ba920e03ba920003ba91ce03ba91cc03ba91c003ba904003ba900003ba831003ba830e03ba830203ba830003ba7b5003ba7b4e03ba7b4203ba7b4003ba69cc03b9c5dc03b9c5a203b9c56403b9bddc03b9bdaa03b9bda203b9bd9403b9bd6403b9bd5803b9bcdc03b9bc9c03b9bc9403b9bc5803b9bbdc03b9bb9003b9bb8e03b9bb8203b9bb8003b9b55e03b9b4e203b9b4a203b9b45e03b9b45003b9b44e03b9b44203b9b44003b9ace403b9aca403b9ac9e03b9ac9003b9ac8e03b9ac8203b9ac8003b99ca203b9944e03b9929003b9928e03b9928203b9928003b98b1003b98b0e03b98b0203b98b0003b97b9003b97b8e03b97b8203b97b8003b971cc03b8bd9603b8bd5a03b8bd1c03b8bc9603b8bc5a03b8bc1c03b8b56003b8b52203b8b46003b8ad2403b8aca003b8a4a203b892d003b892ce03b892c203b892c003b88b5003b88b4e03b88b4203b88b4003b8839003b8838e03b8838203b8838003b7bdee03b7bdec03b7bde403b7bddc03b7bdd003b7bdce03b7bdc203b7bdc003b7bdac03b7bdaa03b7bda403b7bda203b7bd9c03b7bd9603b7bd9003b7bd8e03b7bd8203b7bd8003b7bd6403b7bd5a03b7bd1c03b7bc9c03b7bc9603b7bc9003b7bc8e03b7bc8203b7bc8003b7bc5a03b7bc1c03b7bb9c03b7bb9a03b7bb9203b7bb9003b7bb8e03b7bb8203b7bb8003b7bb5403b7bb1603b7ba1003b7ba0e03b7ba0003b7b9ce03b7b9cc03b7b9c003b7b84003b7b80003b7b5a203b7b56803b7b56403b7b56003b7b55203b7b55003b7b54e03b7b54203b7b54003b7b52203b7b51403b7b4d603b7b4a403b7b4a203b7b49603b7b49003b7b48e03b7b48203b7b48003b7b46003b7b45c03b7b45a03b7b45203b7b45003b7b44e03b7b44203b7b44003b7b41c03b7b41403b7b3d603b7b2d003b7b2ce03b7b2c203b7b2c003b7b21003b7b20e03b7b20003b7b1ce03b7b1cc03b7b1c003b7b04003b7b00003b7ad2403b7ad1803b7acda03b7aca403b7aca003b7ac9c03b7ac9a03b7ac9203b7ac9003b7ac8e03b7ac8203b7ac8003b7ac1803b7abda03b7ab5003b7ab4e03b7ab4203b7ab4003b7a4dc03b7a4a203b7a49c03b7a49403b7a45803b7a3dc03b7a39003b7a38e03b7a38203b7a38003b79c9603b79c5a03b79c1c03b7948e03b7944e03b7939603b7939203b7939003b7938e03b7938203b7938003b7935403b7931603b792d003b792ce03b792c203b792c003b7921003b7920e03b7920003b791ce03b791cc03b791c003b7904003b7900003b78b9a03b78b5803b78b5003b78b4e03b78b4203b78b4003b7839c03b7839803b7839003b7838e03b7838203b7838003b77b9a03b7725003b7724e03b7724203b7724003b7721003b7720e03b7720003b771ce03b771cc03b771c003b7704003b7700003b76a9003b76a8e03b76a8203b76a8003b762d003b762ce03b762c203b762c003b7420003b741c003b7404003b7400003b739c003b7398003b7384003b7380003b7080003b7000003b6b46203b6b46003b6b1cc03b6ad1e03b6ace003b6aca203b6aca003b6ac1e03b6ac1003b6ac0e03b6ac0203b6ac0003b6a9cc03b6a4e203b6a4a203b6a45e03b6a45003b6a44e03b6a44203b6a44003b69c6003b6945603b6945203b6945003b6944e03b6944203b6944003b6941403b693d603b691cc03b68c5a03b68c1c03b68c1803b68c1003b68c0e03b68c0203b68c0003b68bda03b68a5003b68a4e03b68a4203b68a4003b68a1003b68a0e03b68a0003b689ce03b689cc03b689c003b6884003b6880003b683dc03b6829003b6828e03b6828203b6828003b67ad003b67ace03b67ac203b67ac003b671cc03b659cc03b6398003b5aca403b5a4e403b5a4a403b5a49e03b5a49003b5a48e03b5a48203b5a48003b59ca003b5949603b5949203b5949003b5948e03b5948203b5948003b5945a03b5941c03b5941803b5941003b5940e03b5940203b5940003b593da03b5925003b5924e03b5924203b5924003b5921003b5920e03b5920003b591ce03b591cc03b591c003b5904003b5900003b5831003b5830e03b5830203b5830003b57b5003b57b4e03b57b4203b57b4003b569cc03b49ca203b4949403b4945c03b4945803b4945003b4944e03b4944203b4944003b493dc03b4929003b4928e03b4928203b4928003b48b1003b48b0e03b48b0203b48b0003b47b9003b47b8e03b47b8203b47b8003b471cc03b3949603b3945a03b3941c03b392d003b392ce03b392c203b392c003b38b5003b38b4e03b38b4203b38b4003b3839003b3838e03b3838203b3838003b2948e03b2944e03b292ce03b2920e03b291ce03b291c003b28c0e03b28b8e03b28b4e03b28a4e03b28a0e03b289ce03b289c003b2838e03b2828e03b27ace03b271cc03b25a1003b25a0e03b25a0003b259ce03b259cc03b259c003b2584003b2580003b2420003b241c003b2404003b2400003b239c003b2398003b2384003b2380003b2080003b2000003b1830e03b17b4e03b16a1003b16a0e03b16a0003b169ce03b169cc03b169c003b1684003b1680003b07b8e03b0721003b0720e03b0720003b071ce03b071cc03b071c003b0704003b0700003ae71cc03ae69cc03ae49cc03ae398003ad51cc03ac59cc03a8420003a841c003a8404003a8400003a839c003a8398003a8384003a8380003a8080003a8000003a739c003a7398003a7384003a7380003a7314003a7304003a7300003a7080003a7000003a1000003a00000039cdece039cde8e039cddce0
def hk_6 : ℕ := 0x3bdb9cc03bdb9c003bdb84003bdb80003bdb56003bdb52203bdb4a203bdb46003bdb45203bdb45003bdb44e03bdb44203bdb44003bdb41403bdb3d603bdb1cc03bdad2403bdaca403bdaca003bdac9203bdac9003bdac8e03bdac8203bdac8003bdac1803bdabda03bda4a203bda49403bda45803bda3dc03bd9c9603bd9c5a03bd9c1c03bd949603bd949003bd948e03bd948203bd948003bd945c03bd945a03bd945203bd945003bd944e03bd944203bd944003bd941c03bd941403bd93d603bd92d003bd92ce03bd92c203bd92c003bd921003bd920e03bd920003bd91ce03bd91cc03bd91c003bd904003bd900003bd8c1803bd8bda03bd8b5003bd8b4e03bd8b4203bd8b4003bd83dc03bd839003bd838e03bd838203bd838003bd71cc03bd420003bd41c003bd404003bd400003bd39c003bd398003bd384003bd380003bd080003bd000003bce6ec03bce6ea03bce6ce03bce6ac03bce5ec03bce5ce03bce5ac03bce5aa03bce59c03bce59603bce59003bce58e03bce58203bce58003bce55a03bce51c03bce48e03bce38e03bce20e03bce1ce03bce1c003bcdeee03bcdeae03bcdea803bcde9203bcde8e03bcde8203bcde8003bcde6a03bcde5403bcde1603bcddee03bcddec03bcddea03bcdddc03bcddd603bcddd003bcddce03bcddc203bcddc003bcdda203bcdd6803bcdd6403bcdd6003bcdd5203bcdd5003bcdd4e03bcdd4203bcdd4003bcdd2203bcdd1403bcdcd603bcdc8e03bcdc4e03bcdad003bcdace03bcdac203bcdac003bcda0e03bcda0003bcd9ce03bcd9cc03bcd9c003bcd84003bcd80003bcd66c03bcd65803bcd61a03bcd5ec03bcd5da03bcd5a803bcd5a403bcd5a003bcd59203bcd59003bcd58e03bcd58203bcd58003bcd52403bcd51803bcd4da03bcd48e03bcd35003bcd34e03bcd34203bcd34003bcce1c03bccddc03bccdaa03bccda203bccd9403bccd6403bccd5803bcccdc03bccb9003bccb8e03bccb8203bccb8003bcc59603bcc55a03bcc51c03bcbdee03bcbdec03bcbddc03bcbdd003bcbdce03bcbdc203bcbdc003bcbdac03bcbdaa03bcbda403bcbda203bcbd9c03bcbd9603bcbd9003bcbd8e03bcbd8203bcbd8003bcbd6403bcbd5a03bcbd1c03bcbc8e03bcbb9c03bcbb9a03bcbb9203bcbb9003bcbb8e03bcbb8203bcbb8003bcbb5403bcbb1603bcba1003bcba0e03bcba0003bcb9ce03bcb9cc03bcb9c003bcb84003bcb80003bcb5a203bcb56803bcb56403bcb56003bcb55203bcb55003bcb54e03bcb54203bcb54003bcb52203bcb51403bcb4d603bcb49603bcb49003bcb48e03bcb48203bcb48003bcb45c03bcb45a03bcb45203bcb45003bcb44e03bcb44203bcb44003bcb41c03bcb41403bcb3d603bcb2d003bcb2ce03bcb2c203bcb2c003bcb21003bcb20e03bcb20003bcb1ce03bcb1cc03bcb1c003bcb04003bcb00003bcad2403bcad1803bcacda03bcac9c03bcac9a03bcac9203bcac9003bcac8e03bcac8203bcac8003bcac1803bcabda03bcab5003bcab4e03bcab4203bcab4003bca4dc03bca49c03bca49403bca45803bca3dc03bca39003bca38e03bca38203bca38003bc9c9603bc9c5a03bc9c1c03bc948e03bc944e03bc938e03bc92ce03bc920e03bc91ce03bc91c003bc8b4e03bc838e03bc725003bc724e03bc724203bc724003bc721003bc720e03bc720003bc71ce03bc71cc03bc71c003bc704003bc700003bc6a9003bc6a8e03bc6a8203bc6a8003bc62d003bc62ce03bc62c203bc62c003bc420003bc41c003bc404003bc400003bc39c003bc398003bc384003bc380003bc080003bc000003bbddee03bbdde203bbd9cc03bbd66e03bbd65e03bbd62003bbd5ee03bbd5e803bbd5e403bbd5e003bbd5d203bbd5d003bbd5ce03bbd5c203bbd5c003bbd51e03bbd4e003bbd41003bbd40e03bbd40203bbd40003bbd1cc03bbce2203bbcdea03bbcde203bbcdd403bbcd5e03bbcce203bbcc5003bbcc4e03bbcc4203bbcc4003bbc5d603bbc56003bbc52203bbbdee03bbbdec03bbbdea03bbbde403bbbde203bbbddc03bbbdd603bbbdd003bbbdce03bbbdc203bbbdc003bbbda203bbbd6803bbbd6403bbbd6003bbbd5203bbbd5003bbbd4e03bbbd4203bbbd4003bbbd2203bbbd1403bbbcd603bbbc9603bbbc9003bbbc8e03bbbc8203bbbc8003bbbc5c03bbbc5a03bbbc5203bbbc5003bbbc4e03bbbc4203bbbc4003bbbc1c03bbbc1403bbbbd603bbbad003bbbace03bbbac203bbbac003bbba1003bbba0e03bbba0003bbb9ce03bbb9cc03bbb9c003bbb84003bbb80003bbb46203bbb46003bbb1cc03bbad1e03bbace003bbaca203bbaca003bbac1e03bbac1003bbac0e03bbac0203bbac0003bba9cc03bba4e203bba4a203bba45e03bba45003bba44e03bba44203bba44003bb9c6003bb944e03bb91cc03bb8c0e03bb8a5003bb8a4e03bb8a4203bb8a4003bb8a1003bb8a0e03bb8a0003bb89ce03bb89cc03bb89c003bb884003bb880003bb829003bb828e03bb828203bb828003bb7ad003bb7ace03bb7ac203bb7ac003bb71cc03bb59cc03bb398003bace2403bacdec03bacde403bacdd803bacd9e03bacce403bacc9003bacc8e03bacc8203bacc8003bac5da03bac5a003bac52403babdec03babde403babdda03babda803babda403babda003babd9203babd9003babd8e03babd8203babd8003babd2403babd1803babcda03babc9c03babc9a03babc9203babc9003babc8e03babc8203babc8003babc1803babbda03babb5003babb4e03babb4203babb4003bab51e03bab4e003bab4a203bab4a003bab41e03bab41003bab40e03bab40203bab40003bab1cc03baaca403baa4e403baa4a40
def hk_7 : ℕ := 0x358bded4358bded0358bdecd358bde92358bddcd358bdad0358bda92358bda4b358bda2d358bda0e358bd64d358bd24e358b5a30358b5650358b5251358ad252357bdef6357bdeed357bded6357bded4357bded2357bded0357bdece357bdecd357bdec9357bde92357bde8c357bde6d357bddcd357bddac357bdad5357bdad4357bdad2357bdad1357bdad0357bdacb357bdac9357bdab2357bdaad357bda93357bda92357bda8f357bda8e357bda8c357bda70357bda6d357bda4e357bda4d357bda4b357bda49357bda2d357bda0e357bda0c357bd9ed357bd9c9357bd9ab357bd9aa357bd98b357bd64d357bd5ad357bd5ac357bd272357bd24e357bd24c357bd1cd357bd1cc357bce4d357bcdcd357bb9a9357bb5aa357bb58b357b5ab0357b5a91357b5a8f357b5a70357b5a51357b5a50357b5a30357b5a29357b5a0f357b5a0b357b5a0a357b59eb357b5692357b5652357b5650357b5649357b560d357b560c357b55ed357b5272357b5252357b5251357b524f357b524b357b524a357b522d357b522c357b520e357b51ee357b4e50357b4e4b357b4e2d357b4e0e357b4969357b45a9357b41c9357b41aa357b418b357b3dab357ad252357ad24d357ad24c357ace4d357ac9a9357ac1ac357abdad357a524e357a4e52357a4e4e357a49c9357a49aa357a498b357a45ac357a41cc357a3dcd3579c9ab3579c5ad3579c1cd356b5610356b560f356b5230356b522f356b4e30356b4609356b420a356b41eb356ad250356ad24f356ace50356aca09356ac20c356ac1ed356a5251356a4e51356a4a29356a4a0a356a49eb356a460c356a45ed356a41ee3569ca0b3569c60d3569c20e355a5252355a4e52355a4a49355a4a0c355a49ed3559ca0d354a4a4a354a4a2c354a49ee3549ca4b3549ca2d3549ca0e339bddce339bda2e339bd64e339b5a31339b5651339ad652338bdeee338bded5338bded1338bdece338bdeb2338bddce338bdad1338bdab2338bda2e338bd64e338b5a31338b5651338ad652337bdeee337bded5337bded1337bdece337bdeca337bdeb2337bdeac337bde6e337bddce337bddcc337bdad5337bdad1337bdaca337bdab3337bdab2337bdaaf337bdaae337bdaac337bda71337bda6e337bda4e337bda4a337bda2e337bda2c337bd9ee337bd9cb337bd9ca337bd672337bd64e337bd64c337bd5cd337bd5cc337bd1ce337bce4e337bcdce337bb9c9337bb9aa337bb98b337b5ab1337b5aaf337b5a71337b5a51337b5a31337b5a2f337b5a2b337b5a2a337b56b2337b5672337b5652337b5651337b564f337b564b337b564a337b562d337b562c337b560e337b55ee337b522e337b4e51337b4e2e337b496a337b45c9337b45aa337b458b337b41ca337b3dcb337ad652337ad64d337ad64c337ad24e337ace52337ace4e337ac9c9337ac9aa337ac98b337ac5ac337ac1cc337abdcd337a49ca337a45cc337a3dce3379c9cb3379c5cd3379c1ce336b5630336b562f336b5231336b4e31336b4629336b460a336b45eb336ad650336ad64f336ad251336ace51336aca29336aca0a336ac9eb336ac60c336ac5ed336ac1ee336a4a2a336a462c336a45ee3369ca2b3369c62d3369c60e335ad252335ace52335aca49335aca0c335ac9ed335a4a4a335a4a2c335a49ee3359ca4b3359ca2d3359ca0e3349ca2e317bdecb317bdead317bde8e317bddcd317bdacb317bdab4317bdab0317bdaad317bda91317bda8e317bda4b317bda2d317bda0e317bd9cb317bd692317bd64d317bd5cd317bd24e317bd1ce317bb9ab317b5ab0317b5a91317b5a30317b5a2b317b5692317b5650317b564b317b562d317b560e317b5251317b522e317b496b317b45ab317b41cb317ad64d317ad252317ad24e317ac9ab317ac5ad317ac1cd317a49cb317a45cd317a41ce316b5630316b5231316b460b316ad650316ad251316aca0b316ac60d316ac20e316a4a2b316a462d316a460e315ad252315aca0d315a4a4b315a4a2d315a4a0e314a4a2e3bde72e03bde72c03bde71c03bde70e03bde70203bde70003bde6ee03bde6ea03bde6e403bde6e203bde6d603bde6ce03bde6c203bde6c003bde6ac03bde6a403bde69a03bde65c03bde5ee03bde5ec03bde5e403bde5dc03bde5d003bde5ce03bde5c203bde5c003bde5aa03bde5a403bde5a203bde59603bde59003bde58e03bde58203bde58003bde56403bde55a03bde51c03bde49c03bde49603bde49003bde48e03bde48203bde48003bde45a03bde41c03bde39203bde39003bde38e03bde38203bde38003bde35403bde31603bde20e03bde20003bde1ce03bde1cc03bde1c003bde04003bde00003bddeae03bddea003bdde6203bdddee03bdddea03bddde403bddde203bdddd603bdddd003bdddce03bdddc203bdddc003bddd6003bddd2203bddca203bddc6003bddc5203bddc5003bddc4e03bddc4203bddc4003bddc1403bddbd603bdd9cc03bdd66403bdd5ec03bdd5e403bdd5da03bdd5a003bdd52403bdd4a403bdd4a003bdd49203bdd49003bdd48e03bdd48203bdd48003bdd41803bdd3da03bdcddc03bdcda203bdcd6403bdcca203bdcc9403bdcc5803bdcbdc03bdc49603bdc45a03bdc41c03bdbdee03bdbdec03bdbde403bdbddc03bdbdd003bdbdce03bdbdc203bdbdc003bdbdaa03bdbda403bdbda203bdbd9603bdbd9003bdbd8e03bdbd8203bdbd8003bdbd6403bdbd5a03bdbd1c03bdbca403bdbca203bdbc9c03bdbc9603bdbc9003bdbc8e03bdbc8203bdbc8003bdbc5a03bdbc1c03bdbb9203bdbb9003bdbb8e03bdbb8203bdbb8003bdbb5403bdbb1603bdba1003bdba0e03bdba0003bdb9ce0
def hk_8 : ℕ := 0x396b5251396b5231396b522f396b522b396b522a396b4e30396b4e2b396b4569396b416a396b3d6b396ad692396ad652396ad650396ad649396ad60d396ad60c396ad5ed396ad272396ad252396ad251396ad24f396ad24b396ad24a396ad22d396ad22c396ad20e396ad1ee396ace50396ace4b396ace2d396ace0e396ac969396ac5a9396ac1c9396ac1aa396ac18b396abdab396a522e396a4e51396a4e2e396a496a396a45c9396a45aa396a458b396a41ca396a3dcb3969c96b3969c5ab3969c1cb395ad252395ad24d395ad24c395ace4d395ac9a9395ac1ac395abdad395a524e395a4e52395a4e4e395a49c9395a49aa395a498b395a45ac395a41cc395a3dcd3959c9ab3959c5ad3959c1cd394a49ca394a45cc394a3dce3949c9cb3949c5cd3949c1ce37bd6af737bd66f737bd5ef737bd5ef537bd5ef437bd5eeb37bd5ee937bd5eb037bd5e9137bd5e8f37bd5e7037bcdef537bcdeea37bcdeb137bcdeaf37bcde7137bc5eeb37bc5eb037bc5e9137bbdef737bbdef637bbdef537bbdeee37bbdeeb37bbded137bbdeb537bbdeb437bbdeb237bbdeb137bbdeb037bbdeab37bbdea937bbde9137bbde8a37bbde6b37bbdd6b37bbdd6a37bbd6b037bbd69137bbd68f37bbd67037bbd62937bbd60b37bbd60a37bbd5eb37bbd27137bbd22b37bbd22a37bbce2b37bad61037bad60f37bad23037bad22f37bace3037ba523137ba4e3137ad5ef637ad5eed37ad5ed037ad5e9237ace2f737acdef737acdef637acdef337acdeee37acdeec37acded137acdecf37acdeb237acde7237ac5ef437ac5eed37ac5ed037ac5e9237abdef737abdef637abdef437abdeee37abdeed37abdee937abded537abded437abded237abded137abded037abdecb37abdec937abdeb237abdead37abde9337abde9237abde8f37abde8e37abde8c37abde7037abde6d37abddc937abddab37abddaa37abdd8b37abdab037abda9137abda8f37abda7037abda2937abda0b37abda0a37abd9eb37abd69237abd64937abd60d37abd60c37abd5ed37abd27237abd24b37abd24a37abd22d37abd22c37abd20e37abd1ee37abce4b37abce2d37abce0e37ab561037ab560f37ab523037ab522f37ab4e3037aad25037aad24f37aace5037aa525137aa4e51379c5ef5379c5eee379c5ed1379c5eb2379bdef5379bdeee379bdeea379bded5379bded1379bdeca379bdeb3379bdeb2379bdeaf379bdeae379bdeac379bde71379bde6e379bddcb379bddca379bdab1379bdaaf379bda71379bda2b379bda2a379bd6b2379bd672379bd64b379bd64a379bd62d379bd62c379bd60e379bd5ee379bd22e379bce2e379b5630379b562f379b5231379b4e31379ad650379ad64f379ad251379ace51378bdeeb378bdecb378bdeb4378bdeb0378bdead378bde91378bde8e378bddcb378bdab0378bda91378bda2b378bd692378bd64b378bd62d378bd60e378bd22e378b5630378b5231378ad650378ad251377bdef6377bdef5377bdeee377bdeeb377bded6377bded5377bded2377bded1377bdece377bdecb377bdeb4377bdeb2377bdeb0377bdeae377bdead377bdea9377bde91377bde8e377bde8a377bde6b377bddce377bddcd377bddcb377bddc9377bddaa377bdd8b377bdad1377bdab5377bdab4377bdab2377bdab1377bdab0377bdaab377bdaa9377bda91377bda8a377bda6b377bda4b377bda2e377bda2d377bda2b377bda29377bda0e377bda0a377bd9eb377bd96b377bd96a377bd6b2377bd6ad377bd693377bd692377bd68f377bd68e377bd68c377bd670377bd66d377bd64e377bd64d377bd64b377bd649377bd62d377bd60e377bd60c377bd5ed377bd5c9377bd5ab377bd5aa377bd58b377bd271377bd26e377bd24e377bd24a377bd22e377bd22c377bd1ee377bd1cb377bd1ca377bce4b377bce2d377bce0e377bcdcb377bb969377bb56a377bb16b377b5a31377b5a30377b56b0377b5691377b568f377b5670377b5651377b5650377b5630377b5629377b560f377b560b377b560a377b55eb377b5271377b5251377b5231377b522f377b522b377b522a377b4e30377b4e2b377b4569377b416a377b3d6b377ad692377ad652377ad650377ad649377ad60d377ad60c377ad5ed377ad272377ad252377ad251377ad24f377ad24b377ad24a377ad22d377ad22c377ad20e377ad1ee377ace50377ace4b377ace2d377ace0e377ac969377ac5a9377ac1c9377ac1aa377ac18b377abdab377a522e377a4e51377a4e2e377a496a377a45c9377a45aa377a458b377a41ca377a3dcb3779c96b3779c5ab3779c1cb376ad610376ad60f376ad230376ad22f376ace30376ac609376ac20a376ac1eb376a5231376a4e31376a4629376a460a376a45eb3769c60b375ad250375ad24f375ace50375aca09375ac20c375ac1ed375a5251375a4e51375a4a29375a4a0a375a49eb375a460c375a45ed375a41ee3759ca0b3759c60d3759c20e374a4a2a374a462c374a45ee3749ca2b3749c62d3749c60e35acded235abded635abded235abdecd35abddad35abddac35abdad035abda9235abda4935abda0d35abda0c35abd9ed35abd24d35abd24c35abce4d35ab5a1035ab5a0f35ab525035ab524f35ab4e5035aa525235aa4e52359c5ef6359c5ed2359bdef6359bdeec359bded6359bded3359bded2359bdecf359bdece359bdecc359bde72359bddcd359bddcc359bdad1359bdacf359bdab2359bda72359bda4b359bda4a359bda2d359bda2c359bda0e359bd9ee359bd64d359bd64c359bd24e359bce4e359b5a30359b5a2f359b5650359b564f359b5251359b4e51359ad252359ace52358bdeed
def hk_9 : ℕ := 0x39cdead539cdead439cdea9339cde6d539cde6b339cde2b439cdded639cdded539cddeb439cddab539cddab439cddaab39cddaa939cdda8a39cdda6b39cdd6ad39cdd69339cdd68e39cdd68c39cdd66d39cdd26e39cd6ad639cd66d639cd66d339cd62d439cd5ed639cd5ed439cd5ad539cd5ad439cd5acb39cd5ac939cd5aad39cd5a9339cd5a8e39cd5a8c39cd5a6d39cce2d539ccded539ccdad539ccdaca39ccdab339ccdaae39ccdaac39ccda6e39cc5acb39cc5ab439cc5aad39cc5a8e39cbded639cbded539cbdad639cbdad539cbdace39cbdacb39cbdab439cbdaae39cbdaad39cbdaa939cbda8e39cbda8a39cbda6b39cbd68c39cbd66d39cbd26e39cb5ad139cb5ab539cb5ab439cb5ab239cb5ab139cb5ab039cb5aab39cb5aa939cb5a9139cb5a8a39cb5a6b39cb596b39cb596a39cb56b239cb56ad39cb569339cb569239cb568f39cb568e39cb568c39cb567039cb566d39cb55c939cb55ab39cb55aa39cb558b39cb527139cb526e39cb51cb39cb51ca39cb4dcb39cad5ad39cad5ac39cad27239cad1cd39cad1cc39cacdcd39ca51ce39ca4dce39bdeaf539bdeaf439bde6f539bddef639bddef539bddeb539bddeb439bddeab39bddea939bdde8a39bdde6b39bdd6b039bdd69139bdd68f39bdd67039bdd27139bd6af639bd66f639bd66f339bd62f439bd5ef639bd5ef439bd5ed539bd5ed439bd5ecb39bd5ec939bd5ead39bd5e9339bd5e8e39bd5e8c39bd5e6d39bd5ab039bd5a9139bd5a8f39bd5a7039bd569239bd527239bce2f539bcdef539bcded539bcdeca39bcdeb339bcdeae39bcdeac39bcde6e39bcdab139bcdaaf39bcda7139bcd6b239bcd67239bc5ecb39bc5eb439bc5ead39bc5e8e39bc5ab039bc5a9139bc569239bbdef639bbdef539bbded639bbded539bbdece39bbdecb39bbdeb439bbdeae39bbdead39bbdea939bbde8e39bbde8a39bbde6b39bbdad139bbdab539bbdab439bbdab239bbdab139bbdab039bbdaab39bbdaa939bbda9139bbda8a39bbda6b39bbd96b39bbd96a39bbd6b239bbd6ad39bbd69339bbd69239bbd68f39bbd68e39bbd68c39bbd67039bbd66d39bbd5c939bbd5ab39bbd5aa39bbd58b39bbd27139bbd26e39bbd1cb39bbd1ca39bbcdcb39bb56b039bb569139bb568f39bb567039bb562939bb560b39bb560a39bb55eb39bb527139bb522b39bb522a39bb4e2b39bad69239bad64939bad60d39bad60c39bad5ed39bad27239bad24b39bad24a39bad22d39bad22c39bad20e39bad1ee39bace4b39bace2d39bace0e39ba522e39ba4e2e39ad5ed639ad5ecd39ad5ad039ad5a9239ace2f639acdef639acded639acded339acdece39acdecc39acdad139acdacf39acdab239acda7239ac5ed439ac5ecd39ac5ad039ac5a9239abdef639abded639abded439abdece39abdecd39abdec939abde8c39abde6d39abdad539abdad439abdad239abdad139abdad039abdacb39abdac939abdab239abdaad39abda9339abda9239abda8f39abda8e39abda8c39abda7039abda6d39abd9c939abd9ab39abd9aa39abd98b39abd5ad39abd5ac39abd27239abd1cd39abd1cc39abcdcd39ab5ab039ab5a9139ab5a8f39ab5a7039ab5a2939ab5a0b39ab5a0a39ab59eb39ab569239ab564939ab560d39ab560c39ab55ed39ab527239ab524b39ab524a39ab522d39ab522c39ab520e39ab51ee39ab4e4b39ab4e2d39ab4e0e39aad24d39aad24c39aace4d39aa524e39aa4e4e399c5ed5399c5ece399c5ad1399c5ab2399bded5399bdece399bdeca399bdeac399bde6e399bdad5399bdad1399bdaca399bdab3399bdab2399bdaaf399bdaae399bdaac399bda71399bda6e399bd9cb399bd9ca399bd672399bd5cd399bd5cc399bd1ce399bcdce399b5ab1399b5aaf399b5a71399b5a2b399b5a2a399b56b2399b5672399b564b399b564a399b562d399b562c399b560e399b55ee399b522e399b4e2e399ad64d399ad64c399ad24e399ace4e398bdecb398bdead398bde8e398bdacb398bdab4398bdab0398bdaad398bda91398bda8e398bd9cb398bd692398bd5cd398bd1ce398b5ab0398b5a91398b5a2b398b5692398b564b398b562d398b560e398b522e398ad64d398ad24e397bdef6397bded6397bded5397bdece397bdecb397bdead397bde8e397bdad6397bdad5397bdad2397bdad1397bdace397bdacb397bdab4397bdab2397bdab0397bdaae397bdaad397bdaa9397bda91397bda8e397bda8a397bda6b397bd9ce397bd9cd397bd9cb397bd9c9397bd9aa397bd98b397bd692397bd68c397bd66d397bd5cd397bd5ac397bd26e397bd1ce397bd1cc397bcdcd397b5ad1397b5ab5397b5ab4397b5ab2397b5ab1397b5ab0397b5aab397b5aa9397b5a91397b5a8a397b5a6b397b5a4b397b5a2e397b5a2d397b5a2b397b5a29397b5a0e397b5a0a397b59eb397b596b397b596a397b56b2397b56ad397b5693397b5692397b568f397b568e397b568c397b5670397b566d397b564e397b564d397b564b397b5649397b562d397b560e397b560c397b55ed397b55c9397b55ab397b55aa397b558b397b5271397b526e397b524e397b524a397b522e397b522c397b51ee397b51cb397b51ca397b4e4b397b4e2d397b4e0e397b4dcb397b3969397b356a397b316b397ad64d397ad5ad397ad5ac397ad272397ad24e397ad24c397ad1cd397ad1cc397ace4d397acdcd397ab9a9397ab5aa397ab58b397a51ce397a4e4e397a4dce397a39c9397a39aa397a398b3979b9ab396b5a31396b5a30396b56b0396b5691396b568f396b5670396b5651396b5650396b5630396b5629396b560f396b560b396b560a396b55eb396b5271
def hk_10 : ℕ := 0x3bacdef63bacdef23bacdeec3bacded33bacded23bacdecf3bacde723bacde4e3bacde4c3bacda513bacda4f3bacd6523bacce523bac5eed3bac5ed43bac5ed03bac5e923bac5e4d3bac5a503bac52523babdef63babdef23babdeed3babded63babded43babded23babded03babdece3babdecd3babdec93babde923babde8c3babde6d3babde4e3babde4d3babde493babde0c3babdded3babddcd3babddac3babdad13babdad03babdab23babda933babda923babda8f3babda703babda523babda513babda503babda4b3babda493babda2d3babda0f3babda0e3babda0c3babd9ed3babd6523babd64d3babd2723babd2523babd24f3babd24e3babd24c3babce503babce4d3babc9c93babc9ab3babc9aa3babc98b3babc5ad3babc5ac3babc1cd3babc1cc3babbdcd3bab5a303bab5a0f3bab56503bab52513bab524f3bab4e503bab4a293bab4a0b3bab4a0a3bab49eb3bab460d3bab460c3bab45ed3bab420e3bab41ee3baad2523baaca493baaca0d3baaca0c3baac9ed3baa4e523baa4a4b3baa4a4a3baa4a2d3baa4a2c3baa4a0e3baa49ee3ba9ca4b3ba9ca2d3ba9ca0e3b9c5eee3b9c5ed53b9c5ed13b9c5eb23b9c5e4e3b9c5a513b9c56523b9bdeee3b9bded53b9bded13b9bdece3b9bdeca3b9bdeb23b9bdeac3b9bde6e3b9bde4e3b9bde4a3b9bde2c3b9bddee3b9bddce3b9bddcc3b9bdad13b9bdab33b9bdab23b9bdaaf3b9bda713b9bda513b9bda4a3b9bda2f3b9bda2e3b9bda2c3b9bd9ee3b9bd6723b9bd6523b9bd64f3b9bd64e3b9bd64c3b9bce513b9bce4e3b9bc9cb3b9bc9ca3b9bc5cd3b9bc5cc3b9bc1ce3b9bbdce3b9b5a313b9b5a2f3b9b56513b9b564f3b9b4e513b9b4a2b3b9b4a2a3b9b462d3b9b462c3b9b460e3b9b45ee3b9ad6523b9ace523b9aca4b3b9aca4a3b9aca2d3b9aca2c3b9aca0e3b9ac9ee3b9a4a2e3b99ca2e3b8bdecb3b8bdead3b8bde8e3b8bde4b3b8bde2d3b8bde0e3b8bddcd3b8bdab43b8bdab03b8bda913b8bda4b3b8bda303b8bda2d3b8bda0e3b8bd6923b8bd6503b8bd64d3b8bd2513b8bd24e3b8bc9cb3b8bc5cd3b8bc1ce3b8b5a303b8b56503b8b52513b8b4a2b3b8b462d3b8b460e3b8ad2523b8aca4b3b8aca2d3b8aca0e3b8a4a2e3b7bdef63b7bdef23b7bdeee3b7bded63b7bded53b7bded23b7bded13b7bdece3b7bdecb3b7bdeb23b7bdead3b7bde8e3b7bde4e3b7bde4b3b7bde2d3b7bde0e3b7bddce3b7bddcd3b7bddc93b7bddaa3b7bdd8b3b7bdad53b7bdad23b7bdad13b7bdacb3b7bdab43b7bdab23b7bdab03b7bdaae3b7bdaad3b7bdaa93b7bda913b7bda8e3b7bda8a3b7bda6b3b7bda523b7bda513b7bda4e3b7bda4b3b7bda303b7bda2e3b7bda2d3b7bda293b7bda0e3b7bda0a3b7bd9eb3b7bd9cb3b7bd9c93b7bd9aa3b7bd98b3b7bd6923b7bd68c3b7bd66d3b7bd6523b7bd6503b7bd64e3b7bd64d3b7bd6493b7bd60c3b7bd5ed3b7bd5cd3b7bd5ac3b7bd26e3b7bd2513b7bd24e3b7bd24a3b7bd22c3b7bd1ee3b7bd1ce3b7bd1cc3b7bce4b3b7bce2d3b7bce0e3b7bcdcd3b7bc9ce3b7bc9cd3b7bc9cb3b7bc9c93b7bc9aa3b7bc98b3b7bc5cd3b7bc5ac3b7bc1ce3b7bc1cc3b7bbdcd3b7bb9c93b7bb9ab3b7bb9aa3b7bb98b3b7b5ab13b7b5ab03b7b5a913b7b5a513b7b5a313b7b5a303b7b5a2b3b7b5a293b7b5a0a3b7b59eb3b7b56b23b7b56933b7b56923b7b568f3b7b56703b7b56523b7b56513b7b56503b7b564b3b7b56493b7b562d3b7b560f3b7b560e3b7b560c3b7b55ed3b7b52713b7b52513b7b524a3b7b522f3b7b522e3b7b522c3b7b51ee3b7b4e4b3b7b4e303b7b4e2d3b7b4e0e3b7b4a4b3b7b4a2e3b7b4a2d3b7b4a2b3b7b4a293b7b4a0e3b7b4a0a3b7b49eb3b7b496b3b7b496a3b7b462d3b7b460e3b7b460c3b7b45ed3b7b45c93b7b45ab3b7b45aa3b7b458b3b7b41ee3b7b41cb3b7b41ca3b7b3dcb3b7ad6523b7ad64d3b7ad2723b7ad2523b7ad24f3b7ad24e3b7ad24c3b7ace503b7ace4d3b7aca4e3b7aca4d3b7aca4b3b7aca493b7aca2d3b7aca0e3b7aca0c3b7ac9ed3b7ac9c93b7ac9ab3b7ac9aa3b7ac98b3b7ac5ad3b7ac5ac3b7ac1cd3b7ac1cc3b7abdcd3b7a4e513b7a4e4e3b7a4a4e3b7a4a4a3b7a4a2e3b7a4a2c3b7a49ee3b7a49cb3b7a49ca3b7a45cd3b7a45cc3b7a41ce3b7a3dce3b79ca4b3b79ca2d3b79ca0e3b79c9cb3b79c5cd3b79c1ce3b7939693b79356a3b79316b3b78b9a93b78b5aa3b78b58b3b7839c93b7839aa3b78398b3b77b9ab3b6b56303b6b560f3b6b52313b6b522f3b6b4e303b6b4a313b6b4a303b6b46303b6b46293b6b460f3b6b460b3b6b460a3b6b45eb3b6ad6503b6ad2513b6ad24f3b6ace503b6aca513b6aca503b6aca303b6aca293b6aca0f3b6aca0b3b6aca0a3b6ac9eb3b6ac60d3b6ac60c3b6ac5ed3b6ac20e3b6ac1ee3b6a4e513b6a4a513b6a4a313b6a4a2f3b6a4a2b3b6a4a2a3b6a462d3b6a462c3b6a460e3b6a45ee3b69ca303b69ca2b3b69c62d3b69c60e3b6945693b69416a3b693d6b3b68c5a93b68c1c93b68c1aa3b68c18b3b68bdab3b6841ca3b683dcb3b5ad2523b5aca523b5aca503b5aca493b5aca0d3b5aca0c3b5ac9ed3b5a4e523b5a4a523b5a4a513b5a4a4f3b5a4a4b3b5a4a4a3b5a4a2d3b5a4a2c3b5a4a0e3b5a49ee3b59ca503b59ca4b3b59ca2d3b59ca0e3b5949693b5945a93b5941c93b5941aa3b59418b3b593dab3b58c1ac3b58bdad3b5841cc3b583dcd3b4a4a2e3b49ca513b49ca2e3b49496a3b4945c93b4945aa3b49458b3b4941ca3b493dcb3b48c5ac3b48c1cc3b48bdcd3b483dce3b39496b3b3945ab3b3941cb3b38c5ad3b38c1cd3b3841ce39cdeeb539cdeeb4
def hk_11 : ℕ := 0x3bce55cd3bce55ac3bce526e3bce51ce3bce51cc3bce4dcd3bcdeef73bcdeef53bcdeeeb3bcdeeb13bcdeeb03bcdee913bcdeaf73bcdeaf63bcdeaf43bcdeaee3bcdeaed3bcdeae93bcdead13bcdead03bcdeab23bcdea933bcdea923bcdea8f3bcdea703bcde6f53bcde6ee3bcde6ea3bcde6d13bcde6b33bcde6b23bcde6af3bcde6713bcde2eb3bcde2b43bcde2b03bcde2913bcddef73bcddef63bcddef53bcddeee3bcddeeb3bcdded53bcdded23bcdded13bcddecb3bcddeb43bcddeb23bcddeb03bcddeae3bcddead3bcddea93bcdde913bcdde8e3bcdde8a3bcdde6b3bcdddcb3bcdddc93bcdddaa3bcddd8b3bcddab13bcddab03bcdda913bcdda2b3bcdda293bcdda0a3bcdd9eb3bcdd6b23bcdd6933bcdd6923bcdd68f3bcdd6703bcdd64b3bcdd6493bcdd62d3bcdd60e3bcdd60c3bcdd5ed3bcdd2713bcdd24a3bcdd22e3bcdd22c3bcdd1ee3bcdce4b3bcdce2d3bcdce0e3bcd6ad23bcd66f63bcd66ec3bcd66d33bcd66d23bcd66cf3bcd66723bcd62ed3bcd62d43bcd62d03bcd62923bcd5ef63bcd5eed3bcd5ed63bcd5ed43bcd5ed23bcd5ed03bcd5ece3bcd5ecd3bcd5ec93bcd5e923bcd5e8c3bcd5e6d3bcd5dcd3bcd5dac3bcd5ad13bcd5ad03bcd5ab23bcd5a933bcd5a923bcd5a8f3bcd5a703bcd5a4b3bcd5a493bcd5a2d3bcd5a0e3bcd5a0c3bcd59ed3bcd564d3bcd52723bcd524e3bcd524c3bcd4e4d3bcce2ee3bcce2d53bcce2d13bcce2b23bccdeee3bccded53bccded13bccdece3bccdeca3bccdeb23bccdeac3bccde6e3bccddce3bccddcc3bccdad13bccdab33bccdab23bccdaaf3bccda713bccda4a3bccda2e3bccda2c3bccd9ee3bccd6723bccd64e3bccd64c3bccce4e3bcc5ecb3bcc5ead3bcc5e8e3bcc5dcd3bcc5ab43bcc5ab03bcc5a913bcc5a4b3bcc5a2d3bcc5a0e3bcc56923bcc564d3bcc524e3bcbdef73bcbdef63bcbdeee3bcbded63bcbded53bcbded23bcbded13bcbdece3bcbdecb3bcbdeb23bcbdead3bcbde8e3bcbddce3bcbddcd3bcbddc93bcbddaa3bcbdd8b3bcbdad53bcbdad23bcbdad13bcbdacb3bcbdab43bcbdab23bcbdab03bcbdaae3bcbdaad3bcbdaa93bcbda913bcbda8e3bcbda8a3bcbda6b3bcbda4e3bcbda4b3bcbda2e3bcbda2d3bcbda293bcbda0e3bcbda0a3bcbd9eb3bcbd9cb3bcbd9c93bcbd9aa3bcbd98b3bcbd6923bcbd68c3bcbd66d3bcbd64e3bcbd64d3bcbd6493bcbd60c3bcbd5ed3bcbd5cd3bcbd5ac3bcbd26e3bcbd24e3bcbd24a3bcbd22c3bcbd1ee3bcbd1ce3bcbd1cc3bcbce4b3bcbce2d3bcbce0e3bcbcdcd3bcbb9c93bcbb9ab3bcbb9aa3bcbb98b3bcb5ab13bcb5ab03bcb5a913bcb5a513bcb5a313bcb5a303bcb5a2b3bcb5a293bcb5a0a3bcb59eb3bcb56b23bcb56933bcb56923bcb568f3bcb56703bcb56523bcb56513bcb56503bcb564b3bcb56493bcb562d3bcb560f3bcb560e3bcb560c3bcb55ed3bcb52713bcb52513bcb524a3bcb522f3bcb522e3bcb522c3bcb51ee3bcb4e4b3bcb4e303bcb4e2d3bcb4e0e3bcb496b3bcb496a3bcb45c93bcb45ab3bcb45aa3bcb458b3bcb41cb3bcb41ca3bcb3dcb3bcad6523bcad64d3bcad2723bcad2523bcad24f3bcad24e3bcad24c3bcace503bcace4d3bcac9c93bcac9ab3bcac9aa3bcac98b3bcac5ad3bcac5ac3bcac1cd3bcac1cc3bcabdcd3bca4e513bca4e4e3bca49cb3bca49ca3bca45cd3bca45cc3bca41ce3bca3dce3bc9c9cb3bc9c5cd3bc9c1ce3bbdeaf73bbdeaf13bbdeaf03bbde6f13bbddef73bbddef53bbddef23bbddef13bbddeeb3bbddeb13bbddeb03bbdde913bbdde2b3bbdde293bbdde0a3bbdddeb3bbdd6303bbdd60f3bbdd2313bbdd22f3bbdce303bbd6af23bbd66f73bbd66f33bbd66f23bbd66ef3bbd62f43bbd62f03bbd5ef73bbd5ef63bbd5ef43bbd5ef23bbd5ef03bbd5eee3bbd5eed3bbd5ee93bbd5ed13bbd5ed03bbd5eb23bbd5e933bbd5e923bbd5e8f3bbd5e703bbd5e4b3bbd5e493bbd5e2d3bbd5e0e3bbd5e0c3bbd5ded3bbd5a303bbd5a0f3bbd56503bbd52513bbd524f3bbd4e503bbce2f53bbce2f13bbcdef53bbcdef13bbcdeee3bbcdeea3bbcded13bbcdeb33bbcdeb23bbcdeaf3bbcde713bbcde4a3bbcde2e3bbcde2c3bbcddee3bbcda313bbcda2f3bbcd6513bbcd64f3bbcce513bbc5eeb3bbc5eb43bbc5eb03bbc5e913bbc5e4b3bbc5e2d3bbc5e0e3bbc5a303bbc56503bbc52513bbbdef73bbbdef63bbbdef53bbbdef23bbbdef13bbbdeee3bbbdeeb3bbbded53bbbded23bbbded13bbbdecb3bbbdeb43bbbdeb23bbbdeb03bbbdeae3bbbdead3bbbdea93bbbde913bbbde8e3bbbde8a3bbbde6b3bbbde4e3bbbde4b3bbbde2e3bbbde2d3bbbde293bbbde0e3bbbde0a3bbbddeb3bbbddcb3bbbddc93bbbddaa3bbbdd8b3bbbdab13bbbdab03bbbda913bbbda513bbbda313bbbda303bbbda2b3bbbda293bbbda0a3bbbd9eb3bbbd6b23bbbd6933bbbd6923bbbd68f3bbbd6703bbbd6523bbbd6513bbbd6503bbbd64b3bbbd6493bbbd62d3bbbd60f3bbbd60e3bbbd60c3bbbd5ed3bbbd2713bbbd2513bbbd24a3bbbd22f3bbbd22e3bbbd22c3bbbd1ee3bbbce4b3bbbce303bbbce2d3bbbce0e3bbbc96b3bbbc96a3bbbc5c93bbbc5ab3bbbc5aa3bbbc58b3bbbc1cb3bbbc1ca3bbbbdcb3bbb56303bbb560f3bbb52313bbb522f3bbb4e303bbb46293bbb460b3bbb460a3bbb45eb3bbad6503bbad2513bbad24f3bbace503bbaca293bbaca0b3bbaca0a3bbac9eb3bbac60d3bbac60c3bbac5ed3bbac20e3bbac1ee3bba4e513bba4a2b3bba4a2a3bba462d3bba462c3bba460e3bba45ee3bb9ca2b3bb9c62d3bb9c60e3bad5ed23bad5e4d3bad5a503bad52523bace2f63bace2f2
def hk_12 : ℕ := 0x2939458b293941ca29393dcb2938c5ac2938c1cc2938bdcd29383dce2739496b273945ab273941cb2738c5ad2738c1cd273841ce3bde72f73bde72f63bde72ee3bde72d63bde72d53bde72d23bde72d13bde72ce3bde72cb3bde72b23bde72ad3bde728e3bde71ce3bde71cd3bde71c93bde71aa3bde718b3bde6ef73bde6ef63bde6ef53bde6ef23bde6ef13bde6eee3bde6eeb3bde6ed13bde6eb43bde6eb23bde6eb03bde6ea93bde6e913bde6e8a3bde6e6b3bde6e4b3bde6e2e3bde6e2d3bde6e293bde6e0e3bde6e0a3bde6deb3bde6af63bde6af23bde6aed3bde6ad43bde6ad23bde6ad03bde6ac93bde6a923bde6a8c3bde6a6d3bde6a4e3bde6a4d3bde6a493bde6a0c3bde69ed3bde66ee3bde66d53bde66d13bde66ca3bde66b23bde66ac3bde666e3bde664e3bde664a3bde662c3bde65ee3bde62cb3bde62ad3bde628e3bde624b3bde622d3bde620e3bde5ef73bde5ef63bde5ef23bde5eee3bde5ed63bde5ed53bde5ed23bde5ed13bde5ece3bde5ecb3bde5eb23bde5ead3bde5e8e3bde5e4e3bde5e4b3bde5e2d3bde5e0e3bde5dce3bde5dcd3bde5dc93bde5daa3bde5d8b3bde5ad13bde5ab43bde5ab23bde5ab03bde5aa93bde5a913bde5a8a3bde5a6b3bde5a523bde5a513bde5a4b3bde5a303bde5a2e3bde5a2d3bde5a293bde5a0e3bde5a0a3bde59eb3bde56923bde568c3bde566d3bde56523bde56503bde564e3bde564d3bde56493bde560c3bde55ed3bde526e3bde52513bde524e3bde524a3bde522c3bde51ee3bde4e4b3bde4e2d3bde4e0e3bde49cb3bde49c93bde49aa3bde498b3bde45cd3bde45ac3bde41ce3bde41cc3bde3dcd3bddeef73bddeef13bddee313bddee303bddeaf73bddeaf43bddeaf23bddeaf03bddeae93bddea8f3bddea703bddea513bddea503bddea0f3bdde6f53bdde6f13bdde6ea3bdde6af3bdde6713bdde6513bdde62f3bdde2eb3bdde2b03bdde2913bdde2303bdddef73bdddef63bdddef53bdddef23bdddef13bdddeee3bdddeeb3bddded13bdddeb43bdddeb23bdddeb03bdddea93bddde913bddde8a3bddde6b3bddde523bddde513bddde4b3bddde303bddde2e3bddde2d3bddde293bddde0e3bddde0a3bddddeb3bddda313bddda303bddd68f3bddd6703bddd6513bddd6503bddd60f3bddd2713bddd2513bddd22f3bddce303bddca2b3bddca293bddca0a3bddc9eb3bddc62d3bddc60e3bddc60c3bddc5ed3bddc1ee3bdd6a523bdd66f63bdd66f23bdd66ec3bdd66cf3bdd66723bdd66523bdd664f3bdd62ed3bdd62d03bdd62923bdd62503bdd5ef63bdd5ef23bdd5eed3bdd5ed43bdd5ed23bdd5ed03bdd5ec93bdd5e923bdd5e8c3bdd5e6d3bdd5e523bdd5e503bdd5e4e3bdd5e4d3bdd5e493bdd5e0c3bdd5ded3bdd5a8f3bdd5a703bdd5a513bdd5a503bdd5a0f3bdd56523bdd52723bdd52523bdd524f3bdd4e503bdd4a4b3bdd4a493bdd4a2d3bdd4a0e3bdd4a0c3bdd49ed3bdce2ee3bdce2d13bdce2b23bdce2513bdcdeee3bdcded53bdcded13bdcdeca3bdcdeb23bdcdeac3bdcde6e3bdcde513bdcde4e3bdcde4a3bdcde2c3bdcddee3bdcdaaf3bdcda713bdcda513bdcda2f3bdcd6723bdcd6523bdcd64f3bdcce513bdcca4a3bdcca2e3bdcca2c3bdcc9ee3bdc5ecb3bdc5ead3bdc5e8e3bdc5e4b3bdc5e2d3bdc5e0e3bdc5ab03bdc5a913bdc5a303bdc56923bdc56503bdc52513bdc4a4b3bdc4a2d3bdc4a0e3bdbdef73bdbdef63bdbdef23bdbdeee3bdbded63bdbded53bdbded23bdbded13bdbdece3bdbdecb3bdbdeb23bdbdead3bdbde8e3bdbde523bdbde513bdbde4e3bdbde4b3bdbde2d3bdbde0e3bdbddce3bdbddcd3bdbddc93bdbddaa3bdbdd8b3bdbdad13bdbdab43bdbdab23bdbdab03bdbdaa93bdbda913bdbda8a3bdbda6b3bdbda523bdbda513bdbda4b3bdbda303bdbda2e3bdbda2d3bdbda293bdbda0e3bdbda0a3bdbd9eb3bdbd6923bdbd68c3bdbd66d3bdbd6523bdbd6503bdbd64e3bdbd64d3bdbd6493bdbd60c3bdbd5ed3bdbd26e3bdbd2513bdbd24e3bdbd24a3bdbd22c3bdbd1ee3bdbce4b3bdbce2d3bdbce0e3bdbca4e3bdbca4b3bdbca2e3bdbca2d3bdbca293bdbca0e3bdbca0a3bdbc9eb3bdbc9cb3bdbc9c93bdbc9aa3bdbc98b3bdbc60c3bdbc5ed3bdbc5cd3bdbc5ac3bdbc1ee3bdbc1ce3bdbc1cc3bdbbdcd3bdb5a313bdb5a303bdb568f3bdb56703bdb56513bdb56503bdb560f3bdb52713bdb52513bdb522f3bdb4e303bdb4a513bdb4a313bdb4a303bdb4a2b3bdb4a293bdb4a0a3bdb49eb3bdb462d3bdb460f3bdb460e3bdb460c3bdb45ed3bdb41ee3bdad6523bdad2723bdad2523bdad24f3bdace503bdaca523bdaca513bdaca503bdaca4b3bdaca493bdaca2d3bdaca0f3bdaca0e3bdaca0c3bdac9ed3bda4e513bda4a513bda4a4a3bda4a2f3bda4a2e3bda4a2c3bda49ee3bd9ca4b3bd9ca303bd9ca2d3bd9ca0e3bd9496b3bd9496a3bd945c93bd945ab3bd945aa3bd9458b3bd941cb3bd941ca3bd93dcb3bd8c5ad3bd8c5ac3bd8c1cd3bd8c1cc3bd8bdcd3bd841ce3bd83dce3bce6ef63bce6ef53bce6ed53bce6ecb3bce6eb43bce6eae3bce6ead3bce6ea93bce6e8e3bce6e8a3bce6e6b3bce6af63bce6ad63bce6ad43bce6ace3bce6acd3bce6ac93bce6a8c3bce6a6d3bce66d53bce66ce3bce66ca3bce66ac3bce666e3bce62cb3bce62ad3bce628e3bce5ef63bce5ed63bce5ed53bce5ece3bce5ecb3bce5ead3bce5e8e3bce5ad53bce5ad23bce5ad13bce5acb3bce5ab43bce5ab23bce5ab03bce5aae3bce5aad3bce5aa93bce5a913bce5a8e3bce5a8a3bce5a6b3bce59cb3bce59c93bce59aa3bce598b3bce56923bce568c3bce566d
def hk_13 : ℕ := 0x2f7bd5cd2f7bd5ac2f7bd26e2f7bd24e2f7bd24a2f7bd22c2f7bd1ee2f7bd1ce2f7bd1cc2f7bce4b2f7bce2d2f7bce0e2f7bcdcd2f7bb9ce2f7bb9cd2f7bb9c92f7bb9ac2f7bb9ab2f7bb9aa2f7bb98b2f7b5ad12f7b5ab22f7b5ab12f7b5ab02f7b5aab2f7b5aa92f7b5a912f7b5a8a2f7b5a6b2f7b5a522f7b5a512f7b5a4b2f7b5a312f7b5a302f7b5a2e2f7b5a2d2f7b5a2b2f7b5a292f7b5a0e2f7b5a0a2f7b59eb2f7b596b2f7b596a2f7b56b22f7b56ad2f7b56922f7b568f2f7b568e2f7b568c2f7b56702f7b566d2f7b56522f7b56512f7b56502f7b564e2f7b564d2f7b564b2f7b56492f7b562d2f7b560f2f7b560e2f7b560c2f7b55ed2f7b55c92f7b55ab2f7b55aa2f7b558b2f7b52712f7b526e2f7b52512f7b524e2f7b524a2f7b522f2f7b522e2f7b522c2f7b51ee2f7b51cb2f7b51ca2f7b4e4b2f7b4e302f7b4e2d2f7b4e0e2f7b4dcb2f7b49cb2f7b49c92f7b49aa2f7b498b2f7b496b2f7b496a2f7b45ce2f7b45cd2f7b45c92f7b45ac2f7b45ab2f7b45aa2f7b458b2f7b41ce2f7b41cc2f7b41cb2f7b41ca2f7b3dcd2f7b3dcb2f7b39692f7b356a2f7b316b2f7ad6522f7ad64d2f7ad5ad2f7ad5ac2f7ad2722f7ad2522f7ad24f2f7ad24e2f7ad24c2f7ad1cd2f7ad1cc2f7ace502f7ace4d2f7acdcd2f7ac9ce2f7ac9cd2f7ac9c92f7ac9ac2f7ac9ab2f7ac9aa2f7ac98b2f7ac5ad2f7ac5ac2f7ac1cd2f7ac1cc2f7abdcd2f7ab9a92f7ab5aa2f7ab58b2f7a51ce2f7a4e512f7a4e4e2f7a4dce2f7a49ce2f7a49cc2f7a49cb2f7a49ca2f7a45cd2f7a45cc2f7a41ce2f7a3dce2f7a39c92f7a39aa2f7a398b2f79c9cd2f79c9cb2f79c5cd2f79c1ce2f79b9ab2f7739292f7735492f7731692f76b54a2f76b16a2f76316b2f6b5a312f6b5a302f6b56b02f6b56912f6b568f2f6b56702f6b56512f6b56502f6b56302f6b56292f6b560f2f6b560b2f6b560a2f6b55eb2f6b52712f6b52512f6b52312f6b522f2f6b522b2f6b522a2f6b4e302f6b4e2b2f6b4a2b2f6b4a292f6b4a0a2f6b49eb2f6b462e2f6b462d2f6b46292f6b460e2f6b460c2f6b460b2f6b460a2f6b45ed2f6b45eb2f6b45692f6b41ee2f6b416a2f6b3d6b2f6ad6922f6ad6522f6ad6502f6ad6492f6ad60d2f6ad60c2f6ad5ed2f6ad2722f6ad2522f6ad2512f6ad24f2f6ad24b2f6ad24a2f6ad22d2f6ad22c2f6ad20e2f6ad1ee2f6ace502f6ace4b2f6ace2d2f6ace0e2f6aca4b2f6aca492f6aca2e2f6aca2d2f6aca292f6aca0e2f6aca0c2f6aca0b2f6aca0a2f6ac9ed2f6ac9eb2f6ac9692f6ac60d2f6ac60c2f6ac5ed2f6ac5a92f6ac20e2f6ac1ee2f6ac1c92f6ac1aa2f6ac18b2f6abdab2f6a522e2f6a4e512f6a4e2e2f6a4a4a2f6a4a2e2f6a4a2c2f6a4a2b2f6a4a2a2f6a49ee2f6a496a2f6a462d2f6a462c2f6a460e2f6a45ee2f6a45c92f6a45aa2f6a458b2f6a41ca2f6a3dcb2f69ca4b2f69ca2d2f69ca2b2f69ca0e2f69c96b2f69c62d2f69c60e2f69c5ab2f69c1cb2f692d492f68b9292f68b5492f68b1692f6839492f68354a2f68316a2f67b9692f67b56a2f67b16b2f5ad2522f5ad24d2f5ad24c2f5ace4d2f5aca4e2f5aca4d2f5aca492f5aca0d2f5aca0c2f5ac9ed2f5ac9a92f5ac1ac2f5abdad2f5a524e2f5a4e522f5a4e4e2f5a4a4e2f5a4a4c2f5a4a4b2f5a4a4a2f5a4a2d2f5a4a2c2f5a4a0e2f5a49ee2f5a49c92f5a49aa2f5a498b2f5a45ac2f5a41cc2f5a3dcd2f59ca4d2f59ca4b2f59ca2d2f59ca0e2f59c9ab2f59c5ad2f59c1cd2f5939292f5935492f5931692f58b5892f5839892f58358a2f58318b2f57b9a92f57b5aa2f57b58b2f4a4a2e2f4a49ca2f4a45cc2f4a3dce2f49ca4e2f49ca2e2f49c9cb2f49c5cd2f49c1ce2f4939492f49354a2f49316a2f48b9892f48b58a2f48b18b2f48398a2f47b9c92f47b9aa2f47b98b2f3939692f39356a2f39316b2f38b9a92f38b5aa2f38b58b2f3839c92f3839aa2f38398b2f37b9ab2d6b46312d6b46302d6b460f2d6ad6102d6ad60f2d6ad2302d6ad22f2d6ace302d6aca312d6aca302d6aca0f2d6ac6102d6ac60f2d6ac6092d6ac20a2d6ac1eb2d6a52312d6a4e312d6a4a312d6a4a2f2d6a46302d6a462f2d6a46292d6a460a2d6a45eb2d69ca302d69c6302d69c60b2d68c5292d68c1492d68bd692d68414a2d683d6a2d67bd6b2d5ad2502d5ad24f2d5ace502d5aca512d5aca502d5aca102d5aca0f2d5aca092d5ac20c2d5ac1ed2d5a52512d5a4e512d5a4a512d5a4a4f2d5a4a302d5a4a2f2d5a4a292d5a4a0a2d5a49eb2d5a460c2d5a45ed2d5a41ee2d59ca502d59ca302d59ca0b2d59c60d2d59c20e2d5945292d5941492d593d692d58c1892d58bda92d58418a2d583dc92d583daa2d583d8b2d57bdab2d4a4a312d4a4a2a2d4a462c2d4a45ee2d49ca512d49ca312d49ca2b2d49c62d2d49c60e2d4945492d49414a2d493d6a2d48c5892d48c18a2d48bdc92d48bdaa2d48bd8b2d483dca2d47bdcb2d3945692d39416a2d393d6b2d38c5a92d38c1c92d38c1aa2d38c18b2d38bdab2d3841ca2d383dcb2b5aca522b5a52522b5a4e522b5a4a522b5a4a502b5a4a4f2b5a4a492b5a4a0c2b5a49ed2b59ca502b59ca0d2b5949292b5941892b593da92b58418c2b583dac2b57bdad2b4a4a512b4a4a4a2b4a4a2c2b4a49ee2b49ca522b49ca512b49ca4b2b49ca2d2b49ca0e2b4949492b4945892b49418a2b493dc92b493daa2b493d8b2b48c18c2b48bdac2b483dcc2b47bdcd2b3949692b3945a92b3941c92b3941aa2b39418b2b393dab2b38c1ac2b38bdad2b3841cc2b383dcd2949ca2e2949494a2949458a29493dca2948c58c2948bdcc2947bdce2939496a293945c9293945aa
def hk_14 : ℕ := 0x2f7bded22f7bded12f7bdece2f7bdecb2f7bdeb22f7bdead2f7bde8e2f7bddce2f7bddcd2f7bddc92f7bddaa2f7bdd8b2f7bdad22f7bdad12f7bdace2f7bdacb2f7bdab22f7bdab02f7bdaae2f7bdaad2f7bdaa92f7bda912f7bda8e2f7bda8a2f7bda6b2f7bda4e2f7bda4b2f7bda2e2f7bda2d2f7bda292f7bda0e2f7bda0a2f7bd9eb2f7bd9ce2f7bd9cd2f7bd9cb2f7bd9c92f7bd9aa2f7bd98b2f7bd6922f7bd68c2f7bd66d2f7bd64e2f7bd64d2f7bd6492f7bd60c2f7bd5ed
def hkChunk (q : ℕ) : ℕ := if q = 0 then hk_0 else if q = 1 then hk_1 else if q = 2 then hk_2 else if q = 3 then hk_3 else if q = 4 then hk_4 else if q = 5 then hk_5 else if q = 6 then hk_6 else if q = 7 then hk_7 else if q = 8 then hk_8 else if q = 9 then hk_9 else if q = 10 then hk_10 else if q = 11 then hk_11 else if q = 12 then hk_12 else if q = 13 then hk_13 else if q = 14 then hk_14 else 0
def hkAt (i : ℕ) : ℕ := Nat.land (hkChunk (i / 512) / 2 ^ (32 * (i % 512))) 0xffffffff
def hm_0 : ℕ := 0x46e0000046c0000046a00000468000004660000046400000462000004600000045e0000045c0000045a00000458000004560000045400000452000004500000044e0000044c0000044a00000448000004460000044400000442000004400000043e0000043c0000043a00000438000004360000043400000432000004300000042e0000042c0000042a00000428000004260000042400000422000004200000041e0000041c0000041a00000418000004160000041400000412000004100000040e0000040c0000040a0000040800000406000004040000040200000400000003fe000003fc000003fa000003f8000003f6000003f4000003f2000003f0000003ee000003ec000003ea000003e8000003e6000003e4000003e2000003e0000003de000003dc000003da000003d8000003d6000003d4000003d2000003d0000003ce000003cc000003ca000003c8000003c6000003c4000003c2000003c0000003be000003bc000003ba000003b8000003b6000003b4000003b2000003b0000003ae000003ac000003aa000003a8000003a6000003a4000003a2000003a00000039e0000039c0000039a00000398000003960000039400000392000003900000038e0000038c0000038a00000388000003860000038400000382000003800000037e0000037c0000037a00000378000003760000037400000372000003700000036e0000036c0000036a00000368000003660000036400000362000003600000035e0000035c0000035a00000358000003560000035400000352000003500000034e0000034c0000034a00000348000003460000034400000342000003400000033e0000033c0000033a00000338000003360000033400000332000003300000032e0000032c0000032a00000328000003260000032400000322000003200000031e0000031c0000031a00000318000003160000031400000312000003100000030e0000030c0000030a0000030800000306000003040000030200000300000002fe000002fc000002fa000002f8000002f6000002f4000002f2000002f0000002ee000002ec000002ea000002e8000002e6000002e4000002e2000002e0000002de000002dc000002da000002d8000002d6000002d4000002d2000002d0000002ce000002cc000002ca000002c8000002c6000002c4000002c2000002c0000002be000002bc000002ba000002b8000002b6000002b4000002b2000002b0000002ae000002ac000002aa000002a8000002a6000002a4000002a2000002a00000029e0000029c0000029a00000298000002960000029400000292000002900000028e0000028c0000028a00000288000002860000028400000282000002800000027e0000027c0000027a00000278000002760000027400000272000002700000026e0000026c0000026a00000268000002660000026400000262000002600000025e0000025c0000025a00000258000002560000025400000252000002500000024e0000024c0000024a00000248000002460000024400000242000002400000023e0000023c0000023a00000238000002360000023400000232000002300000022e0000022c0000022a00000228000002260000022400000222000002200000021e0000021c0000021a00000218000002160000021400000212000002100000020e0000020c0000020a0000020800000206000002040000020200000200000001fe000001fc000001fa000001f8000001f6000001f4000001f2000001f0000001ee000001ec000001ea000001e8000001e6000001e4000001e2000001e0000001de000001dc000001da000001d8000001d6000001d4000001d2000001d0000001ce000001cc000001ca000001c8000001c6000001c4000001c2000001c0000001be000001bc000001ba000001b8000001b6000001b4000001b2000001b0000001ae000001ac000001aa000001a8000001a6000001a4000001a2000001a00000019e00000192030001900000018e0000018c0000018a00000188000001860000018400000182000001800000017e0000017c0000017a00000178000001760000017400000172000001700000016e0000016c0000016a00000168000001660000016400000162000001600000015e0000015c0000015a00000158000001560000015400000152000001500000014e0000014c0000014a00000148000001460000014400000142000001400000013e0000013c0000013a00000138000001360000013400000132000001300000012e0000012c0000012a00000128000001260000012400000122000001200000011e0000011c0000011a00000118000001160000011400000112000001100000010e0000010c0000010a00000108000001060000010400000102000000f8090000f6000000f4000000f2000000f0000000ee000000ec000000ea000000e8000000e6000000e4000000e2000000e0000000de000000dc000000da000000d8000000d6000000d4000000d2000000d0000000ce000000cc000000ca000000c8000000c6000000c4000000c2000000c0000000be000000bc000000ba000000b8000000b6000000b4000000b2000000b0000000ae000000ac000000aa000000a8000000a6000000a4000000a2000000a00000009e0000009c0000009a00000098000000960000009400000092000000900000008e0000008c00000082090000800000007e0000007c0000007a0000007800000076000000740000007200000040420000360100002a0300001e0300001c0000001a000000180000000c0b00000a000000080000000600000004000000020000000000
def hm_1 : ℕ := 0x8c6000008c4000008c2000008c0000008b4030008b2000008b0000008ae000008ac000008a00300089e0000089c000008900300088e0000088c0000088a00000888000008860000088400000878030008760000087400000872000008700000086e0000086c0000086a00000868000008660000086400000862000008600000085e0000085c0000085a00000858000008560000085400000852000008500000084e0000084c0000084a00000848000008460000084400000842000008400000083e0000083c0000083a00000838000008360000083400000832000008300000082e00000822030008200000081e0000081c0000081a00000818000008160000081400000812000008100000080e0000080c0000080a0000080800000806000008040000080200000800000007fe000007fc000007fa000007f8000007f6000007f4000007f2000007f0000007ee000007ec000007ea000007e8000007e6000007e4000007e2000007e0000007de000007dc000007da000007d8000007d6000007d4000007d2000007d0000007ce000007cc000007ca000007c8000007c6000007c4000007c2000007c0000007be000007bc000007ba000007b8000007b6000007b4000007b2000007b0000007ae000007ac000007aa000007a8000007a6000007a4000007a2000007a00000079e0000079c0000079a00000798000007960000079400000792000007900000078e0000078c0000078a00000788000007860000078400000782000007800000077e0000077c0000077a00000778000007760000077400000772000007700000076e0000076c0000076a00000768000007660000076400000762000007600000075e0000075c0000075a00000758000007560000075400000752000007460300074400000742000007400000073403000732000007300000072e0000072c0000072a00000728000007260000072400000722000007200000071e0000071c0000071a00000718000007160000071400000712000007100000070e0000070c0000070a0000070800000706000007040000070200000700000006fe000006fc000006f0030006ee000006ec000006ea000006e8000006e6000006e4000006e2000006e0000006de000006dc000006da000006d8000006d6000006d4000006d2000006d0000006ce000006cc000006ca000006c8000006c6000006c4000006c2000006c0000006be000006bc000006ba000006b8000006b6000006b4000006b2000006b0000006ae000006ac000006aa000006a8000006a6000006a4000006a2000006a00000069e0000069c0000069a00000698000006960000069400000692000006900000068e0000068c0000068a00000688000006860000068400000682000006800000067e0000067c0000067a00000678000006760000067400000672000006700000066e0000066c0000066a00000668000006660000066400000662000006600000065e0000065c0000065a00000658000006560000065400000652000006500000064e0000064c0000064a00000648000006460000064400000642000006400000063e0000063c0000063a00000638000006360000063400000632000006300000062e0000062c0000062a00000628000006260000062400000622000006200000061e0000061c0000061a00000618000006160000061400000612000006100000060e0000060c0000060a0000060800000606000006040000060200000600000005fe000005fc000005fa000005f8000005f6000005f4000005f2000005f0000005ee000005ec000005ea000005e8000005e6000005e4000005e2000005e0000005de000005dc000005da000005d8000005d6000005d4000005d2000005d0000005ce000005cc000005ca000005c8000005c6000005c4000005c2000005c0000005be000005bc000005ba000005b8000005b6000005b4000005b2000005b0000005ae000005ac000005aa000005a8000005a6000005a4000005a2000005a00000059e0000059c0000059a00000598000005960000059400000592000005900000058e0000058c0000058a00000588000005860000058400000582000005800000057e0000057c0000057a00000578000005760000057400000572000005700000056e0000056c0000056a00000568000005660000056400000562000005600000055e0000055c0000055a00000558000005560000055400000552000005500000054e0000054c0000054a00000548000005460000054400000542000005400000053e0000053c0000053a00000538000005360000053400000532000005300000052e0000052c0000052a00000528000005260000052400000522000005200000051e0000051c0000051a00000518000005160000051400000512000005100000050e0000050c0000050a0000050800000506000005040000050200000500000004fe000004fc000004fa000004f8000004f6000004f4000004f2000004f0000004ee000004ec000004ea000004e8000004e6000004e4000004e2000004e0000004de000004dc000004da000004d8000004d6000004d4000004d2000004d0000004ce000004cc000004ca000004c8000004c6000004c4000004c2000004c0000004be000004bc000004ba000004b8000004b6000004b4000004b2000004b0000004ae000004ac000004aa000004a8000004a6000004a4000004a2000004a00000049e0000049c0000049a00000498000004960000049400000492000004900000048e0000048c0000048a00000488000004860000048400000482000004800000047e00000474090004720000047000
def hm_2 : ℕ := 0xdde00000ddc00000dda00000dd800000dd600000dd400000dd200000dd000000dce00000dcc00000dca00000dc800000dc600000dc400000dc200000dc000000dbe00000dbc00000dba00000db800000db600000db400000db200000db000000dae00000dac00000daa00000da800000da600000da400000da200000da000000d9e00000d9c00000d9a00000d9800000d9600000d9400000d9200000d9000000d8e00000d8c00000d8a00000d8800000d8600000d8400000d8200000d8000000d7e00000d7c00000d7a00000d7800000d7600000d7400000d7200000d7000000d6e00000d6c00000d6a00000d6800000d6600000d6400000d6200000d6000000d5e00000d5c00000d5a00000d5800000d5600000d5400000d5200000d5000000d4e00000d4c00000d4a00000d4800000d4600000d4400000d4200000d4000000d3e00000d3c00000d3a00000d3800000d3600000d3400000d3200000d3000000d2e00000d2c00000d2a00000d2800000d2600000d2400000d2200000d2000000d1e00000d1c00000d1a00000d1800000d1600000d1400000d1200000d1000000d0e00000d0c00000d0a00000d0800000d0600000d0400000d0200000d0000000cfe00000cfc00000cfa00000cf800000cf600000cf400000cf200000cf000000cee00000cec00000cea00000ce800000ce600000ce400000ce200000ce000000cde00000cdc00000cda00000cd800000cd600000cd400000cd200000cd000000cce00000ccc00000cca00000cc800000cc600000cc400000cc200000cc000000cbe00000cbc00000cba00000cb800000cb600000cb400000cb200000cb000000cae00000cac00000caa00000ca800000ca600000ca400000ca200000ca000000c9e00000c9c00000c9a00000c9800000c9600000c9400000c9200000c9000000c8e00000c8c00000c8a00000c8800000c8600000c8400000c8200000c8000000c7e00000c7c00000c7a00000c7800000c7600000c7400000c7200000c7000000c6e00000c6c00000c6a00000c6800000c6600000c6400000c6200000c6000000c5e00000c5c00000c5a00000c5800000c5600000c5400000c5200000c5000000c4e00000c4c00000c4a00000c4800000c4600000c4400000c4200000c4000000c3e00000c3c00000c3a00000c3800000c3600000c3400000c3200000c3000000c2e00000c2c00000c2a00000c2800000c2600000c2400000c2200000c2000000c1e00000c1c00000c1a00000c1800000c1600000c1400000c1200000c1000000c0e00000c0c00000c0a00000c0800000c0600000c0400000c0200000c0000000bfe00000bfc00000bfa00000bf800000bf600000bf400000bf200000bf000000bee00000bec00000bea00000be800000be600000be400000be200000be000000bde00000bdc00000bda00000bd800000bd600000bd400000bd200000bd000000bce00000bcc00000bca00000bc800000bc600000bc400000bc200000bc000000bbe00000bbc00000bba00000bb800000bb600000bb400000bb200000bb000000bae00000bac00000baa00000ba800000ba600000ba400000ba200000ba000000b9e00000b9c00000b9a00000b9800000b9600000b9400000b9200000b9000000b8e00000b8c00000b8a00000b8800000b8600000b8400000b8200000b8000000b7e00000b7c00000b7a00000b7800000b7600000b7400000b7200000b7000000b6e00000b6c00000b6a00000b6800000b6600000b6400000b6200000b6000000b5e00000b5c00000b5a00000b5800000b5600000b5400000b5200000b5000000b4e00000b4c00000b4a00000b4800000b4600000b4400000b4200000b4000000b3e00000b3c00000b3a00000b3800000b3600000b3400000b3200000b3000000b2e00000b2c00000b2a00000b2800000b2600000b2400000b2200000b2000000b1e00000b1c00000b1a00000b1800000b1600000b1400000b1200000b1000000b0e00000b0c00000b0a00000b0800000b0600000b0400000b0200000b0000000afe00000afc00000afa00000af800000af600000af400000af200000af000000aee00000aec00000aea00000ae800000ae600000ae400000ae200000ae000000ade00000adc00000ada00000ad800000ad600000ad400000ad200000ad000000ace00000acc00000aca00000ac800000ac600000ac400000ac200000ac000000abe00000abc00000aba00000ab800000ab600000ab400000ab200000ab000000aae00000aac00000aaa00000aa800000aa600000aa400000aa200000aa000000a9e00000a9c00000a9a00000a9800000a9600000a9400000a9200000a9000000a8e00000a8c00000a8a00000a8800000a8600000a8400000a8200000a8000000a7e00000a7c00000a7a00000a7800000a7600000a7400000a7200000a7000000a6e00000a6c00000a6a00000a6800000a6600000a6400000a6200000a6000000a5e00000a5c00000a5a00000a5800000a5600000a5400000a5200000a5000000a4e00000a4c00000a4a00000a4800000a4600000a4400000a4200000a4000000a3e00000a3c00000a3a00000a3800000a3600000a3400000a3200000a3000000a2e00000a2c00000a2a00000a2800000a2600000a2400000a22000009da440009ce030009c20300097a44000932440009260300091a0300090e0300090c0000090a000009080000090600000904000008f8030008f6000008f4000008f2000008f0000008ee000008ec000008ea000008e8000008e6000008e4000008e2000008e0000008de000008dc000008da000008d8000008d6000008d4000008c803
def hm_3 : ℕ := 0x11f0000011ee000011ec000011ea000011e8000011e6000011e4000011e2000011e0000011de000011dc000011da000011d8000011d6000011d4000011d2000011d0000011ce000011cc000011ca000011c8000011c6000011c4000011c2000011c0000011be000011bc000011ba000011b8000011b6000011b4000011b2000011b0000011ae000011ac000011aa000011a8000011a6000011a4000011a2000011a00000119e0000119c0000119a00001198000011960000119400001192000011900000118e0000118c0000118a00001188000011860000118400001182000011800000117e0000117c0000117a00001178000011760000117400001172000011700000116e0000116c0000116a00001168000011660000116400001162000011600000115e0000115c0000115a00001158000011560000115400001152000011500000114e0000114c0000114a00001148000011460000114400001142000011400000113e0000113c0000113a00001138000011360000113400001132000011300000112e0000112c0000112a00001128000011260000112400001122000011200000111e0000111c0000111a00001118000011160000111400001112000011100000110e0000110c0000110a0000110800001106000011040000110200001100000010fe000010fc000010fa000010f8000010f6000010f4000010f2000010f0000010ee000010ec000010ea000010e8000010e6000010e4000010e2000010e0000010de000010dc000010da000010d0090010ce000010cc000010ca000010c8000010c6000010c4000010c2000010c0000010be000010bc000010ba000010b8000010b6000010b4000010b2000010b0000010ae000010ac000010aa000010a8000010a6000010a4000010a2000010a00000109e0000109c0000109a00001098000010960000109400001092000010900000108e0000108c0000108a00001088000010860000108400001082000010800000107e0000107c0000107a00001078000010760000107400001072000010700000106e0000106c0000106a00001068000010660000106400001062000010600000105e0000105c0000105a00001058000010560000105400001052000010500000104e0000104c0000104a00001048000010460000104400001042000010400000103e0000103c0000103a00001038000010360000103400001032000010300000102e0000102c0000102a00001028000010260000102400001022000010200000101e0000101c0000101a00001018000010160000101400001012000010100000100e0000100c0000100a000010080000100600001004000010020000100000000ffe00000ffc00000ffa00000ff800000ff600000ff400000ff200000ff000000fee00000fec00000fea00000fe800000fe600000fe400000fe200000fe000000fde00000fdc00000fda00000fd800000fd600000fd400000fd200000fd000000fce00000fcc00000fca00000fc800000fc600000fc400000fc200000fc000000fbe00000fbc00000fba00000fb800000fb600000fb400000fb200000fb000000fae00000fa20b000fa000000f9e00000f9c00000f9a00000f9800000f9600000f9400000f9200000f9000000f8e00000f8c00000f8a00000f8800000f8600000f8400000f8200000f8000000f7e00000f7c00000f7a00000f7800000f7600000f7400000f7200000f7000000f6e00000f6c00000f6a00000f6800000f6600000f6400000f6200000f6000000f5e00000f5c00000f5a00000f5800000f5600000f5400000f5200000f5000000f4e00000f4c00000f4a00000f4800000f4600000f4400000f4200000f4000000f3e00000f3c00000f3a00000f3800000f3600000f3400000f3200000f3000000f2e00000f2c00000f2a00000f2800000f2600000f2400000f2200000f2000000f1e00000f1c00000f1a00000f1800000f1600000f1400000f1200000f1000000f0e00000f0c00000f0a00000f0800000f0600000f0400000f0200000f0000000efe00000efc00000efa00000ef800000ef600000ef400000ef200000ef000000eee00000eec00000eea00000ee800000ee600000ee400000ee200000ee000000ede00000edc00000eda00000ed800000ed600000ed400000ed200000ed000000ece00000ecc00000eca00000ec800000ec600000ec400000ec200000ec000000ebe00000ebc00000eba00000eb800000eb600000eb400000eb200000eb000000eae00000eac00000eaa00000ea800000ea600000ea400000ea200000ea000000e9e00000e9c00000e9a00000e9800000e9600000e9400000e9200000e9000000e8e00000e8c00000e8a00000e8800000e8600000e8400000e8200000e8000000e7e00000e7c00000e7a00000e7800000e7600000e7400000e7200000e7000000e6e00000e6c00000e6a00000e6800000e6600000e6400000e6200000e6000000e5e00000e5c00000e5a00000e5800000e5600000e5400000e5200000e5000000e4e00000e4c00000e4a00000e4800000e4600000e4400000e4200000e4000000e3e00000e3c00000e3a00000e3800000e3600000e3400000e3200000e3000000e2e00000e2c00000e2a00000e2800000e2600000e2400000e2200000e2000000e1e00000e1c00000e1a00000e1800000e1600000e1400000e1200000e1000000e0e00000e0c00000e0a00000e0800000e0600000e0400000e0200000e0000000dfe00000dfc00000dfa00000df800000df600000df400000df200000df000000dee00000dec00000dea00000de800000de600000de400000de200000de000
def hm_4 : ℕ := 0x15f0000015ee000015ec000015ea000015e8000015e6000015e4000015e2000015e0000015de000015dc000015da000015d8000015d6000015d4000015d2000015d0000015ce000015cc000015ca000015c8000015c6000015c4000015c2000015c0000015be000015bc000015ba000015b8000015b6000015b4000015b2000015b0000015ae000015ac000015aa000015a8000015a6000015a4000015a2000015a00000159e0000159c0000159a00001598000015960000159400001592000015900000158e0000158c0000158a00001588000015860000158400001582000015800000157e0000157c0000157a00001578000015760000157400001572000015700000156e0000156c0000156a00001568000015660000156400001562000015600000155e0000155c0000155a00001558000015560000155400001552000015500000154e0000154c0000154a00001548000015460000154400001542000015400000153e0000153c0000153a00001538000015360000153400001532000015300000152e0000152c0000152a00001528000015260000152400001522000015200000151e0000151c0000151a00001518000015160000151400001512000015100000150e0000150c0000150a0000150800001506000015040000150200001500000014fe000014fc000014fa000014f8000014f6000014f4000014f2000014f0000014ee000014ec000014ea000014e8000014e6000014e4000014e2000014e0000014de000014dc000014da000014d8000014d6000014d4000014d2000014d0000014ce000014cc000014ca000014c8000014c6000014c4000014c2000014c0000014be000014bc000014ba000014b8000014b6000014b4000014b2000014b0000014ae000014ac000014aa000014a8000014a6000014a4000014a2000014a00000149e0000149c0000149a00001498000014960000149400001492000014900000148e0000148c0000148a00001488000014860000148400001482000014800000147e0000147c0000147a00001478000014760000147400001472000014700000146e0000146c0000146a00001468000014660000146400001462000014600000145e0000145c0000145a00001458000014560000145400001452000014500000144e0000144c0000144a00001448000014460000144400001442000014400000143e0000143c0000143a00001438000014360000143400001432000014300000142e0000142c0000142a00001428000014260000142400001422000014200000141e0000141c0000141a00001418000014160000141400001412000014100000140e0000140c0000140a0000140800001406000014040000140200001400000013fe000013fc000013fa000013f8000013f6000013f4000013f2000013f0000013ee000013ec000013ea000013e8000013e6000013e4000013e2000013e0000013de000013dc000013da000013d8000013d6000013d4000013d2000013d0000013ce000013cc000013ca000013c8000013c6000013c4000013c2000013c0000013be000013bc000013ba000013b8000013b6000013b4000013b2000013b0000013ae000013ac000013aa000013a8000013a6000013a4000013a2000013a00000139e0000139c0000139a00001398000013960000139400001392000013900000138e0000138c0000138a00001388000013860000138400001382000013800000137e0000137c0000137a00001378000013760000137400001372000013700000136e0000136c0000136a00001368000013660000136400001362000013600000135e0000135c0000135a00001358000013560000135400001352000013500000134e0000134c0000134a00001348000013460000134400001342000013400000133e0000133c0000133a00001338000013360000133400001332000013300000132e0000132c0000132a00001328000013260000132400001322000013200000131e0000131c0000131a00001318000013160000131400001312000013100000130e0000130c0000130a0000130800001306000013040000130200001300000012fe000012fc000012fa000012f8000012f6000012f4000012f2000012f0000012ee000012ec000012ea000012e8000012e6000012e4000012e2000012e0000012de000012dc000012da000012d8000012d6000012d4000012d2000012d0000012ce000012cc000012ca000012c8000012c6000012c4000012c2000012c0000012be000012bc000012ba000012b8000012b6000012b4000012b2000012b0000012ae000012ac000012aa000012a8000012a6000012a4000012a2000012a00000129e0000129c0000129a00001298000012960000129400001292000012900000128e0000128c0000128a00001288000012860000128400001282000012800000127e0000127c0000127a00001278000012760000127400001272000012700000126e0000126c0000126a00001268000012660000126400001262000012600000125e0000125c0000125a00001258000012560000125400001252000012500000124e0000124c0000124a00001248000012460000124400001242000012400000123e0000123c0000123a00001238000012360000123400001232000012300000122e0000122c0000122a00001228000012260000122400001222000012200000121e0000121c0000121a00001218000012160000121400001212000012100000120e0000120c0000120a0000120800001206000012040000120200001200000011fe000011fc000011fa000011f8000011f6000011f4000011f200
def hm_5 : ℕ := 0x1a0200001a00000019fe000019fc000019fa000019f8000019f6000019f4000019f2000019f0000019ee000019ec000019ea000019e8000019e6000019e4000019e2000019e0000019de000019dc000019da000019d8000019d6000019d4000019d2000019d0000019ce000019cc000019ca000019c8000019c6000019c4000019c2000019c0000019be000019bc000019ba000019b8000019b6000019b4000019b2000019b0000019ae000019ac000019aa000019a8000019a6000019a4000019a2000019a00000199e0000199c0000199a00001998000019960000199400001992000019900000198e0000198c0000198a00001988000019860000198400001982000019800000197e0000197c0000197a00001978000019760000197400001972000019700000196e0000196c0000196a00001968000019660000196400001962000019600000195e0000195c0000195a00001958000019560000195400001952000019500000194e0000194c0000194a00001948000019460000194400001942000019400000193e0000193c0000193a0000192e0b00192c0000192a00001928000019260000192400001922000019200000191e0000191c0000191a00001918000019160000191400001912000019100000190e0000190c0000190a0000190800001906000019040000190200001900000018fe000018fc000018fa000018f8000018f6000018f4000018f2000018f0000018ee000018ec000018ea000018e8000018e6000018e4000018e2000018e0000018de000018dc000018da000018d8000018d6000018d4000018d2000018d0000018ce000018cc000018ca000018c8000018c6000018c4000018c2000018c0000018be000018bc000018ba000018b8000018b6000018b4000018b2000018b0000018ae000018ac000018aa000018a8000018a6000018a4000018a2000018a00000189e0000189c0000189a00001898000018960000189400001892000018900000188e0000188c0000188a00001888000018860000188400001882000018800000187e0000187c0000187a00001878000018760000187400001872000018700000186e0000186c0000186a00001868000018660000186400001862000018600000185e0000185c0000185a00001858000018560000185400001852000018500000184e0000184c0000184a00001848000018460000184400001842000018400000183e0000183c0000183a00001838000018360000183400001832000018300000182e0000182c0000182a00001828000018260000182400001822000018200000181e0000181c0000181a00001818000018160000181400001812000018100000180e0000180c0000180a0000180800001806000018040000180200001800000017fe000017fc000017fa000017f8000017f6000017f4000017f2000017f0000017ee000017ec000017ea000017e8000017e6000017e4000017e2000017e0000017de000017dc000017da000017d8000017d6000017d4000017d2000017d0000017ce000017cc000017ca000017c8000017c6000017c4000017c2000017c0000017be000017bc000017ba000017b8000017b6000017b4000017b2000017b0000017ae000017ac000017aa000017a8000017a6000017a4000017a2000017a00000179e0000179c0000179a00001798000017960000179400001792000017900000178e0000178c0000178a00001788000017860000178400001782000017800000177e0000177c0000177a00001778000017760000177400001772000017700000176e0000176c0000176a00001768000017660000176400001762000017600000175e0000175c0000175a00001758000017560000175400001752000017500000174e0000174c0000174a00001748000017460000174400001742000017400000173e0000173c0000173a00001738000017360000173400001732000017300000172e0000172c0000172a00001728000017260000172400001722000017200000171e0000171c0000171a00001718000017160000171400001712000017100000170e0000170c0000170a0000170800001706000017040000170200001700000016fe000016fc000016fa000016f8000016f6000016f4000016f2000016f0000016ee000016ec000016ea000016e8000016e6000016e4000016e2000016e0000016de000016dc000016da000016d8000016d6000016d4000016d2000016d0000016ce000016cc000016ca000016c8000016c6000016c4000016c2000016c0000016be000016bc000016ba000016b8000016b6000016b4000016b2000016b0000016ae000016ac000016aa000016a8000016a6000016a4000016a2000016a00000169e0000169c0000169a00001698000016960000169400001692000016900000168e0000168c0000168a00001688000016860000168400001682000016800000167e0000167c0000167a00001678000016760000167400001672000016700000166e0000166c0000166a00001668000016660000166400001662000016600000165e0000165c0000165a00001658000016560000165400001652000016500000164e0000164c0000164a00001648000016460000164400001642000016400000163e0000163c0000163a00001638000016360000163400001632000016300000162e0000162c0000162a00001628000016260000162400001622000016200000161e0000161c0000161a00001618000016160000160c0900160a0000160800001606000016040000160200001600000015fe000015fc000015fa000015f8000015f6000015f4000015f200
def hm_6 : ℕ := 0x1e0200001e0000001dfe00001dfc00001dfa00001df800001df600001df400001df200001df000001dee00001dec00001dea00001de800001de600001de400001de200001de000001dde00001ddc00001dda00001dd800001dd600001dd400001dd200001dd000001dce00001dcc00001dca00001dc800001dc600001dc400001dc200001dc000001dbe00001dbc00001dba00001db800001db600001db400001db200001db000001dae00001dac00001daa00001da800001da600001da400001da200001da000001d9e00001d9c00001d9a00001d9800001d9600001d9400001d9200001d9000001d8e00001d8c00001d8a00001d8800001d8600001d8400001d8200001d8000001d7e00001d7c00001d7a00001d7800001d7600001d7400001d7200001d7000001d6e00001d6c00001d6a00001d6800001d6600001d6400001d6200001d6000001d5e00001d5c00001d5a00001d5800001d5600001d5400001d5200001d5000001d4e00001d4c00001d4a00001d4800001d4600001d4400001d4200001d4000001d3e00001d3c00001d3a00001d3800001d3600001d3400001d3200001d3000001d2e00001d2c00001d2a00001d2800001d2600001d2400001d2200001d2000001d1e00001d1c00001d1a00001d1800001d1600001d1400001d1200001d1000001d0e00001d0c00001d0a00001d0800001d0600001d0400001d0200001d0000001cfe00001cfc00001cfa00001cf800001cf600001cf400001cf200001cf000001cee00001cec00001cea00001ce800001ce600001ce400001ce200001ce000001cde00001cdc00001cda00001cd800001cd600001cd400001cd200001cd000001cce00001ccc00001cca00001cc800001cc600001cc400001cc200001cc000001cbe00001cbc00001cba00001cb800001cb600001cb400001cb200001cb000001cae00001cac00001caa00001ca800001ca600001ca400001ca200001ca000001c9e00001c9c00001c9a00001c9800001c9600001c9400001c9200001c9000001c8e00001c8c00001c8a00001c8800001c8600001c8400001c8200001c8000001c7e00001c7c00001c7a00001c7800001c7600001c7400001c7200001c7000001c6e00001c6c00001c6a00001c6800001c6600001c6400001c6200001c6000001c5e00001c5c00001c5a00001c5800001c5600001c5400001c5200001c5000001c4e00001c4c00001c4a00001c4800001c4600001c4400001c4200001c4000001c3e00001c3c00001c3a00001c3800001c3600001c3400001c3200001c3000001c2e00001c2c00001c2a00001c2800001c2600001c2400001c2200001c2000001c1e00001c1c00001c1a00001c1800001c1600001c1400001c1200001c1000001c0e00001c0c00001c0a00001c0800001c0600001c0400001c0200001c0000001bfe00001bfc00001bfa00001bf800001bf600001bf400001bf200001bf000001bee00001bec00001bea00001be800001be600001be400001be200001be000001bde00001bdc00001bda00001bd800001bd600001bd400001bd200001bd000001bce00001bcc00001bca00001bc800001bc600001bc400001bc200001bc000001bbe00001bbc00001bba00001bb800001bb600001bb400001bb200001bb000001bae00001bac00001baa00001ba800001ba600001ba400001ba200001ba000001b9e00001b9c00001b9a00001b9800001b9600001b9400001b9200001b9000001b8e00001b8c00001b8a00001b8800001b8600001b8400001b8200001b8000001b7e00001b7c00001b7a00001b7800001b7600001b7400001b7200001b7000001b6e00001b6c00001b6a00001b6800001b6600001b6400001b6200001b6000001b5e00001b5c00001b5a00001b5800001b5600001b5400001b5200001b5000001b4e00001b4c00001b4a00001b4800001b4600001b4400001b4200001b4000001b3e00001b3c00001b3a00001b3800001b3600001b3400001b3200001b3000001b2e00001b2c00001b2a00001b2800001b2600001b2400001b2200001b2000001b1e00001b1c00001b1a00001b1800001b1600001b1400001b1200001b1000001b0e00001b0c00001b0a00001b0800001b0600001b0400001b0200001b0000001afe00001afc00001afa00001af800001af600001af400001af200001af000001aee00001aec00001aea00001ae800001ae600001ae400001ae200001ae000001ade00001adc00001ada00001ad800001ad600001ad400001ad200001ad000001ace00001acc00001aca00001ac800001ac600001ac400001ac200001ac000001abe00001abc00001aba00001ab800001ab600001ab400001ab200001ab000001aae00001aac00001aaa00001aa800001aa600001aa400001aa200001aa000001a9e00001a9c00001a9a00001a9800001a9600001a9400001a9200001a9000001a8e00001a8c00001a8a00001a8800001a8600001a8400001a8200001a8000001a7e00001a7c00001a7a00001a7800001a7600001a7400001a7200001a7000001a6e00001a6c00001a6a00001a6800001a6600001a6400001a6200001a6000001a5e00001a5c00001a5a00001a5800001a5600001a5400001a5200001a5000001a4e00001a4c00001a4a00001a4800001a4600001a4400001a4200001a4000001a3e00001a3c00001a3a00001a3800001a3600001a3400001a3200001a3000001a2e00001a2c00001a2a00001a2800001a2600001a2400001a2200001a2000001a1e00001a1c00001a1a00001a1800001a1600001a1400001a1200001a1000001a0e00001a0c00001a0a00001a0800001a0600001a0400
def hm_7 : ℕ := 0x22b6000022b4000022b2000022b0000022ae000022ac000022aa000022a8000022a6000022a4000022a2000022a00000229e0000229c0000229a00002298000022508c0022440b0022380b00222c0b00222a00002228000022260000222400002222000022200000221e0000221c0000221a000022180000220c0b0022000b0021fe000021fc000021fa000021f8000021f6000021f4000021f2000021e60b0021e4000021e2000021e0000021de000021dc000021da000021d8000021d6000021d4000021d2000021d0000021ce000021cc000021ca000021c8000021c6000021c4000021c2000021c0000021be000021bc000021ba000021b8000021b6000021b4000021b2000021b0000021ae000021ac000021aa000021a8000021a6000021a4000021a2000021a00000219e0000219c0000219a00002198000021960000219400002192000021900000218e0000218c0000218a00002188000021860000218400002182000021800000217e0000217c0000217a00002178000021760000217400002172000021700000216e0000216c0000216a00002168000021660000216400002162000021600000215e0000215c0000215a00002158000021560000215400002152000021500000214e0000214c0000214a00002148000021460000214400002142000021400000213e0000213c0000213a00002138000021360000213400002132000021300000212e0000212c0000212a00002128000021260000212400002122000021200000211e0000211c0000211a00002118000021160000211400002112000021100000210e0000210c0000210a0000210800002106000021040000210200002100000020fe000020fc000020fa000020f8000020f6000020f4000020f2000020f0000020ee000020ec000020ea000020e8000020e6000020e4000020e2000020e0000020de000020dc000020da000020d8000020d6000020d4000020d2000020d0000020ce000020cc000020ca000020c8000020c6000020c4000020b80b0020ac0b0020aa000020a8000020a6000020a4000020a2000020a00000209e0000209c000020900b00208e0000208c000020800b00207e0000207c0000207a00002078000020760000207400002072000020700000206e0000206c0000206a00002068000020660000206400002062000020600000205e0000205c0000205a00002058000020560000205400002052000020500000204e0000204c0000204a00002048000020460000204400002042000020400000203e0000203c0000203a00002038000020360000203400002032000020300000202e0000202c0000202a00002028000020260000202400002022000020200000201e0000201c0000201a00002018000020160000201400002012000020100000200e0000200c0000200a000020080000200600002004000020020000200000001ffe00001ffc00001ffa00001ff800001ff600001ff400001ff200001ff000001fee00001fec00001fea00001fe800001fe600001fe400001fe200001fe000001fde00001fdc00001fda00001fd800001fd600001fd400001fd200001fd000001fce00001fcc00001fca00001fc800001fc600001fc400001fc200001fc000001fbe00001fbc00001fba00001fb800001fb600001fb400001fb200001fb000001fae00001fac00001faa00001fa800001fa600001fa400001f980b001f9600001f9400001f9200001f9000001f8e00001f8c00001f8a00001f8800001f8600001f8400001f8200001f8000001f7e00001f7c00001f7a00001f7800001f7600001f7400001f7200001f7000001f6e00001f6c00001f6a00001f6800001f6600001f6400001f6200001f6000001f5e00001f5c00001f5a00001f5800001f5600001f5400001f5200001f5000001f4e00001f4c00001f4a00001f4800001f4600001f4400001f4200001f4000001f3e00001f3c00001f3a00001f3800001f3600001f3400001f3200001f3000001f2e00001f2c00001f2a00001f2800001f2600001f2400001f2200001f2000001f1e00001f1c00001f1a00001f1800001f1600001f1400001f1200001f1000001f0e00001f0c00001f0a00001f0800001f0600001f0400001f0200001f0000001efe00001efc00001efa00001ef800001ef600001ef400001ef200001ef000001eee00001eec00001eea00001ee800001ee600001ee400001ee200001ee000001ede00001edc00001eda00001ed800001ed600001ed400001ed200001ed000001ece00001ecc00001eca00001ec800001ec600001ec400001ec200001ec000001ebe00001ebc00001eba00001eb800001eb600001eb400001eb200001eb000001eae00001eac00001eaa00001ea800001ea600001ea400001ea200001ea000001e9e00001e9c00001e9a00001e9800001e9600001e9400001e9200001e9000001e8e00001e8c00001e8a00001e8800001e8600001e8400001e8200001e8000001e7e00001e7c00001e7a00001e7800001e7600001e7400001e7200001e7000001e6e00001e6c00001e6a00001e6800001e6600001e6400001e6200001e6000001e5e00001e5c00001e5a00001e5800001e5600001e5400001e5200001e5000001e4e00001e4c00001e4a00001e4800001e4600001e4400001e4200001e4000001e3e00001e3c00001e3a00001e3800001e3600001e3400001e3200001e3000001e2e00001e2c00001e2a00001e2800001e2600001e2400001e2200001e2000001e1e00001e1c00001e1a00001e1800001e1600001e1400001e1200001e1000001e0e00001e0c00001e0a00001e0800001e0600001e0400
def hm_8 : ℕ := 0x277e0000277c0000277a00002778000027760000277400002772000027700000276e0000276c0000276a00002768000027660000276400002762000027600000275e0000275c0000275a00002758000027560000275400002752000027500000274e0000274c0000274a00002748000027460000274400002742000027400000273e0000273c0000273a00002738000027360000273400002732000027300000272e0000272c0000272a00002728000027260000272400002722000027200000271e0000271c0000271a00002718000027160000271400002712000027100000270e0000270c0000270a0000270800002706000027040000270200002700000026fe000026fc000026fa000026f8000026f6000026f4000026f2000026f0000026ee000026ec000026ea000026e8000026e6000026e4000026e2000026e0000026de000026dc000026da000026d8000026d6000026d4000026d2000026d0000026ce000026cc000026ca000026c8000026c6000026ba130026b8000026b6000026b4000026b2000026b0000026ae000026ac000026aa000026a8000026a6000026a4000026a2000026a00000269e0000269c0000269a00002698000026960000269400002692000026900000268e0000268c0000268a00002688000026860000268400002682000026800000267e0000267c0000267a00002678000026760000267400002672000026700000266e0000266c0000266a00002668000026660000266400002662000026600000265e0000265c0000265a00002658000026560000265400002652000026500000264e00002642130026400000263e0000263c0000263a00002638000026360000263400002632000026300000262e0000262c0000262a00002628000026260000262400002622000026200000261e0000261c0000261a00002618000026160000261400002612000026100000260e0000260c0000260a0000260800002606000026040000260200002600000025fe000025fc000025fa000025f8000025f6000025f4000025f2000025f0000025ee000025ec000025ea000025e8000025e6000025e4000025e2000025e0000025de000025dc000025da000025d8000025d6000025d4000025d2000025d0000025ce000025cc000025ca000025c8000025c6000025c4000025c2000025c0000025be000025bc000025ba000025b8000025b6000025b4000025b2000025b0000025ae000025ac000025aa000025a8000025a6000025a4000025a2000025a00000259e0000259c0000259a00002598000025960000259400002592000025900000258e0000258c0000258a00002588000025860000258400002582000025800000257e0000257c0000257a00002578000025760000257400002572000025700000256e0000256c0000256a00002568000025660000256400002562000025600000255e0000255c0000255a000025580000255600002554000025520000250a8c0024ea8d0024de0b0024d20b0024c60b0024ba0b0024b8000024b6000024b4000024b2000024a60b0024a4000024a2000024a00000249e0000249c0000249a00002498000024960000249400002492000024900000248e0000248c0000248a00002488000024860000247a0b00246e0b00246c0000246a00002468000024660000246400002462000024600000245e0000245c0000245a00002458000024560000245400002452000024500000244e0000244c0000244a00002448000024460000243a0b002438000024360000243400002432000024300000242e0000242c0000242a00002428000024260000242400002422000024200000241e0000241c0000241a00002418000024160000241400002412000024100000240e0000240c0000240a0000240800002406000024040000240200002400000023fe000023fc000023fa000023f8000023f6000023f4000023f2000023f0000023ee000023ec000023ea000023e8000023e6000023e4000023e2000023e0000023de000023dc000023da000023d8000023d6000023d4000023d2000023d0000023ce000023cc000023ca000023c8000023c6000023c4000023c2000023c0000023be000023bc000023ba000023b8000023b6000023b4000023b2000023b0000023ae000023ac000023aa000023a8000023a6000023a4000023a2000023a00000239e0000239c0000239a00002398000023960000239400002392000023900000238e0000238c0000238a00002388000023860000238400002382000023800000237e0000237c0000237a00002378000023760000237400002372000023700000236e0000236c0000236a00002368000023660000236400002362000023600000235e0000235c0000235a00002358000023560000235400002352000023500000234e0000234c0000234a00002348000023460000234400002342000023400000233e0000233c0000233a00002338000023360000233400002332000023300000232e0000232c0000232a00002328000023260000232400002322000023200000231e0000231c0000231a00002318000023160000231400002312000023100000230e0000230c0000230a0000230800002306000023040000230200002300000022fe000022fc000022fa000022f8000022f6000022f4000022f2000022f0000022ee000022ec000022ea000022e8000022e6000022e4000022e2000022e0000022de000022dc000022da000022d8000022d6000022d4000022d2000022d0000022ce000022cc000022ca000022c8000022c6000022c4000022c2000022c0000022be000022bc000022ba000022b800
def hm_9 : ℕ := 0x2c1400002c1200002c1000002c0e00002c0c00002c0a00002c0800002c0600002c0400002c0200002c0000002bfe00002bfc00002bfa00002bf800002bf600002bf400002bf200002bf000002bee00002bec00002bea00002be800002be600002be400002be200002be000002bde00002bdc00002bda00002bd800002bd600002bd400002bd200002bd000002bce00002bcc00002bca00002bc800002bc600002bc400002bc200002bc000002bbe00002bbc00002bba00002bb800002bb600002bb400002bb200002bb000002bae00002bac00002baa00002ba800002ba600002ba400002ba200002ba000002b9e00002b9c00002b9a00002b9800002b9600002b9400002b9200002b9000002b8e00002b8c00002b8a00002b8800002b8600002b8400002b8200002b8000002b7e00002b7c00002b7a00002b7800002b7600002b7400002b7200002b7000002b6e00002b6c00002b6a00002b6800002b6600002b6400002b6200002b6000002b5e00002b5c00002b5a00002b5800002b5600002b5400002b5200002b5000002b4e00002b4c00002b4a00002b4800002b4600002b4400002b4200002b4000002b3e00002b3c00002b3a00002b3800002b3600002b3400002b3200002b3000002b2e00002b2c00002b2a00002b2800002b2600002b2400002b2200002b2000002b1e00002b1c00002b1a00002b1800002b1600002b1400002b1200002b1000002b0e00002b0c00002b0a00002b0800002b0600002b0400002b0200002b0000002afe00002afc00002afa00002af800002af600002af400002af200002af000002aee00002aec00002aea00002ae800002ae600002ae400002ae200002ae000002ade00002adc00002ada00002ad800002ad600002ad400002ad200002ad000002ace00002acc00002aca00002ac800002ac600002ac400002ac200002ac000002abe00002abc00002aba00002ab800002ab600002ab400002ab200002ab000002aae00002aac00002aaa00002aa800002aa600002aa400002aa200002aa000002a9e00002a9c00002a9a00002a9800002a9600002a9400002a9200002a9000002a8e00002a8c00002a8a00002a8800002a8600002a8400002a8200002a8000002a7e00002a7c00002a7a00002a7800002a7600002a7400002a7200002a7000002a6e00002a6c00002a6a00002a6800002a6600002a6400002a6200002a6000002a5e00002a5c00002a5a00002a5800002a5600002a5400002a5200002a5000002a4e00002a4c00002a4a00002a4800002a4600002a4400002a4200002a4000002a3e00002a3c00002a3a00002a3800002a3600002a3400002a3200002a3000002a2e00002a2c00002a2a00002a2800002a2600002a2400002a2200002a2000002a1e00002a1c00002a1a00002a1800002a1600002a1400002a1200002a1000002a0e00002a0c00002a0a00002a0800002a0600002a0400002a0200002a00000029fe000029fc000029fa000029f8000029f6000029f4000029f2000029f0000029ee000029ec000029ea000029e8000029e6000029e4000029e2000029e0000029de000029dc000029da000029d8000029d6000029d4000029d2000029d0000029ce000029cc000029ca000029c8000029c6000029c4000029c2000029c0000029be000029bc000029ba000029b8000029b6000029b4000029b2000029b0000029ae000029ac000029aa000029a8000029a6000029a4000029a2000029a00000299e0000299c0000299a00002998000029960000299400002992000029900000298e0000298c0000298a00002988000029860000298400002982000029800000297e0000297c0000297a00002978000029760000297400002972000029700000296e0000296c0000296a00002968000029660000296400002962000029600000295e0000295c0000295a00002958000029560000295400002952000029500000294e0000294c0000294a00002948000029460000294400002942000029400000293e0000293c0000293a00002938000029360000293400002932000029300000292e0000292c0000292a00002928000029260000292400002922000029200000291e0000291c000028d48c0028c80b0028bc0b0028ba000028b8000028b6000028b4000028a80b00289c0b00289a000028980000289600002894000028880b0028860000288400002882000028800000287e0000287c0000287a00002878000028760000287400002872000028700000286e0000286c0000286a00002868000028660000286400002862000028600000285e0000285c0000285a00002858000028560000284a0b00283e0b00283c0000283a00002838000028360000283400002832000028300000282e0000282c0000282a00002828000028260000282400002822000028200000281e0000281c0000281a00002818000028160000280a0b00280800002806000028040000280200002800000027fe000027fc000027fa000027f8000027f6000027f4000027f2000027f0000027ee000027ec000027ea000027e8000027e6000027e4000027e2000027e0000027de000027dc000027da000027d8000027d6000027d4000027d2000027d0000027ce000027cc000027ca000027c8000027c6000027c4000027c2000027c0000027be000027bc000027ba000027b8000027b6000027b4000027b2000027b0000027ae000027ac000027aa000027a8000027a6000027a4000027a2000027a00000279e0000279c0000279a00002798000027960000279400002792000027900000278e0000278c0000278a000027880000278600002784000027820000278000
def hm_10 : ℕ := 0x320800003206000032040000320200003200000031fe000031fc000031fa000031f8000031f6000031f4000031f2000031f0000031ee000031ec000031ea000031e8000031e6000031e4000031e2000031e0000031de000031dc000031da000031d8000031d6000031d4000031d2000031d0000031ce000031cc000031ca000031c8000031c6000031c4000031c2000031c0000031be000031bc000031ba000031b8000031b6000031b4000031b2000031b0000031ae000031ac000031aa000031a8000031a6000031a4000031a2000031a00000319e0000319c0000319a00003198000031960000319400003192000031900000318e0000318c0000318a00003188000031860000318400003182000031800000317e0000317c0000317a00003178000031760000317400003172000031700000316e0000316c0000316a00003168000031660000316400003162000031600000315e0000315c0000315a00003158000031560000315400003152000031500000314e0000314c0000314a00003148000031460000314400003142000031400000313e0000313c0000313a00003138000031360000313400003132000031300000312e0000312c0000312a00003128000031260000312400003122000031200000311e0000311c0000311a00003118000031160000311400003112000031100000310e0000310c0000310a0000310800003106000031040000310200003100000030fe000030fc000030fa000030f8000030f6000030f4000030f2000030f0000030ee000030ec000030ea000030e8000030e6000030e4000030e2000030e0000030de000030dc000030da000030d8000030d6000030d4000030d2000030d0000030ce000030cc000030ca000030c8000030c6000030c4000030c2000030c0000030be000030bc000030ba000030b8000030b6000030b4000030b2000030b0000030ae000030ac000030aa000030a8000030a6000030a4000030a2000030a00000309e0000309c0000309a00003098000030960000309400003092000030900000308e0000308c0000308a00003088000030860000308400003082000030800000307e0000307c0000307a000030780000307600003074000030720000302a8c002fe28c002fd60b002f8e8c002f468c002f4400002f4200002f4000002f3e00002f3c00002f3a00002f3800002f3600002f3400002f3200002f3000002f2e00002f2c00002f2a00002f2800002f2600002ede8c002edc00002eda00002ed800002e908c002e8e00002e8c00002e8a00002e8800002e8600002e8400002e8200002e8000002e7e00002e7c00002e7a00002e7800002e7600002e7400002e7200002e7000002e6e00002e6c00002e6a00002e6800002e6600002e6400002e6200002e6000002e5e00002e5c00002e5a00002e5800002e5600002e5400002e5200002e5000002e4e00002e4c00002e4a00002e4800002e4600002e4400002e4200002e4000002e3e00002e3c00002e3a00002e3800002e3600002e3400002e3200002e3000002e2e00002e2c00002e2a00002e2800002e2600002e2400002e2200002e2000002e1e00002e1c00002e1a00002e1800002e1600002e1400002e1200002e1000002e0e00002e0c00002e0a00002e0800002e0600002e0400002e0200002e0000002dfe00002dfc00002db48c002db200002db000002dae00002dac00002daa00002da800002da600002da400002da200002da000002d9e00002d9c00002d9a00002d9800002d9600002d9400002d9200002d9000002d8e00002d8c00002d8a00002d8800002d8600002d8400002d8200002d8000002d7e00002d7c00002d7a00002d7800002d7600002d7400002d7200002d7000002d6e00002d6c00002d6a00002d6800002d6600002d6400002d6200002d6000002d5e00002d5c00002d5a00002d5800002d5600002d5400002d5200002d5000002d4e00002d4c00002d4a00002d4800002d4600002d4400002d4200002d4000002d3e00002d3c00002d3a00002d3800002d3600002d3400002d3200002d3000002d2e00002d2c00002d2a00002d2800002d2600002d2400002d2200002d2000002d1e00002d1c00002d1a00002d1800002d1600002d1400002d1200002d1000002d0e00002d0c00002d0a00002d0800002d0600002d0400002d0200002d0000002cfe00002cfc00002cfa00002cf800002cf600002cf400002cf200002cf000002cee00002cec00002cea00002ce800002ce600002ce400002ce200002ce000002cde00002cdc00002cda00002cd800002cd600002cd400002cd200002cd000002cce00002ccc00002cca00002cc800002cc600002cc400002cc200002cc000002cbe00002cbc00002cba00002cb800002cb600002cb400002cb200002cb000002cae00002cac00002caa00002ca800002ca600002ca400002ca200002ca000002c9e00002c9c00002c9a00002c9800002c9600002c9400002c9200002c9000002c8e00002c8c00002c8a00002c8800002c8600002c8400002c8200002c8000002c7e00002c7c00002c7a00002c7800002c7600002c7400002c7200002c7000002c6e00002c6c00002c6a00002c6800002c6600002c6400002c6200002c6000002c5e00002c5c00002c5a00002c5800002c5600002c5400002c5200002c5000002c4e00002c4c00002c4a00002c4800002c4600002c4400002c4200002c4000002c3e00002c3c00002c3a00002c3800002c3600002c3400002c3200002c3000002c2e00002c2c00002c2a00002c2800002c2600002c2400002c2200002c2000002c1e00002c1c00002c1a00002c1800002c1600
def hm_11 : ℕ := 0x36300000362e0000362c0000362a00003628000036260000362400003622000036200000361e0000361c0000361a00003618000036160000361400003612000036100000360e0000360c0000360a0000360800003606000036040000360200003600000035fe000035fc000035fa000035f8000035f6000035f4000035f2000035f0000035ee000035ec000035ea000035e8000035e6000035e4000035e2000035e0000035de000035dc000035da000035d8000035d6000035d4000035d2000035d0000035ce000035cc000035ca000035c8000035c6000035c4000035c2000035c0000035be000035bc000035ba000035b8000035b6000035b4000035b2000035b0000035ae000035ac000035aa000035a8000035a6000035a4000035a2000035a00000359e0000359c0000359a00003598000035960000359400003592000035900000358e0000358c0000358a00003588000035860000358400003582000035800000357e0000357c0000357a00003578000035760000357400003572000035700000356e0000356c0000356a00003568000035660000356400003562000035600000355e0000355c0000355a00003558000035560000355400003552000035500000354e0000354c0000354a00003548000035460000354400003542000035400000353e0000353c0000353a00003538000035360000353400003532000035300000352e0000352c0000352a00003528000035260000352400003522000035200000351e0000351c0000351a00003518000035160000351400003512000035100000350e0000350c0000350a0000350800003506000035040000350200003500000034fe000034fc000034fa000034f8000034f6000034f4000034f2000034f0000034ee000034ec000034ea000034e8000034e6000034e4000034e2000034e0000034c0d50034be000034bc000034ba000034b8000034b6000034b4000034b2000034b0000034ae000034ac000034aa000034a8000034a6000034a4000034a2000034a00000349e0000349c0000349a00003498000034960000349400003492000034900000348e0000348c0000348a00003488000034860000348400003482000034800000347e0000347c0000347a00003478000034760000347400003472000034700000346e0000346c0000346a00003468000034660000346400003462000034600000345e0000345c0000345a00003458000034560000345400003452000034500000344e0000344c0000344a00003448000034460000344400003442000034400000343e0000343c0000343a00003438000034360000343400003432000034300000342e0000342c0000342a00003428000034260000342400003422000034200000341e0000341c0000341a00003418000034160000341400003412000034100000340e0000340c0000340a0000340800003406000034040000340200003400000033fe000033fc000033fa000033f8000033f6000033f4000033f2000033f0000033ee000033ec000033ea000033e8000033e6000033e4000033e2000033e0000033de000033dc000033da000033d8000033d6000033d4000033d2000033d0000033ce000033cc000033ca000033c8000033c6000033c4000033c2000033c0000033be000033bc000033ba000033b8000033b6000033b4000033b2000033b0000033ae000033ac000033aa000033a8000033a6000033a4000033a2000033a00000339e0000339c0000339a00003398000033960000339400003392000033900000338e0000338c0000338a00003388000033860000338400003382000033800000337e0000337c0000337a00003378000033760000337400003372000033700000336e0000336c0000336a00003368000033660000336400003362000033600000335e0000335c0000335a00003358000033560000335400003352000033500000334e0000334c0000334a00003348000033460000334400003342000033400000333e0000333c0000333a00003338000033360000333400003332000033300000332e0000332c0000332a00003328000033260000332400003322000033200000331e0000331c0000331a00003318000033160000331400003312000033100000330e0000330c0000330a0000330800003306000033040000330200003300000032fe000032fc000032f0130032ee000032ec000032ea000032e8000032e6000032e4000032e2000032e0000032de000032dc000032da000032d8000032d6000032d4000032d2000032d0000032ce000032cc000032ca000032c8000032c6000032c4000032c2000032c0000032be000032bc000032ba000032b8000032b6000032b4000032b2000032b0000032ae000032ac000032aa000032a8000032a6000032a4000032a2000032a00000329e0000329c0000329a00003298000032960000329400003292000032900000328e0000328c0000328a00003288000032860000328400003282000032800000327e0000327c0000327a00003278000032760000327400003272000032700000326e0000326c0000326a00003268000032660000326400003262000032600000325e0000325c0000325a00003258000032560000325400003252000032500000324e0000324c0000324a00003248000032460000324400003242000032400000323e0000323c0000323a00003238000032360000323400003232000032300000322e0000322c0000322a00003228000032260000322400003222000032200000321e0000321c0000321a00003218000032160000321400003212000032100000320e0000320c0000320a00
def hm_12 : ℕ := 0x3c0603003bfa03003bee03003be203003bd603003bca03003bbe03003bb203003ba603003b9a03003b8e03003b8203003b7603003b7400003b7200003b7000003b6e00003b6c00003b6a00003b6800003b6600003b6400003b6200003b6000003b5e00003b5c00003b5a00003b5800003b5600003b5400003b5200003b5000003b4e00003b4c00003b4a00003b4800003b4600003b4400003b4200003b4000003b3e00003b3c00003b3a00003b3800003b3600003b3400003b3200003b3000003b2e00003b2c00003b2a00003b2800003b2600003b2400003b2200003b2000003b1e00003b1c00003b1a00003b1800003b1600003b1400003b1200003b1000003b0e00003b0c00003b0a00003b0800003b0600003b0400003b0200003b0000003afe00003afc00003afa00003af800003af600003af400003af200003af000003aee00003aec00003aea00003ae800003ae600003ae400003ae200003ae000003ade00003adc00003ada00003ad800003ad600003ad400003ad200003ad000003ace00003acc00003aca00003ac800003ac600003ac400003ac200003ac000003abe00003abc00003aba00003ab800003ab600003ab400003ab200003ab000003aae00003aac00003aaa00003aa800003aa600003aa400003aa200003aa000003a9e00003a9c00003a9a00003a9800003a9600003a9400003a9200003a9000003a8e00003a8c00003a8a00003a8800003a8600003a8400003a8200003a8000003a7e00003a7c00003a7a00003a7800003a7600003a7400003a7200003a7000003a6e00003a6c00003a6a00003a6800003a6600003a6400003a6200003a6000003a5e00003a5c00003a5a00003a5800003a5600003a5400003a5200003a5000003a4e00003a4c00003a4a00003a4800003a4600003a4400003a4200003a4000003a3e00003a3c00003a3a00003a3800003a3600003a3400003a3200003a3000003a2e00003a2c00003a2a00003a2800003a2600003a2400003a2200003a2000003a1e00003a1c00003a1a00003a1800003a1600003a1400003a1200003a1000003a0e00003a0c00003a0a00003a0800003a0600003a0400003a0200003a00000039fe000039fc000039fa000039f8000039f6000039f4000039f2000039f0000039ee000039ec000039ea000039e8000039e6000039e4000039e2000039e0000039de000039dc000039da000039d8000039d6000039d4000039d2000039d0000039ce000039cc000039ca000039c8000039c6000039c4000039c2000039c0000039be000039bc000039ba000039b8000039b6000039b4000039b2000039b0000039ae000039ac000039aa000039a8000039a6000039a4000039a2000039a00000399e0000399c0000399a00003998000039960000399400003992000039900000398e0000398c0000398a00003988000039860000398400003982000039800000397e0000397c0000397a00003978000039760000397400003972000039700000396e0000396c0000396a00003968000039660000396400003962000039600000395e0000395c0000395a00003958000039560000395400003952000039500000394e0000394c0000394a00003948000039460000394400003942000039400000393e0000393c0000393a00003938000039360000393400003932000039300000392e0000392c0000392a000039280000392600003924000038dcd4003894d40038920000389000003848d4003800d40037fe000037fc000037fa000037f8000037f6000037f4000037f2000037f0000037ee000037ec000037ea000037e8000037e6000037e4000037e2000037e0000037de000037dc000037da00003792d40037900000378e0000378c0000378a00003788000037860000378400003782000037800000377e0000377c0000377a00003778000037760000377400003772000037700000376e0000376c0000376a00003768000037660000376400003762000037600000375e0000375c0000375a00003758000037560000375400003752000037500000374e0000374c0000374a00003748000037460000374400003742000037400000373e0000373c0000373a00003738000037360000373400003732000037300000372e0000372c0000372a00003728000037260000372400003722000037200000371e0000371c0000371a00003718000037160000371400003712000037100000370e0000370c0000370a0000370800003706000037040000370200003700000036fe000036fc000036fa000036f8000036f6000036f4000036f2000036f0000036ee000036ec000036ea000036e8000036e6000036e4000036e2000036e0000036de000036dc000036da000036d8000036d6000036d4000036d2000036d0000036ce000036cc000036ca000036c8000036c6000036c4000036c2000036c0000036be000036bc000036ba000036b8000036b6000036b4000036b2000036b0000036ae000036ac000036aa000036a8000036a6000036a4000036a2000036a00000369e0000369c0000369a00003698000036960000369400003692000036900000368e0000368c0000368a00003688000036860000368400003682000036800000367e0000367c0000367a00003678000036760000367400003672000036700000366e0000366c0000366a00003668000036660000366400003662000036600000365e0000365c0000365a00003658000036560000365400003652000036500000364e0000364c0000364a00003648000036460000364400003642000036400000363e0000363c0000363a0000363800003636000036340000363200
def hm_13 : ℕ := 0x5b0e03005b0203005aba44005aae03005aa203005a9603005a8a03005a7e03005a7203005a6603005a5a03005a4e03005a4203005a3603005a2a03005a1e03005a1203005a06030059fa030059ee030059a68400595e84005916840058ce840058868400583e840057f6840057ae840057668400571e8400571213005706030056fa130056ee130056e2030056d6030056ca030056be030056b2030056a60300569a0300568e030056820300563a840055f2c40055aa440055624400551a440054d24400548a84005442440054362300542a1300541e1300541203005406030053fa030053ee030053e2030053d6130053ca030053be030053b2030053a60300539a0300538e030053820300533a840052f2440052e6130052da030052ce030052c2130052b6030052aa0300529e03005292030052860300527a0300526e13005262030052560300524a0300523e03005232030052260300521a0300520e03005202030051f6030051ea030051de030051d2030051c6030051ba030051ae030051a2030051960300518a0300517e03005172030051660300515a0300514e03005142030051362300512a0300511e03005112030050ca440050be230050b2130050a60300509a0300508e03005082030050761300506a0300505e03005052030050460300503a0300502e03005022030050160300500a03004ffe03004ff203004fe603004fda03004fce03004fc203004fb603004faa03004f9e03004f9213004f8603004f7a03004f6e03004f6203004f5603004f4a03004f3e03004f3203004f2603004f1a03004f0e03004f0203004ef603004eea03004ede03004ed203004ec603004eba03004eae03004ea203004e9603004e8a03004e7e03004e7203004e660b004e5a0b004e12cc004dca44004d8244004d3a44004d2e0b004d220b004d160b004d0a03004cfe0b004cf203004ce603004cda03004c9244004c860b004c7a0b004c6e0b004c6203004c5603004c4a0b004c3e03004c3203004c2603004c1a03004c0e03004c0203004bf603004bea03004bde03004bd203004bc603004bba03004bae03004ba203004b9603004b8a03004b7e03004b7203004b2a44004b1e23004b120b004b0603004afa03004aee03004ae203004a9a44004a8e23004a820b004a760b004a6a03004a5e03004a5203004a4603004a3a03004a2e03004a220b004a1603004a0a030049fe030049f2030049e6030049da030049ce030049c2030049b6030049aa0300499e03004992030049860300497a0300496e03004962030049560300494a0300493e03004932030049260300491a0300490e03004902030048f6030048ea030048de0b0048d2030048c6030048ba030048ae030048a2030048960300488a0300487e03004872030048660300485a0300484e03004842030048360300482a0300481e0300481203004806030047fa030047ee030047e2030047d6030047ca030047be030047b2030047a60300479a0300478e03004782030047760300476a0300475e03004752030047460300473a0300472e03004722230047160300470a030046fe030046f2030046e6030046da030046ce030046c2030046b6030046aa0300469e03004692030046860300467a2300466e03004662030046560300464a0300463e03004632030046260300461a0300460e03004602030045f6030045ea030045de030045d2030045c6030045ba030045ae030045a2030045960300458a0300457e03004572030045660300455a0300454e03004542030045360300452a0300451e0300451203004506030044fa030044ee030044e2030044d6030044ca030044be030044b2030044a60300449a0300448e03004482030044760300446a0300445e03004452030044460300443a0300442e03004422030044160300440a030043fe030043f2030043e6030043da030043ce030043c2030043b6030043aa0300439e030043921b0043860300437a0300436e23004362030043560300434a0300433e03004332030043260300431a0300430e03004302030042f6030042ea030042de030042d2030042c6030042ba030042ae030042a2030042960300428a0300427e03004272030042660300425a0300424e03004242030042360300422a0300421e0300421203004206030041fa0b0041ee0b0041e2030041d6030041ca030041be030041b2030041a60300419a0300418e030041820b0041760300416a0300415e03004152030041460300413a0300412e03004122030041160300410a030040fe030040f2030040e6030040da030040ce030040c2030040b6030040aa0300409e03004092030040860300407a0300406e03004062030040560300404a0300403e03004032030040260300401a0300400e0300400203003ff603003fea03003fde03003fd203003fc603003fba03003fae03003fa203003f9603003f8a03003f7e03003f7203003f6603003f5a03003f4e03003f4203003f3603003f2a03003f1e03003f1203003f0603003efa03003eee03003ee21b003e9a44003e8e23003e821b003e7603003e6a03003e5e03003e5203003e4603003e3a03003e2e03003e2203003e1603003e0a03003dfe03003df203003de603003dda03003dce03003dc203003db603003daa1b003d9e03003d9203003d8603003d7a03003d6e03003d6203003d5603003d4a03003d3e03003d3203003d2603003d1a03003d0e03003d0203003cf603003cea03003cde03003cd203003cc603003cba03003cae03003ca203003c9603003c8a03003c7e03003c7203003c6603003c5a03003c4e03003c4203003c3603003c2a03003c1e03003c1203
def hm_14 : ℕ := 0x627e4500625e4500623e4500621e450061fe450061de4500619644006176450061564500610e440060c64400607e4400603644005feec4005fa6c4005f5ec4005f1644005ecf04005e8644005e3e44005df644005daec4005d6644005d1e44005cd644005cca03005cbe03005cb203005ca603005c9a03005c8e03005c8203005c7603005c6a03005c5e03005c5203005c4603005c3a03005c2e03005be644005b9e44005b5644005b4a03005b3e03005b3203005b2603005b1a03
def hmChunk (q : ℕ) : ℕ := if q = 0 then hm_0 else if q = 1 then hm_1 else if q = 2 then hm_2 else if q = 3 then hm_3 else if q = 4 then hm_4 else if q = 5 then hm_5 else if q = 6 then hm_6 else if q = 7 then hm_7 else if q = 8 then hm_8 else if q = 9 then hm_9 else if q = 10 then hm_10 else if q = 11 then hm_11 else if q = 12 then hm_12 else if q = 13 then hm_13 else if q = 14 then hm_14 else 0
def hmAt (i : ℕ) : ℕ := Nat.land (hmChunk (i / 512) / 2 ^ (32 * (i % 512))) 0xffffffff
def hw_0 : ℕ := 0xc00282850d4c000f7620c5c0014a090c6c0006a090d4c00301890d4c00303050d2c00302850d48000b2850d4c000f885603c003f285603c00002856036000f3450d26000f345483600001c5283c000f7610c6c000f7610c6c00003e4443c0000fc5283c0000024243c000f6f00c5c000f6f00c5c000f6f00c5c00009cf443c00280ca1548000b0ca154c000f846603c003f0c6311c00000c6311c0028283154c00282831548000b283154c000f843606c003f243506c0000243506c0030283154c0030283154c0030303152c00302831548000b283154c000f883605c003f183311c00001833116000f3431526000f4c3605600002c3305c000f762143c000f762143c00003e2143c0000fca143c000000a143c000f6f0143c000f6f0143c0028243194c0030243194c00302431948000b243194c000f843606c003f143312c0000143312c000f761183c000fa03191c000fa03191c000fa03191c000f603885c000f6038856000f343885c000f762143c00003e2143c000f605883c000f606843c000f6f0143c000f6f0143c00009cf0d1c000f143a12c000fa050d2c000f0c5a12c000f485a036000f345883c000f745883c00003c5883c000f446a03c000f6f00c5c000f6f00c56001b4cc0c56000f2d4843600001cc843c000f6f00c5c000f6f00c5c00003d4843c0000fd4243c0000014243400005c7243400003cb0c540000fc70c5400000070c5c00005cf843c00009cf0d1c0000fcf0c5c000000f843c000003f243c0000000243c000f0c6a11c000f6f01436001734a1436000f352143600001ca143c000f6f0143c000f6f0143c00003d2143c0000fca143c000000a143600173491836000f351183600001c9183c000f761183c000f761183c00003d1183c0000fc9183c0000009183c000f6f00c5c000f6c5c03c000f6f00c5c000f6f00c5c00009cf443c000f6f0143c000f761183c00009cf443200009cf343c00009dd3c3c0000fcf5c3c000000f5c3c00241890d8c000c8850d8800078850d8c000f885603c003f14360ac000014360ac00303050d2c00223050d8c00242850d8c00240ca158800070ca158c000f846603c003f0c6509c00000c6509c001890314ac000a90315880007883158c000f883158c003f14350ac000014350ac0024283158c0024283158c0022303158c003028315880007283158c000f883158c003f183509c00001835096001734314a6000f343152600001c3509c000f762143c000f762143c00003e2143c0000fc6243c0000022143c000f6f0143c0009903198c0024243198c003024319880007243198c000f843198c003f14350ac000014350ac000f761183c000f143898c000f843198c000f143898c000f843198c000fa031916000f343191c000f762143c00003e2143c000f143898c000f8850d8c000f0c5898c000f8850d86000f345883c000f761183c00003e8143c000f8460d8c000f6f0143c000f6f0143600272cc0d16000f2d4843600002cc143c000f6f0143c000f6f0143c00003d8143c0000fcc143c000000c143400003cb143400003c70d140000fc70c9400000070c9c00005cf843c00009cf0d1c0000fcf143c000000f143c000003f143c00000001436000f3521436000f346843600001c6243c000f6f0143c000f6f0143c00003d2143c0000fd2143c00000121436000f3511836000f345883600001c5283c000f761183c000f761183c00003d1183c0000fd1183c0000011183c000f6c5c03c000f6f0143c00009cf443c00005ed3c3c0030283154c00302431948000b243194c000f843198c003f243194c0000243194c0027743285c000f843198c000f603885c000f183858c000f843198c000f1838586000f343885c000f7620c5c00003e20c5c000f0c6858c000f6f00c56001734a0c56000f3520c5600001ca0c5c000f6f00c5c000f6f00c5c00003d20c5c0000fca0c5c000000a0c5600173460c96000f3460d1600001c60c9c000f6f00c5c000f6f00c5c00003d20c5c0000fd20c5c00000120c5600173431896000f343885600001c3285c000f743885c000f743885c00003c3885c0000fc3285c0000003285c000f6f00c5c000f6f00c5c00009cf0d1c000f603846c000f143898c000f143898c000f0c5898600173490c66000f3510c6600001c90c6c000f7610c6c000f7610c6c00003d10c6c0000fc90c6c00000090c6600173450ca6000f3450d2600001c50cac000f7610c6c000f7610c6c00003d10c6c0000fd10c6c00000110c66001734314a6000f343846600001c3246c000f743846c000f743846c00003c3846c0000fc3246c0000003246c000f7610c6c001b1439220000000000000000000000c500f443c22c400f443c22c300f443c22c001b243906c000f6038856000f343885c000f762143c00003e2143c0017a09183c0017a09183c000f468183c000f468183c000f603885c000f6038856000f343885c000f762143c00003e2143c000f468183c000f605883c000f606843c000fa11183c000fa111836000f351183c000f6f0143c00003d8143400003cb0c5c00005cf843c0000fcf143c000000f143c000f443a06c0017285a03c000f485a03c000f485a036000f345883c000f745883c00003c5883c000f446a03c000f6038856000f343885c000f6f00c5c00003d2843c000f605883c000f485a036000f345883c000f6f00c5c00003d4843c000f446a036000f2d4843c000f6f00c5c00003d4843400003cb0c5c00005cf843c0000fcf0c5c000000f843c000f446a03c000f443a06c000f483a056000f4c3a05c000f6f0143c00003d21436000f352143c000f6f0143c00003d2143c000f443a066000f351183c000f761183c00003d1183400003c7443c00005cf843c0000fcf443c000000f443200003d7343200005cf34320000fcf1c32000000f1c3c00003db5e1c60003eb9d1c20003db5e1c40003eb9d1c30003eb9d1c00009dd3c3c0000fcf5c3c000000f5c3c000003f3c3c00000003c3c0017c05283c000f485a03c000f152a03c000f4831686000f346843c000f6f0143c00003d2143c000f4431a86000f345883c000f761183c00003d1183400003cb143c00005cf843c0000fcf143c000000f143c000f483a05c000f4431a86000f343885c000f743885c00003c3885400003cb0c5c00005cf0e1c0000fcf0c5c000000f0c5c201d3e2143c000f6c5c03c201d3e2143c00009cf443c000f6f0143c000f6f0143c000f6f0143c00009cf443c000f761183c00009cf603200009cf343c00009dd3c3c0000fcf5c3c000000f5c3c0000acf485c0000acf446c20005ed3c3000003eb5d5000003d7ad50000000f5cb000005cfad5000009cf6d50000000f5cb0000003f3c7000000003c7000003db5e5060003eb9d5020003db5e5040003eb9d5010007bab87000009db3d50000000f5cb000005eb3d50000000f5cb0000003f3c7000000003c700000000fc7000000000070000000000000000000000000000000000000000000000000000000c00009cf75b00000000000000000000000000000000000000000000c00009cf757c00009cf74f000000000000000000000000000000000c40005cfb6bc2000d4f6cfcf000ad7d570000000000000000000000c30005cfb6bc2000d4f6cfcd000ad7d57cb0003dee9e00000000000c000001b3d7c600002b3e7c200001b3d7c400002b3e7c10000367ae00000000000cb0005cfeaec6000cd73edc5000cd73edc4000cd73edc3000cd73ed00000000000c7000cd73edc60005f33edc5000cd73edc4000cd73edc3000cd73edc000002b5cfc000003f5cfc00000005cfc0000cd7b4f00000000000c60006cfd67c50003dbd67c4000d5b9cfc3000d5b9cfc0000017acfc000003f3d7c00000009cfc0000000fcfc000000000fc000000003f
def hw_1 : ℕ := 0xc00305090c68000b5090c6c000fc11183c003f443306c0000443306c00304850ccc00301910ccc00188850ccc0012a050ccc0012a050ccc00304850ccc00304850cc8000b4850ccc000fc11183c003f485303c0000485303c00188460ccc0011a060ccc0011a060ccc00304460ccc001b843306c0017a03285c0017c03285c000f6211836000f361183c000f762143c00003e2143c000f468183c000f468183c000cc110c6800078910ccc000fc11183c003f443306c0000443306c00281520ccc00281520cc8000b9110c6c000fc11183c003f443306c0000443306c00281910cc8000b3110c6c000fa11183c003f503285c00005032856000f3510c66000f351183600001c3285c000f6f0143c000f6f0143c00003d2143c0000fd2143c00000121438000b4850ccc000fa11183c003f485303c00004853038000b4460ccc000fa12143c003f446303c0000446303400003cb143400003cb0c540000fc70c5400000070c5c00006cf143c0000acf143c0000fcf143c000000f143c000003f143c0000000143c00284850ccc00284850ccc00285050cac00281910ccc00282540c6c000ca110c6c00188850ccc00188850cc8000b8850ccc000fa03485c003f243506c0000243506c00189050cac00188850ccc00277460c9c00246090c60000000000000000000000c6006a090e4c20142850d8c40282850e4c10189062b0c00246090c6c00285090c68000b5090c60000000000000000000000c600fa031a1c200f443198c400f0c5a22c101e286c24c003f14350ac000014350ac00285090c6c00221580ccc00281910ccc00281910ccc00189090c6c00189090c68000b9090c6c000f858183c003f14350ac000014350ac0014a090c6c00283110c6c00303110c6c0014a090c68000b9090c6c000fa03485c003f14350ac000014350ac0014a090c68000b5090c6c000fa03485c003f303485c0000303485600173490c66000f343485600001c34850000000000000000000000c600fb431a1c200f7460d1c400fb450e2c101ee862a4c002774a143c00003d2143c0000fca143c000000a143c00284850ccc00281910ccc00188850ccc0006a110ccc0012a050ccc0012a050cc8000b8850ccc000fa05483c003f0c550ac00000c550ac0012a050cc8000b4850ccc000fa05483c003f285503c0000285503c00188460ccc0005a120ccc0011a060ccc0011a060cc8000b4460ccc000fa06443c003f246503c0000246503c001b84318cc000fa03485c00306050cac00226050cc800076050cac000fa03485c003f243506c0000243506600173450ca6000f343485600001c3485c000f762143c000f762143c00003e2143c0000fc6443c0000022143c000fa03485c0014c090c680007c090c6c000fc03485c003f44318cc000044318cc00285090c6c00285090c68000b5090c6c000fc03485c003f14350ac000014350ac00285090c68000b5090c6c000fa03485c003f303485c0000303485600173490c66000f343485600001c3485c000f762143c000f762143c00003e2143c0000fca143c000000a143c00284850ccc00284850cc8000b4850ccc000fc05483c003f0c550ac00000c550a8000b4850ccc000fa05483c003f285503c0000285503c00284460cc8000b4460ccc000fa06443c003f246503c0000246503c000f6f0143600173490c66000f351183600001c9183c000f6f0143c000f6f0143c00003d8143c0000fd8143c0000018143400003cb143400003cb0c540000fc70c5400000070c5c00006cf143c00009cf443c0000fcf143c000000f143c000003f143c0000000143c00221580ccc00301910ccc00226050ccc00221580ccc00281910ccc00301910ccc00301910cc8000b8850ccc000f885603c003f0c560ac00000c560a8000b4850ccc000f885603c003f4850ccc00004850ccc00281520ccc00301520cc8000b4460ccc000f846603c003f4460ccc00004460ccc000f843606c000f843606c00284850cc8000b4850ccc000f843606c003f0c560ac0000843606c00285050cac00285050ca8000b5050cac000f843606c003f14360ac000014360ac00284850cc8000b5050cac000fa03485c003f303485c0000303485600173450ca6000f343485600001c3285c000f7620c5c000f7620c5c00003c6443c0000fc6243c0000006243c00305090c6c00305090c6c00304850ccc00304850cc8000b4850ccc000f885603c003f4850ccc00004850ccc00304460cc8000b4460ccc000f846603c003f4460ccc00004460cc600173450ca6000f345483600001c5283c000f6f00c5c000f6f00c5c00003e4443c0000fd4243c0000014243c00280d214cc00300d214c80007c0a143c000f846603c003f0c6509c00000c6509c000f843606c002848314cc002848314c8000b48314cc000f843606c003f443306c00004433068000b48314cc000f883605c003f283505c0000283505c003048314cc003048314c8000b48314cc000f883605c003f183509c0000183509c003048c143c003048c14380007c0a143c000f846603c003f0c6509c00000c65096001734314a6000f4c3605600002c3305c000f6f0143c000f6f0143c00003d2143c0000fd2143c0000012143c002844318c8000b44318cc000f843606c003f243506c0000243506c003044318c8000b44318cc000f843606c003f14350ac000014350ac003044c18380007c09183c000f885603c003f0c550ac00000c550ac001b14390ac0017a03189c0017c03189c000f6038856000f343885c000f762143c00003e2143c0017a03189c000f468183c000f468183c000f6038856000f343885c000f762143c00003e2143c000f468183c000f605883c000f606843c000f603885c000f6038856000f343885c000f6f0143c00003d2143c000f605883c000f6068436000f351183c000f6f0143c00003d8143400003cb0c5c00005cf843c0000fcf143c000000f143c000f485a03c000f446a03c000f443a06c000f485a036000f345883c000f6f00c5c00003d4843c000f446a03c000f443a06c000f483a056000f4c3a05c000f6f0143c00003d2143c000f443a06c000f6f00c5c000f6c5c036001b4cc0c56000f2d4843600001cc443c000f6f00c5c000f6f00c5c00003e4443c0000fcc443c000000c443400003c7443400003cb0c540000fc70c5400000070c5c00005cf843c00009cf443c0000fcf443c000000f443c000003f443c00000004436001734a1436000f352143600001ca143c000f6f0143c000f6f0143c00003d2143c0000fca143c000000a143600173491836000f351183600001c9183c000f761183c000f761183c00003d1183c0000fc9183c0000009183200005cf343200003d734320000fcf1c32000000f1c3200005cf343200009cf34320000fcf1c32000000f1c32000003f1c3200000001c3c00003dd5c3c60003ed9c3c50003ed9c3c40003ed9c3c30003ed9c3c00009dd3c3c0000fcf5c3c000000f5c3c00005ed3c3c0000fcf5c3c000000f5c3c000003f3c3c00000003c3c0000000fc3c0000000003c002d3d2143c0005a0a0d4c0006a090d4c002774a143c00282850d4c00282850d4c00282460d4c000f762143c0014a090c6800078890d4c000fa03485c003f243506c0000243506c00189090c6c00189090c68000b9090c6c000fa03485c003f243506c0000243506c00281890d4c000f762143c000f6f0143c000f6f0143c00009cf443c00281890d4c00281890d4c00281890d48000b2850d4c000f885603c003f285603c0000285603c0027745283c002814a0d48000b2460d4c000f846603c003f246603c0000246603c00282850d48000b2850d4c000f843606c003f243606c0000243606c00283050d2c00283050d28000b3050d2c000f843606c003f143294c0000143294
def hw_2 : ℕ := 0x173c3848000003c31810000f4621810000f1a80c10000f0e81810000f1a80c10000f6e40c1000173e80c1000003c58810000f4621810000fad40c1000173e80c1000003d40c1000003d70c1000003d70c100000fcf0c10000000f0c10000fad21410001b3c6841000003c68410000fad11810001b3c5881000003c5881000273d10c80002b3c6441000003d7841000009cf6c1000120cc901000120cc901000220cc501000060cc6010001b0c63010000f4839010003f483301000004833010001b0c63010000f8835010003f28350100000283501000270ca5010000f1836010003f183301000001833010000f883501000273c360100030183301000181833010002818330100030183301000181833010002448330100024483301000301833010003048330100024483301000274833010000fc060c10003f0cc181000000cc18100028183301000066033010002448330100024483301000274833010000f6060c10003f0d4181000000d4181000281833010001818330100012a0330100014883301000178833010000f8521810003f0d4181000000d418100030183301000274833010000f6060c10003f2940c1000002940c10002448330100030183301000301833010001b1833010000f0d81810003f0d8181000000d81810001b1833010000f1980c10003f1980c1000001980c1000300c63010001b0c63010000f0d81810003f0cc181000000cc1810000fa060c10000f4621810000f4a40c10000f1a80c10000f0e81810000f7431810000fb520c1000003d20c1000173f00c1000273d10c8000003c318100000fc318100000003181000282835010002428350100028183501000281835010002b1835010000f1980c10003f1980c1000001980c1000273d80c1000280c65010002b0c65010000f0d81810003f0cc181000000cc1810000f0e44810000f1a80c10000f7431810000f7620c1000005ca0c1000173e80c1000273c3448000003c318100000fc318100000003181000273c3448000273d80c100024183601000240c66010000f0c66010000f0c66010003f0d4281000000d42810000f0e44810000f1a244100017b432810000f7460c1000003c60c1000173e10c8000273c3601000003c348100000fc3281000000032810002b3c64410000f0e4481000273c36010000fa060c10000f4a40c10000f1a80c10000f0e81810000f1a80c10000f7620c1000173e80c1000003c31810000f0e81810000fb520c1000173e80c1000003d20c10000f7460c1000173f00c1000003c60c10000f743181000173c3a01000003c3181000273c34480002b3c6441000003d70c100018143302000244433020003014330200024443302000056033020002444330200028143302000181433020001484330200030143302000274433020000f6050c20003f2540c2000002540c200024443302000301433020001b1433020000f1580c20003f1580c2000001580c2000300c53020001b0c53020000f0d81420003f0cc142000000cc1420000f4640c20000f1680c20000f0e814200024243502000281435020002b1435020000f1580c20003f1580c2000001580c2000280c55020002b0c55020000f0d81420003f0cc142000000cc1420000f1680c2000273d10c8000240c56020000f0c56020000f0c56020003f0d4242000000d42420000f162442000273d10c80000f0e4442000273c34480000f4640c20000f1680c20000f1680c20000f0e81420000fb510c2000173e10c8000003d10c20000f7450c2000173e10c8000003c50c20000f743142000173c3848000003c3142000273d10c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d401818314cc001214330cc001224318cc00122450cc0000000000000000000000c001418324ccb03060618cc2003505318c20035091580000000000000000000000c001418324ac200360550ccb030306298c300a9038450000000000000000000000c0014183249c200360c445c300a8450e4d40183030c60000000000000000000000c00302850ccc2022509158c40188850e4c1003a143300000000000000000000000800132850cc820235091588400b8850e48300b8850e40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d401b143306c001714330ac400f1438a4c001714324a0000000000000000000000c001714328cc001b143306c001d143286c001b1432460000000000000000000000c400f143922c001d14318ac001d303183c001b3031430000000000000000000000c0017143289c001b143189c001b3030c5d401d3031830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c003f14330ac003f14330ac003f14328ac003f14324a0000000000000000000000c003f14330ac003f143306c003f143286c003f1432460000000000000000000000c003f14328ac003f14318ac003f303183c003f3031430000000000000000000000c003f143289c003f143189c003f3030c5d403f3031830000000000000000000000c000014330ac2000245614c4000143922c100050cc280000000000000000000000ca0121a8330c20120cc158c40282850e4c30282850e40000000000000000000000c60282850e4c200348c158c40282850e4c1006898330c20300cc158c00284850ccc00304850ccc00284850cc8000b4850cc0000000000000000000000c602b2431a4c500fa031a1c400fa031a1c300fa031a1c003f443306c0000443306c00226050ccc00304850ccc00305050cac001b843306c00304850ccc00304850ccc00284850cc8000b4850ccc0017c03285c003f443306c0000443306c00285050cac00284850cc600173450ca60017343285600001c32850000000000000000000000c600fb460e1c500fb460e1c400fb460e1c300fb460e1c002774a143c00005ca143c0000fca143c000000a1430000000000000000000000c60282850e4c200c483158c4005a0a0e4c1006a12330c203048314cc00284850ccc00284850cc8000b4850cc0000000000000000000000c602b2431a4c200f183611c400fa031a1c300fa031a1c003f443306c00004433060000000000000000000000c60282850e4c2018283154c4006a090e4c1028192330c00226050ccc00284850ccc00304850ccc00304850ccc00284850cc8000b4850cc0000000000000000000000c600fa031a1c200f183611c400fa031a1c101e18ac24c003f443306c0000443306c00285050cac00305050cac00285050cac00284850ccc00301910ccc00188850cc8000b8850ccc001b843306c003f0d1306c0000843306c0012a050ccc0014a050cac00188850cc8000b8850ccc000fa11183c003f0d1306c0000843306c0012a050ccc00189050cac00188850ccc00284850ccc00284850cc8000b4850ccc000fc11183c003f443306c0000443306c00285050cac00284850cc800076050cac000fa11183c003f443306c0000443306600173450ca6000f351183600001c32850000000000000000000000c600fb460e1c500fb431a1c400fb431a1c300fb431a1c0027746243c00003d2143c0000fd2143c0000012143c00246090c6c00305090c6c00305090c6c00301910ccc00301910ccc00189090c68000b9090c6c000f858183c003f0d1306c0000843306c0014a090c6c0014a090c6c0014c090c6
def hw_3 : ℕ := 0x2835010000318c6010000f883501000272835010000f4839010003f283501000002835010001b1833010000f1836010003f18330100000183301000273c36010001b0c63010000f0c66010003f0c6301000000c63010000f8835010000f1836010000fac3501000173c3a01000003c3501000273c36010002b3d2141000180c63010000c0c66010000c0c66010002214a501000272464810000f6031810003f603181000006031810002714a4810000f9034810003f303181000003031810001b0cc1810000f8854810003f285481000002854810000f9034810002b3d118100000000000000000000000000a14331002014245602040221439080102850cc01000121433100001818330100030183301000181833010001b183301000170ca1500003f0cc181000000cc181000181833010002448330100028183301000181833010001b1833010000f4460d00003f0cc181000000cc1810000c6031810002448330100024483301000304833010002448330100024483301000274833010000f6060c10003f0cc181000000cc181000283031810003030318100018303181000181833010000f8460d00000fa060c10002848330100024483301000274833010000fc060c10003f0cc181000000cc18100022503301000181833010000f6031810000f6060c10003f44a1810000044a1810000f7431810000f7460c1000003c60c10001b3c31500002b3c3150000003c318100000fc3181000000031810002848330100024483301000283031810001888330100014883301000178833010000f8521810003f0d4181000000d41810001830318100018183301000273d10d0000244833010001830318100022503301000283031810001b3031810000f6031810003f152281000001522810002818330100018183301000181833010001b1833010000f0d81810003f0d8181000000d81810001488330100030303181000303031810001b3031810000f8521810003f15228100000152281000301833010001b3031810000f6031810003f3120c1000003120c10000f7431810000fb520c1000005ca0c10001b3c3150000273d80c1000003c318100000fc31810000000318100022485301000128853010001288530100012885301000178852810000f0d81810003f0cc181000000cc18100012885301000274852810000f8940c10003f2940c1000002940c1000180c6301000300c6301000303060c1000274462810000f6060c10003f252181000002521810000f0e21500000fa060c10000f4621810000f7460c1000173e10d0000003c31810000fa031810000f0e81810000f4621810000f5220c10000f7620c1000173e80c1000003c31810000f0e81810000f4a40c10000f462181000273d10d000017ac91810000f9d80c1000003d80c1000173e80c1000273d80c1000003d118100000fc918100000009181000005cf0c1000003d70c100000fcf0c10000000f0c1000003d70c1000003d70c100000fcf0c10000000f0c10000003f0c1000000000c1000273c34500002428350100022303501000273d80c10002228550100022285501000280c6501000273c34500000f0e81810000f162481000273c3450000273c3450000273d80c1000003d70c10000c1836010000a8856010000a885601000272854810000f1980c10003f18c0c10000018c0c1000273d80c10000c0c6601000272464810000f8464810003f152281000001522810000f0e44810000f162481000273c36010000f1a80c100017ac52810000f6e40c1000005cc0c1000173e80c10002b3c5481000003c548100000fc528100000005281000273c3601000273d10d0000273d80c1000003d70c1000280c63010001b0c63010000f0c66010003f0c6301000000c63010000f0e25010000f1a244100017ac33010000f6e2141000005ca1410001b3e2141000273c3601000003c350100000fc330100000003301000273c36010002b3d21410000f1624810002b3d11810000fa060c10000f0e81810000fa031810000f4621810000f5220c10000f7620c1000173e80c1000003c31810000f4a40c10000f4621810000f5220c10000f1a80c10000f4a40c10000f1a80c10000f6e40c1000173e80c1000003c58810000f4468810000fad40c1000173e80c1000003d40c1000003d70c1000003d70c100000fcf0c10000000f0c10000f0c6a010000fad21410001b3e2141000003d21410000fad11810001b3e1181000003d1181000273c3450000273d10d0000273d80c1000273d80c1000003d70c10002b3d21410002b3d1181000003d7841000003d7ac1000009cf6c100000fcf5c1000000273c1000060cc6010000f1836010000318c6010000f0c6601000060cc601000060cc601000060cc601000060cc601000060cc6010001b0c63010000f1836010003f183301000001833010000318c6010000f1836010001b1833010000f1836010003f183301000001833010001b1833010000f1836010003f18330100000183301000273c36010001b0c63010000f0c66010003f0c6301000000c63010000f1836010000f1836010000fac3501000173c3a01000003c35010002b3c6441000140c6a010000c0c66010000c0c66010002214a5010002714a4810000f5038810003f50318100000503181000271522810000f9034810003f303181000003031810001b0cc1810000f8854810003f189481000008852810000f9034810002b3c54810001214330800030183301000121433080001818330100024483301000281833010003018330100030183301000181833010001b1833010000f4460c80003f0cc181000000cc1810002250330100030303181000301833010000f8460c800024483301000225033010002b5031810000fc060c10003f44a1810000044a1810002818330100028183301000244833010001830318100022503301000283031810001b3031810000f6060c10003f152281000001522810002818330100018183301000181833010001b1833010000f8521810003f0d4181000000d41810001488330100030303181000303031810001b3031810000f8521810003f15228100000152281000301833010001b3031810000f6060c10003f3060c1000003060c10000f7431810000f7460c1000003c60c10001b3c3150000273d10c8000003c318100000fc31810000000318100030183301000224853010001288530100012885301000178852810000f0d81810003f0cc181000000cc181000274852810000f1980c10003f18c0c10000018c0c1000300c6301000274462810000f8521810003f152281000001522810000f0e21480000fa060c10000f4621810000f4621810000f5220c10000f7460c1000173e10c8000003c31810000f1a80c10000f46218100017ac52810000fad40c1000003d40c1000173f00c1000273d10c8000003d118100000fc5281000000052810002428350100022303501000273c3448000281835010000a8855010000a885501000272854810000f1980c10003f18c0c10000018c0c1000273d80c1000280c6501000272464810000f8521810003f14a4810000014a4810000f0e44810000f162481000273c34480000f1a80c10000fac54810000f6e40c1000005cc0c1000173e80c10002b3c5481000003c548100000fc548100000005481000273c3448000273d10c8000273d80c1000003d70c1000221896010000f0e4481000240c66010001b0c63010000f0c66010003f0c6301000000c63010000f0e25010000f1a244100017ac33010000f6e2141000003e21410001b3e2141000273c3601000003c350100000fc3301000000033010002b3c64410000f1624810002b3c54810000f0e21480000fa060c10000fa060c10000f4621810000f5220c10000f7460c1
def hw_4 : ℕ := 0x271894810000f4858810003f485281000004852810002714a4810000f4468810003f446281000004462810000f1836010000f9034810000f483a010000f5038810000f5038810000fb43481000173c3a01000003c34810000f4858810000f4468810000fac5481000173f00c1000003c54810000318c6010000f0c6601000120cc901000120cc901000120cc901000060cc6010000318c6010000f4839010000a0d4901000060d4a01000060d4a01000060d4a010001b0c63010000f4839010003f2835010000028350100003194a010000f883501000272835010000f4839010003f28350100000283501000031983010000f1836010001b1833010000f1836010003f183301000001833010001b0c63010000f0c66010003f0c6301000000c63010000f8835010000f4839010000f4839010000f1836010000f0c66010000fac3501000173c3a01000003c3501000180c6301000140c6a010001214a9010000c0c66010000c0c66010000a152901000272464810000f6031810003f603181000006031810002214a5010002714a4810000f5038810003f503181000005031810001b0cc1810000f4858810003f485281000004852810000f6031810000f5038810000f48588100012143308000170ca148000121433080001818330100030183301000181833010001b1833010000f4460c80003f0cc181000000cc18100024483301000303031810000f8460c80000fc060c10000f7460c10001b3c3160000003c3181000181833010002448330100028183301000181833010001b1833010000f0d21480003f0d4181000000d41810000c6031810002448330100024483301000304833010002448330100024483301000274833010000f6060c10003f0d4181000000d4181000283031810003030318100018303181000181833010000f8521810000f8521810002848330100024483301000274833010000f8521810003f0d4181000000d418100022503301000181833010000f6031810000f6060c10003f252181000002521810000f7431810000f7460c1000003c60c10001b3c3160000273d10c8000003c318100000fc3181000000031810002250330100030303181000301833010000f0d818100024483301000225033010002b5031810000f8521810003f15228100000152281000224853010002248530100022485301000274852810000f0d81810003f0cc181000000cc181000300c63010000f0e21480000fa060c10000f4621810000f4621810000f7460c1000173e10c8000003c31810000f4621810000f0e81810000f0f01810000f4621810000f5220c10000fb520c1000173f00c1000003c31810000f4a40c10000f462181000003d70c1000003d70c100000fcf0c10000000f0c10002828350100024283501000223035010002828350100024283501000272835010000f8521810003f0d4181000000d41810001830318100028183501000273c3448000242835010001830318100022303501000223035010001b3031810000f6031810003f14a4810000014a4810002818350100028183501000281835010002b1835010000f0d81810003f0d8181000000d81810002428350100022303501000223035010001b3031810000f8521810003f14a4810000014a481000301835010001b3031810000f6031810003f3120c1000003120c10000f7431810000fb520c1000005ca0c10001b3c3160000273d80c1000003c318100000fc318100000003181000222855010000a8855010002228550100022285501000272854810000f0d81810003f0cc181000000cc18100022285501000272854810000f8940c10003f2940c1000002940c1000280c6501000300c650100022246501000272464810000f6060c10003f252181000002521810000f0e44810000f0e44810000f4621810000f7460c1000173e10c8000003c31810000f1624810000f0e81810000f1624810000f5220c10000f7620c1000173e80c1000003c31810000f0e81810000f4a40c10000f462181000273c344800017ac91810000f9d80c1000003d80c1000173e80c1000273d80c1000003d118100000fc918100000009181000005cf0c1000003d70c100000fcf0c10000000f0c1000003d70c1000003d70c100000fcf0c10000000f0c10000003f0c1000000000c100024183601000222856010001290528100014885281000178852810000f1980c10003f0d4281000000d4281000274852810000f1980c10003f18c0c10000018c0c1000240c6601000274462810000f8464810003f152281000001522810000f0e44810000f1624810000f0e44810000f1624810000f5220c10000f7460c1000173e10c8000003c34810000f1a80c10000f16248100017ac52810000fad40c1000003d40c1000173f00c1000273d10c8000003c548100000fc528100000005281000300c63010001b0c63010000f0c66010003f0c6301000000c63010000f0e25010000f0e25010000f4a21410000f1a24410000f0e250100017ac33010000fad2141000003d21410001b3e2141000273c3601000003c350100000fc3301000000033010000f4621810000f1624810000f0e81810000f0e21480000fa060c10000f4621810000f4621810000f7460c1000173c3848000003c31810000fa031810000f0e81810000f4621810000f5220c10000f7620c1000173e80c1000003c31810000f0e81810000f4a40c10000f4621810000f4621810000f5220c10000fb520c1000173f00c1000003c31810000f4a40c10000f4621810000f9d80c1000173e80c1000003d1181000003d70c1000003d70c100000fcf0c10000000f0c10000f1a80c10000f4468810000f1528810000f1b00c10000fad40c1000173f00c1000003c58810000f0c6a010000f0d29010000f1928410000fad2141000173c3a01000003c39010000f1528810000fad40c1000173e80c1000003d40c1000003d70c1000003d70c100000fcf0c10000000f0c10000fad21410001b3e2141000003d21410000fad11810001b3e1181000003d1181000003d7ac1000003d7ac100000fcf5c10000000f5c1000005cf6c1060009cfac1020005cf6c1040009cfac101000b9ed81000009cf6c100000fd73c1000000173c10000003f3c1000000003c100003198901000273d80c1000060ccc01000120cc901000180c69010002b0c65010000f183c010003f18350100000183501000220cc5010000c0c6c010002214a5010000f883501000273c3450000273c3450000273d80c10000f8835010000f903481000273c3450000273d80c1000003d70c10000318c6010000318c601000060cc601000270d42810000f0d48810003f0cc481000000cc4810000f191881000273d80c100005292a010000f152881000060cc601000060cc6010000c0c6601000120cca01000140c6a010000c0c66010000f0c66010000f1836010003f18360100000183601000220cc6010000c0c6601000060cc6010001214aa010002214a6010002214a6010002714a4810000f5038810003f303481000003034810000c1836010000f1836010000f903481000273034810000f5038810003f3034810000030348100017b432810000fb43481000005c3281000173c3a01000273c3601000003c348100000fc328100000003281000273c3601000271894810000f8854810003f28548100000285481000273d80c10002714a4810000f8464810003f246481000002464810000f8836010000f9034810000f8854810000fac5481000173e80c1000003c5481000273c3601000273d10d0000273d80c1000003d70c10000318c6010000f0c6601000120cc901000120cc901000120cc901000220cc501000060cc601000060cc601000060cc6010001b0c63010000f4839010003f283501
def hw_5 : ℕ := 0xcc181000300c63010001b3031810000f5220c10003f3120c1000003120c10000f7431810000fb520c1000003d20c1000173f00c1000273d10c8000003c318100000fc318100000003181000274852810000f4a40c10003f2940c1000002940c1000274462810000f4621810003f25218100000252181000005cf0c1000003d70c100000fcf0c10000000f0c1000003d70c1000003d70c100000fcf0c10000000f0c10000003f0c1000000000c10002828350100024283501000273c344800022303501000281835010002818350100028183501000223035010001b3031810000f8521810003f14a4810000014a481000273d80c1000222855010000a88550100022285501000272854810000f0d81810003f0cc181000000cc181000280c65010002828350100024283501000272835010000f0e44810003f0c6501000000e41810001830318100028183501000273c34480002428350100022303501000223035010001b3031810000f1624810003f14a4810000014a481000301835010001b3031810000f5220c10003f303181000003220c10000f7431810000f7620c1000005ca0c1000173e80c1000273c3448000003c318100000fc31810000000318100022285501000272854810000f4a40c10003f285481000002a40c1000272464810000f4621810003f24648100000262181000273c3448000273d80c1000003d70c10002418360100022285601000221896010000a885601000178852810000f1980c10003f0d4281000000d42810000c0c6601000281836010000c1836010000f1836010000f0e44810003f0c6601000000e4281000242836010002230360100006303601000273034810000f1624810003f2464810000016228100024183601000273034810000f5220c10003f3060c1000003060c100017b432810000f7460c1000003c60c1000173e10c8000273c3601000003c348100000fc328100000003281000274852810000f1a80c10003f18c0c10000018c0c1000274462810000f1624810003f14a48100000162281000273d10c8000280c6301000181833010003028350100024283501000272835010000f0e25010003f0c6301000000c630100030183301000272835010000f4a21410003f286441000002a21410001b1833010000f1a24410003f183301000001a22410001b0c63010000f0e25010003f0c6301000000c6301000273c36010001818330100024283501000223035010000f6031810000f4621810003f246481000002621810002b5031810000f1624810003f14a48100000162281000274852810000f0e81810003f0cc181000000cc1810000f0e21480000fa060c10000f4621810000f7460c1000173c3848000003c31810000fa031810000f0e81810000f4621810000f5220c10000f7620c1000173e80c1000003c31810000f0e81810000f4a40c10000f462181000273d10c800017ac91810000f9d80c1000003d80c1000173e80c1000273d80c1000003d118100000fc918100000009181000005cf0c1000003d70c100000fcf0c10000000f0c1000003d70c1000003d70c100000fcf0c10000000f0c10000003f0c1000000000c10000f1a80c10000f44688100017ac52810000fad40c1000003d40c1000173f00c1000273d10c8000003c588100000fc5281000000052810000f0c6a0100017ac33010000fad2141000003d2141000173c3a010002b3d2141000003c390100000fc330100000003301000273c3448000273d10c8000273d80c1000003d70c10002b3d21410002b3d1181000003eb5c1000003d7ac100000fcf5c10000000f5c1000003d7ac1000003d7ac100000fcf5c10000000f5c10000003f3c1000000003c1000005cf6c1060009cfac1020005cf6c1040009cfac101000b9ed82000009cf6c100000fd73c1000000173c1000009cf6c100000fcf5c1000000273c10000003f3c1000000003c100000000fc1000000000010000f0f01810000f0f01810000f0c6a0100003194a010000f0c6a01000052929010000f0c6a010000f0c6a010000f0c6a010000f0c6a010000f4468810000f7460c1000173c3a01000003c3181000031983010000548a9010000f0d29010000f0d29010000f1528810000318ca010000f0d48810000f183a01000060cca01000120cc9010000f183a010000f183a010000f4839010000f743181000173c3a01000003c31810000a0d4901000180c63010001b0c63010000f183a010003f183301000001833010000c0c6a01000220d4301000140c6a010000c0c6a010001b0c63010000f4839010003f48330100000283901000221523010000a152901000091929010000f183a010000fa031810000f4839010000f6031810000f743181000173c3a01000003c31810001214a9010001118a9010000f183a010000f5038810000318ca010000f4858810000f183a010000fa031810000f4839010000f6031810000f743181000173c3a01000003c31810000f5038810000f4858810000f4839010000f5038810000f5038810000f743181000173c3a01000003c31810000f4858810000f446881000003d70c1000003d70c100000fcf0c10000000f0c100003194c010000f0c6c010000f0c6c01000062684810000f162481000052a848100003198901000052929010000f0d2901000062529010002714a4810000f1528810003f14a4810000014a4810000f0d29010000f1528810000f5038810000fb520c1000173c3c01000003c3181000031a85010000318cc01000060ccc010001b0cc1810000f0d48810003f0cc181000000cc1810000f0d48810000f485881000052929010000f446881000060ccc01000120cc9010000f183c01000120cc901000180c69010002b0c65010000f183c010003f183501000001835010000c0c6c01000120cc901000140c6c010000c0c6c010002b0c65010000f4839010003f283501000002835010001214a9010001214a9010001118a9010000f183c010000f8835010000f4839010000f6031810000f743181000173c3c01000003c31810000a0d49010000c0c6c010000a1529010000f883501000273c3448000060d89010000a1529010002214a5010000a1529010002714a4810000f5038810003f30318100000303181000091929010000f183c010000f9034810001b3031810000f5038810003f303181000003031810000f7431810000f743181000003c3181000173c3c01000273d80c1000003c318100000fc3181000000031810000318cc010000f885481000272854810000f4858810003f28548100000285481000272464810000f4468810003f246481000002464810000f183c010000f8835010000f6031810000f743181000173c3c01000003c31810000f9034810000f4839010000f5038810000f5038810000f743181000173c3c01000003c31810000f4858810000f4858810000f4468810000fad1181000173e80c1000003d1181000003d70c1000003d70c100000fcf0c10000000f0c10000318c6010000318c601000060cc601000270d42810000f0d48810003f0cc481000000cc4810000f0d48810000f1918810000548aa010000f152881000060cc601000060cc6010000c0c6601000120cca01000140c6a010000c0c66010000f0c66010000f1836010003f183601000001836010001214aa010001118aa010000f1836010000f5038810000a0d4a010000c0c6601000060d4a010000a152a01000221542810000a152a01000271522810000f5038810003f3034810000030348100009192a010000f1836010000f903481000273034810000f5038810003f3034810000030348100017b432810000fb43481000005c3281000173c3a01000273c3601000003c348100000fc3281000000032810000318c6010000f885481
def hw_6 : ℕ := 0xfc318100000003181000221523010001214a9010001118a901000220d8301000140ca9010000c0d2901000170ca9010000f183a010003f183301000001833010001214a9010001118a9010001714a8810000f5038810003f503181000005031810000318ca01000120cc9010000a0d4901000060cca010000318ca010001b0cc1810000f4858810003f48528100000485281000180c6301000140c6a010001214a9010000f183a010000fa031810000f4839010000f6031810000f743181000173c3a01000003c31810000f5038810000f4858810001b3031810000f5038810003f303181000003031810000f7431810000f743181000003c3181000173c3a01000273d10c8000003c318100000fc318100000003181000172858810000f4858810003f48528100000285881000172468810000f4468810003f44628100000246881000005cf0c1000003d70c100000fcf0c10000000f0c1000003d70c1000003d70c100000fcf0c10000000f0c10000003f0c1000000000c100003194c0100003194c01000273c34480000331818100006268481000052a8481000031989010000529290100003198901000052929010000c0d29010000f0d81810000f0d29010003f0ca501000000ca50100006252901000052929010002714a4810000f1528810003f14a4810000014a481000273d80c1000031a85010000318cc010000318cc010000a0d4901000060ccc010000318cc010001b0cc1810000f0d48810003f0cc181000000cc181000091929010000529290100003306c01000060ccc01000060ccc01000120cc901000060ccc01000220cc501000120cc901000180c69010002b0c65010000f183c010003f18350100000183501000220cc5010000c0c6c01000060ccc010000c0c6c010000c0c6c010002b0c65010000f4839010003f283501000002835010002214a5010001214a9010001118a901000180c69010002b0c65010000f183c010003f18350100000183501000120cc901000140c6c010000c0c6c010002b0c65010000f8835010003f283501000002835010001214a9010001214a9010001118a901000272464810000f6031810003f603181000006031810000f7431810000f743181000003c3181000173c3c01000273c3448000003c318100000fc3181000000031810000a0d49010000c0c6c01000273c34480000a152901000091929010000a0d89010000c0d29010000a1529010002714a4810000f9034810003f30318100000303181000273d80c10000318cc010000a0d4901000060ccc010001b0cc1810000f8854810003f285481000002854810000c0c6c010000f883501000273c34480000f9034810001b3031810000f5038810003f303181000003031810000f7431810000f743181000003c3181000173c3c01000273c3448000003c318100000fc318100000003181000272854810000f4858810003f28548100000285481000272464810000f4468810003f24648100000246481000273c3448000273d80c1000003d70c10000318c6010000318c6010000318c601000060cc601000060cc6010000318c601000270d42810000f0d48810003f0cc481000000cc48100005292a010000548aa0100003306601000060cc601000060cc601000140c6a010000c0c6601000060cc6010000c0c66010000c0c66010000f0c66010000f1836010003f183601000001836010002214a6010001214aa010001118aa01000120cca01000140c6a010000c0c66010000f0c66010000f1836010003f183601000001836010001214aa010001118aa010002714a4810000f5038810003f503281000005032810000a152a0100009192a010000a0d4a010000c0c66010000a152a01000271522810000f9034810003f30348100000303481000273c3601000060d8a010000318c601000060cc601000060cc601000270cc4810000f8854810003f189481000008852810000c0c66010000f1836010000f903481000273034810000f5038810003f3034810000030348100017b432810000fb43481000005c3281000173c3a01000273c3601000003c348100000fc328100000003281000271894810000f4858810003f485281000004852810002714a4810000f4468810003f44628100000446281000273d10c80000318c6010000318c60100003294901000120cc901000120cc901000220cc501000120cc901000060cc601000060cc6010000318c601000120cc901000120cc901000060cc6010000318c6010001b0c63010000f4839010003f48330100000483301000060d4a0100003194a010000a0d4901000060d4a010001b0c63010000f8835010003f2835010000028350100003198301000060d8301000060d8301000270ca5010000f1836010003f183301000001833010000a0d49010000f883501000272835010000f4839010003f283501000002835010001b1833010000f1836010003f183301000001833010001b0c63010000f0c66010003f0c6301000000c6301000273c3601000180c6301000140c6a010001214a901000180c6301000140c6a010001214a9010000c0c66010000a1529010000c0c66010002214a5010000c0d29010000a0d4901000272464810000f6031810003f603181000006031810002714a4810000f5038810003f503181000005031810001b0cc1810000f4858810003f4852810000048528100000000000000000000000000a14331002014245602040221439080102850cc020001214330800022143308000301833010001b183301000170ca1480003f0cc181000000cc1810001214330800018183301000244833010002818330100030183301000181833010001b1833010000f4460c80003f0cc181000000cc18100024483301000244833010003030318100030183301000181833010001b1833010000f8460c80003f0cc181000000cc1810001488330100030303181000304833010002448330100024483301000274833010000fc060c10003f0cc181000000cc18100022503301000181833010000f7431810000f7460c1000003c60c10001b3c31500002b3c3150000003c318100000fc318100000003181000281833010000c603181000244833010002448330100024483301000274833010000f6060c10003f0d4181000000d41810002830318100018303181000181833010002219130100028183301000181833010001b1833010000f8521810003f0d4181000000d41810000ca0318100012a033010001488330100014883301000178833010000f8521810003f0d4181000000d41810003030318100018303181000181833010000f6031810000f6060c10003f252181000002521810000f7431810000f7460c1000003c60c10001b3c3150000273d10c8000003c318100000fc31810000000318100022503301000303031810003018330100022191301000281833010003018330100030183301000181833010001b1833010000f0d81810003f0d8181000000d818100030303181000301833010002b5031810000f8521810003f1522810000015228100022485301000280cc18100012885301000128853010001288530100012885301000274852810000f0d81810003f0cc181000000cc181000180c6301000300c6301000303060c10000f0e21480000fa060c10002848330100024483301000274833010000f4621810003f0c6301000000e418100022503301000181833010000f6031810000f4621810003f446281000002621810000f7431810000f7460c1000003c60c1000173e10c80002b3c3150000003c318100000fc31810000000318100024483301000225033010002b5031810000f4621810003f44a181000001622810002248530100022485301000274852810000f0e81810003f0cc181
def hw_7 : ℕ := 0x63018c0c1001b00d830100c033181810063018c0c1001702980c400c03318181003284850d0003284850d000a0a5050d000a0a5050d000c0a0d414800c052940c800c062540c8009066090d0009066090d000a065090d000a065090d000c0a1580c400c0c1980c100c0c1980c100c0c0d818100c0c0d818100c063180c100c0a1580c400c0a0d814400c0c0d818100c0a1580c400c0a0d814400c0c0d8181009066090d0009066090d000c060d824400c0c1980c100c0c1980c100c060cc60100c0318c60100c0c1980c100c060cc60100c0318c60100c0c1980c100c0319830100c142850c800c183050c200c183050c2005302850c800c141890c8000000000000000000000006328183850026060cc4600418ca03850011b029890100a0a5050d000c1814c0c200a0c4850d000c1814c0c200c065090c800c0a5050c800c0c4850c80063014c0c2009182850d000c0560c0c20017060c0c200c0560c0c200c0360c14200605c0c0c200a0a5050d000a0c4850d0003284850d000c0a5050c8009182850d0003226050d000c0560330200c0360530200c0c6050c2002a46050d000c0360530200c18143302006300c5302006303050c200c05603302009066090d000c053180c20063014330200c050d8302001703180c20063014c0c2001700d830200c03318142003284850d000a0a5050d000c052940c8009066090d000a065090d000c0c1580c200c0c0d814200c0c1580c200c0a1580c400c0a0d814400c0c0d8142009066090d000c0c1580c200c050cc60200c0314c60200c0c1580c200c03158302000031a8301000031a8301000031a83010000f0e81810003f0cc181000000cc181000031a8301000031a8301000031a8301000031a8301000091a44810000f0e81810003f0cc181000000cc181000032a4501000032a4501000052a4481000033281810000318c6010000318c6010000318c6010000318c6010001b0cc1810000f0c66010003f0c6301000000c63010000318c6010000318c6010000318c601000091a25010001b0cc1810000f0c66010003f0c6301000000c6301000032a4501000052a2501000033066010000318c601000091a25010001b0cc1810000f0c66010003f0c6301000000c6301000052a2501000033066010000c0c66010001b0cc1810000f0c66010003f0c6301000000c63010000a162501000091a25010000f7460c1000003c60c1000173e80c1000273c3601000003c318100000fc318100000003181000032a4501000052a448100003330181000031a4601000031a4601000031a4601000031a4601000091a25010002b0d41810000f0c66010003f0c6301000000c6301000052a250100003306601000031a4601000052a25010000c0c66010002b0d41810000f0c66010003f0c6301000000c63010000a162501000091a2501000273c3601000033181810000319830100003198301000052a2501000054a230100003318181000031983010000588a5010000c0d81810000f0d81810000f0d81810003f0ca501000000ca50100006262501000052a25010000318c6010000318c601000032a45010000318c6010000a0e4501000060cc6010000318c601000091a2501000052a250100003306601000060cc601000060cc601000060cc601000220cc5010001b0c63010000f1836010003f18330100000183301000180c6301000060cc601000220cc501000180c63010001b0c63010000f1836010003f18330100000183301000060cc601000240c66010002214a501000060cc601000220cc501000220cc501000180c63010001b0c63010000f1836010003f18330100000183301000240c66010002214a5010000c0c66010001b0c63010000f8835010003f483301000004833010002214a501000181833010000f7431810000f743181000003c31810001b3c3150000273c3601000003c318100000fc3181000000031810000c0c660100022152301000220d43010000c0c66010000c0c66010001b0c63010000f8835010003f283501000002835010002215230100018183301000273c36010002214a501000060d83010000c0d81810000c0d8181000270ca5010000f1836010003f183301000001833010002214a5010002118a501000220cc501000180cc181000060cc6010000318c601000180c6301000240c66010002214a501000180c63010001b0c63010000f1836010003f18330100000183301000120e4301000140e23010000c0c66010001b0c63010000f8835010003f28350100000283501000121623010000a162501000091a2501000272464810000f6031810003f603181000006031810000f7431810000f743181000003c3181000173e10c8000273c3601000003c318100000fc31810000000318100012162301000111a23010002714a4810000f9034810003f503181000005031810000318c6010001b0cc1810000f8854810003f48528100000485281000273c3601000005cf0c1000003d70c100000fcf0c10000000f0c1000003d70c1000003d70c100000fcf0c10000000f0c10000003f0c1000000000c1000031a8301000031a83010000f0e8181000034a43010000318ca010000f0c6a010000318ca010000318ca010000318ca01000094869010001b0cc1810000f0c6a010003f0c6301000000c63010000548a90100003306a010000f0c6a010000f0c6a010000f7460c1000173c3a01000003c3181000031b030100003294901000052948810000c0f01810000f0f01810003f0d4181000000d4181000033301810000a1548810000919488100003194a0100003194a0100003194a0100003194a01000091929010002b0d41810000f0c6a010003f0c6301000000c630100003194a010000529290100003294901000052929010000c0c6a010002b0d41810000f0c6a010003f0c6301000000c630100003306a010000a152901000091929010000f0c6a010000f0c6a01000272521810000f4468810003f252181000002468810000f7460c1000003c60c1000173c3a01000273d10c8000003c318100000fc31810000000318100003318181000062588810000529888100003198301000052929010000548a901000031983010000548a9010000c0d29010000f0d81810000f0d29010003f0d2301000000ca9010000331290100006252901000052929010000f0d2901000271522810000f1528810003f1522810000014a881000031983010000318ca010000318ca010000318ca010000a0d490100003294901000060cca010000318ca010001b0cc1810000f0d48810003f0cc181000000cc181000091929010000529290100003306a01000060cca01000060cca01000120cc9010001b0c63010000f183a010003f18330100000183301000060cca01000120cc901000060cca01000280c6301000120cc901000180c63010001b0c63010000f183a010003f18330100000183301000060cca01000140c6a010001214a9010000f183a01000120cc901000140c6a010000c0c6a010001b0c63010000f4839010003f483301000004833010001214a9010001118a9010000f7431810000f743181000003c3181000173c3a010002b3c3150000003c318100000fc3181000000031810000a0d49010000c0c6a01000060d4a010000c0c6a010000c0c6a010001b0c63010000f4839010003f483301000002839010000a1529010000a15290100009192901000180c63010001b0c63010000f183a010003f18330100000183301000220d4301000140c6a010000c0c6a010001b0c63010000fa031810003f0c630100000283901000221523010000a15290100009192901000172468810000f6031810003f603181000006031810000f7431810000f743181000003c3181000173c3a01000273d10c8000003c3181
def hw_8 : ℕ := 0xc0c6060c1006303060c100318c060c100c1814c0c200c1818c0c100a0a5050d0003284850d0009182850d000a142850d000a142850d000a142850d0002a46050d0003226050d0003284850d000c0360630100a0c4850d000c0c6060c100c0c6060c100c0c6060c100a123050d0002a46050d000a0a5050d000a0a5050d000c0360630100c03606301003284850d000c0360630100c180c630100c183060c100c183060c10090560a0d0009066090d0009066090d000c0660330100c0c60318100c0c60318100c0c603181009066090d0009066090d000a065090d000a065090d000c063180c100c063180c100c0331818100c0331818100c0c60318100c063180c100a065090d000c063180c100c0331818100c0c1980c1003301980c1003300d8181006303031810063030318100c063180c10063030318100c0360c181002a46050d000c0360c18100c1818c0c1006300cc181006300cc181006300cc18100c033181810063018c0c100c1818c0c1006300cc181006303060c10090560a0d0001a46090d00016850a0d0001a85090d00016850a0d000c0c0d818100c0c1580c200c063180c100a0a5050d000a0a5050d000c0a0d814400c0c0d818100c0c0d818100c0c0d818100a065090d000a065090d000a065090d000c0c1980c100c0c1580c200c063180c1002a46050d0002a46050d000c0318c60100c0c1980c100c0c1980c100c0c0c560200c060cc60100c063180c100c0c1980c100c0c0c660100c0c1580c200c0319830100c0a0d814400c060d830100c0319830100c0a0d814400c0c0c660100183318c0100506243c0800194243c0800c0630360100c05303602001b030360100312143c08001980ccc01006060ccc0100c0c18360100c0c18360100c0c18360100c0630360100c0630360100c0630360100305483c080018c443c0800306603c0100306603c0100306603c010018360cc010018360cc010018c0d8c0100183318c010050a143c0800c0c18360100506243c0800606303c0100194243c0800312143c0800c0630360100c0630360100198303c0100c03306601001b030360100294143c0800312143c08001980ccc01001980ccc01006060ccc01006060ccc0100c0318c60100c0318c60100c0c18360100c0c18360100c0660330100c0660330100c0630360100c063036010014a503c0800189503c0800306603c0100306603c0100285503c0800285503c0800183318c0100183318c0100c0c18360100606303c0100312143c0800c0630360100198303c0100c0330660100312143c08001980ccc01006060ccc0100c0318c60100c0c18360100c0660330100c063036010014a503c0800306603c0100285503c0800183318c010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146060cc150005060cc2500050a0c62500050a1432500000000000000000000000005060c93100bc1818c181020d814c502020d830544200000000000000000000000050a0c9190020d81543020bc0c198281032a41610c800000000000000000000000050a1490d0020d8311142032a41438481460c0c60d0000000000000000000000000c0c1832500289830544204624183848010f060c90100000000000000000000000a286c189010218360c46004a0a14391003a0a143910000000000000000000000006a0c183850020c660c460043281838500118ac1890102c0360c14200a142850d000c142850c800c142850c800c142850c8009182850d000c183060c100c183060c1005302850c800c142850c8000000000000000000000006a0c183850023060d8460043280c6850011b0298901000000000000000000000006a0c183850026060cc460043280c6850011b029890102c060d830100a141890d000a141890d000c141890c800c141890c8009181890d000c1818c0c1000000000000000000000006a0c183850021980cc46004306a0385001286c18901009181890d000a0c4850d000c1818c0c100c1818c0c100a0c4850d000c1818c0c100c065090c800c065090c800c065090c800c065090c800c0a5050c800c0c4850c800c0c4850c800c0c4850c80063018c0c10063018c0c10063018c0c10063018c0c100c0660c0c100c0560c0c2001b060c0c1008983050d000c0660c0c100c0660c0c100c0360c181001b060c0c100c0660c0c100c0360c181006300cc1810063014c0c200606c0c0c100a0a5050d000a0c4850d000a0c4850d000a0c4850d000a0650325000a06503250003284850d000c0a5050c800a0c4850d000c0c4850c800c0c4850c800c0c4850c8009182850d000906603250003226050d000c0660330100c0c6060c100c0c6060c100c0c6060c1008983050d000906603250002a46050d0003226050d000c0660330100c0660330100c0360630100c0360630100c0c6060c100c0c6060c1003226050d000c0660330100c0360630100c0c6060c100c18183301006300c6301006303060c1006303060c1006303060c1006303060c1009066090d000c063180c100c063180c100c063180c1003301980c1001b03180c100c053180c200c0660c0c1009066090d000c0660c0c10063018c0c10063018c0c10063018c0c1001b00d8301001b03180c100c033181810063018c0c100c050d830200c0331818100a0c4850d000a0c4850d000a0a5050d000a0a5050d0003284850d000c052940c800c0c1520c800c063110c800a065090d000a065090d000a065090d000c0c1980c100c0c1580c200c063180c1002a46050d0002a46050d000c0a1540c800c0c1980c100c0c1980c100c0c0d818100c0c0d818100c063180c100c0c1980c100c0c0d818100c0c1580c2009066090d0009066090d000c060cc60100c0c1980c100c0c1980c100c0c1980c100c060d830100c0319830100c060d830100c060d830100c0319830100c0c0c660100c0330660100c0318c60100c0660330100283505c0800285603c0400183609c0400c0c18360100606303c0100294143c0800c0630360100198303c0100c0330660100294143c08001980ccc0100c0318c60100c0660330100283505c0800285603c0400183609c04000000000000000000000000c0c1832500289830544204624183848010f060c901000000000000000000000006a0c1838500218360c460043281838500118ac1890100a142850d000c142850c800c142850c8009182850d000c183060c100c183060c100c123050c8005302850c8000000000000000000000006a0c183850023060d8460043280c6850011b029890100a141890d000c141890c8000000000000000000000006328183850026060cc4600418ca03850011b0298901009181890d000a0a5050d000c1818c0c100c1818c0c100a0c4850d000c1818c0c100c065090c800c065090c800c0a5050c800c0a5050c800c0c4850c80063018c0c10063018c0c1009182850d000c0660c0c100c0660c0c100c0360c181001b060c0c100c0360c18100c0660c0c100c0360c181006300cc181006300cc18100606c0c0c100a0a5050d000a0a5050d000a0c4850d000a0650325000a0a5050d0003284850d000c0a5050c800c0a5050c8009182850d0009182850d000906603250002a46050d0003226050d000c0660330100c0660330100c0360630100c0360630100c0c6060c100c0c6060c100c03606301002a46050d000c0360630100c18183301006300c6301006300c6301006300c6301006303060c1006303060c1009066090d000c0660330100c0660330100c063180c1009066090d000c063180c1003301980c10063018330100630183301001b00d8301001b03180c100c03318181
def hw_9 : ℕ := 0xc0c6060c100c0660330100c0660330100c0660330100c0660330100c0360630100c0c6060c100c0c6060c100c0c6060c1003306060c1006300c6301006300c630100c0660330100a123050e000c183060c100c0660330100c0660330100c0360630100c0360630100c0c6060c1006303060c1006303060c100c0660330100c0360630100c0c6060c1006303060c100318c060c100c1814330200c1818330100c0660330100c05603302001b0603301009066090e000c063180c100c063180c100c03318181001b03180c100c063180c100c03318181003300d81810063014330200606c0330100c0360c18100c0660c0c100c0360c181006300cc181006300cc18100606c0c0c1006300cc18100a0a5050e0003284850e0009182850e000a142850e000a142850e000a142850e0002a46050e0003226050e0003284850e000c0a6050c400a0c4850e000c0c6060c100c0c6060c100c0c6060c100a123050e0002a46050e000a0a5050e000a0a5050e000c0a6050c400c0a6050c4003284850e000c0a6050c400c182850c400c183060c100c183060c10090560a0e0009066090e0009066090e000c066090c400c0c60318100c0c60318100c0c603181009066090e0009066090e000a065090e000a065090e000c063180c100c063180c100c0331818100c0331818100c0c60318100c063180c100a065090e000c063180c100c0331818100c0c1980c1003301980c1003300d8181006303031810063030318100c063180c10063030318100c0360c181002a46050e000c0360c18100c1818c0c1006300cc181006300cc181006300cc18100c033181810063018c0c100c1818c0c1006300cc181006303060c1009066090e000c063180c100c063180c100c063180c1003301980c1001b03180c100c053180c200c0660c0c1009066090e000c0660c0c10063018c0c10063018c0c10063018c0c1001b00cc601001b03180c100c0318c6010063018c0c100c050cc60200c0330660100c03198301001b00d830100c03198301006300c6301001700d830200c033066010030363018100183318c01003060d8c010060c0f0181003060d8c010060c0f0181003060d8c01003180f0181000cc198c010018c0d8c01003060d8c01006060ccc01006060ccc01000d818cc01001980ccc01000cc198c01006060ccc01003180c6c01000cc198c010000000000000000000000003060c9c100260c151882049060e160801c183240c10050a143c200060c183c0100c0a1435200060c183c0100a0624351000603306c0100318183c0100198303c01000d8306c0100318183c0100c1830318100318183c01000d8306c010060c183c010060c183c0100c1830318100c18303181003180c6c01000cc606c010018c603c0100306603c0100303606c0100c0c60318100c0c60318100c0c603181000d8306c0100603306c0100603306c0100603306c0100305603c020018c603c0100303158c0200183318c0100303198c0100283605c0400283605c040018c0d8c0100c0c183601003060d8c010018c0d8c0100183330601003060d8c010018c0d8c01003060d8c0100c060cc60100c060cc601000c6318c01003060d8c01001980ccc010018c0d8c01003060d8c0100c060cc601003060d8c010018c0d8c010000000000000000000000003060c9c100260c151882049060e160801c183240c10050a143a100060c183c0100c0c18360100c0c1836010060c183c0100606303c0100606303c010090624361000294143a1000312143a1000606303c0100606303c0100198303c0100c033066010060c183c0100198303c0100318183c0100c0c18360100c0c18360100318183c0100c0c18360100330183601006303060c1006303060c100606303c0100318183c01000d818cc0100318183c0100318183c010060318cc010060c183c010060c183c010060c183c010018c603c0100306603c0100c0c0c66010018c603c0100c0c0c660100198303c0100606303c0100606303c0100c0330660100c03306601000cc606c0100c0630360100606303c0100c0330660100c0c18360100305603c020018c603c0100303606c0100303606c0100303606c0100306603c0100306603c0100306603c01000c660cc01000c660cc01006060ccc0100c060cc601000c6318c01001980ccc010060c183c0100c0c1836010060c183c0100606303c0100a1214331000606303c0100318183c0100198303c0100318183c0100c1818330100c18183301000d8306c0100c0c1836010063018330100630183301000d818cc0100318183c01000d818cc010060318cc010060318cc01001980ccc010018c603c0100c0660330100c0660330100c0360630100c0360630100c0c0c660100c0660330100c0330660100c0330660100303606c0100303606c0100283605c0400283605c0400306603c0100306603c01000c6318c01000c6318c010060c183c0100606303c0100318183c0100318183c0100c18183301000d8306c0100c0c1836010063018330100318183c01000d818cc010060318cc010018c603c0100c0660330100c0360630100c0c60318100c0330660100303606c0100283605c0400306603c01000c6318c010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146060cc150005060cc2500050a0c62500050a1432500000000000000000000000005060c93100bc1818c181020d814c502020d830544200000000000000000000000050a0c9190020d81543020bc0c198281032a41610c800000000000000000000000050a1490d0020d8311142032a41438481460c0c60d0000000000000000000000000000000000000000000000048c14c0d00000000000000000000000000000000000060c0c60d0006060cc18100000000000000000000000048c1490d0006060cc1410060c0c60c100000000000000000000000000000000000c0c1832500289830544204624183848010f060c901000000000000000000000000c0c1832500289830544204624183848010f060c90100000000000000000000000a286c189010218360c46004a0a14391003a0a143910000000000000000000000006a0c1838500218360c460043281838500118ac1890102c0360c14200a142850d000c142850e000a142850d0000000000000000000000006328183850020c660c4600432818385001286c18901009182850d0009182850d000c183060c100c183060c100c183060c100a142850d000c183060c100c183060c100c183060c100c123050e0005302850e0006303060c1006303060c1006303060c1006303060c100a141890d0000000000000000000000006a03306850023060d846004a0c0c685001c06298901000000000000000000000006328183850026060cc4600418ca03850011b0298901009181890d000a0a5050d000a0a5050d000c1818c0c100c1818c0c100a0c4850d000c1818c0c100c1818c0c1006241890d0004a814c0d0005281890d000a0a5050d0003284850d0004a814c0d000a0c4850d000a0c4850d000c1818c0c100c1818c0c1009182850d000c180cc18100000000000000000000000618ca03850021980cc46004a0630385001286c18901009182850d000a142850d000c0c6060c100c0c6060c100a142850d000c0c6060c100c0660c0c100c0660c0c100c0660c0c100c0660c0c100c0360c18100c0c6060c100c0c6060c100c0c6060c1003306060c1006300cc181006300cc18100c0660c0c100a123050d000c183060c100c0660c0c100c0660c0c100c0360c18100c0360c18100c0c6060c1006303060c1006303060c100c0660c0c100c0360c181
def hw_10 : ℕ := 0xc180c6301003180f01810060c0f0181006060f030100c180c63010060c0f018100c180c6301001980f030100c180c6301000d833018100183630301001836303010018363030100303630181004850f0308006060f0301006060f0301006060f0301006060f0301006060f030100c031983010060c0f018100c0c0d818100c0c0d818100c060d8301006031b0301006060f0301006060f0301006060f0301001980f030100c180cc181001980f030100c060d8301006060f0301003180f018100c180c630100c0c0d818100506243a2000294143a20005060c9a2000294143a2000c1214330800c121433080050a143a2000c1818330100c1818330100c1818330100c1818330100c1818330100c1818330100c0c60318100c0660330100c1830318100a121433200060a1439200050a143a200089814332000a1214332000312143a2000c1818330100c1818330100294143a2000c1818330100c1818330100c1818330100c181833010019824392000c180c630100194243a2000194243a2000194243a2000c0c60318100c0c60318100a142431a000c0660330100330603181006300c6301006300c630100c0660330100a1214332000c1830318100630303181006303031810063018330100c05603302001b06033010089814332000c03318181001b060330100c0319830100c0360c18100c0360c181000cc6301810030363018100603330181001890d4c080060c0c6c0100603306c01003180c6c0100603306c01003180c6c010060c0c6c010060c0c6c01003180c6c01000cc606c01003180c6c01003180c6c01000d8306c01000cc63018100183318c0100183318c0100303198c010018c0d8c01003060d8c0100603330181003060d8c0100603330181003060d8c0100c033181810018c0d8c0100c0c0d81810018c0d8c0100c0c0d8181003180f0181000cc198c010018c0d8c01003060d8c010018c0d8c01000c6318c010060318cc01006060ccc01006060ccc01006060ccc01001980ccc0100c180cc181001980ccc0100c0c0d8181000d818cc01001980ccc01000cc198c01001980ccc010018c0d8c01006060ccc01003180c6c0100c180cc18100c0c0d8181003180c6c01000cc198c010018c0d8c010050a143c080060c183c0100506243c0800606303c0100c0624350800606303c0100318183c0100c1830318100c1830318100318183c0100c183031810060c183c010060c183c0100294143c080060318cc0100318183c01001980ccc01000d818cc0100318183c0100c180cc18100318183c01000d818cc010060c183c010060c183c0100c180cc18100c180cc181001980ccc0100c180cc1810018c603c010018c603c010018c603c0100c0c6031810018c603c0100306603c0100c0c60318100330603181006300cc181006300cc181006060ccc01000d8306c0100c18303181006303031810063030318100630303181003180c6c01000cc606c010018c603c0100306603c0100303606c0100c0c60318100c0c60318100c0c603181000d8306c0100603306c0100603306c0100603306c010018c603c0100306603c0100c0c6031810018c603c0100c0c60318100198303c0100606303c0100606303c0100c0331818100183318c0100c0c60318100c0c60318100606303c0100c0331818100c0c60318100c0360c18100c0360c18100183318c0100c06303601003060d8c010018c0d8c01001833306010018c0d8c0100183318c01003060d8c0100c060cc60100c060cc601002850d8c04003060d8c01001980ccc010018c0d8c01003060d8c0100c060cc601003060d8c010018c0d8c010050a143c0800506243c0800606303c0100c0630360100c0630360100606303c0100c0c18360100c0c183601006060ccc01006060ccc01001940c9c0800294143c0800312143c08006060ccc01006060ccc01001980ccc0100c0318c6010060c183c01001980ccc0100318183c0100c0c18360100c0c18360100318183c0100c0c183601003301836010063018c0c10063018c0c1006060ccc0100c050cc602001b00cc60100198303c0100c03306601001b030360100c0330660100318183c0100298143c0400318183c0100318183c010060a143c040060c183c010060c183c010060c183c010018c603c0100306603c0100c0c0c66010018c603c0100c0c0c660100198303c0100606303c0100606303c0100c0330660100c03306601000cc606c0100c0630360100606303c0100c0330660100c0c18360100c0630360100c0630360100c06303601000c660cc0100c0318c601006060ccc0100c060cc601002850d8c04001980ccc0100606303c0100c0630360100606303c0100c1818330100c0c183601006060ccc0100294143c08006060ccc0100318183c01001980ccc0100318183c0100c1818330100c18183301000d818cc0100c0c18360100630183301006301833010018c603c0100c03606301001b060330100c0330660100c0330660100298143c0400318183c0100298143c040060a143c040060a143c0400198243c040018c603c0100c0660330100c0660330100c0360630100c0360630100c0c0c660100c0660330100c0330660100c0330660100c0660330100c0660330100c0630360100c0630360100606303c0100c1818330100c0c183601006060ccc0100318183c0100318183c0100c18183301000d818cc0100c0c183601006301833010018c603c0100c0360630100c0330660100318183c0100298143c040060a143c040018c603c0100c0660330100c0360630100c0c60318100c0330660100c0660330100c063036010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146060cc160005060cc2600050a0c62600050a1432600000000000000000000000005060c93200bc1818c181020d814c520020d830546000000000000000000000000050a0c91a0020d81543200bc0c198281032a41610d000000000000000000000000050a1490e0020d8311160032a41438501460c0c60e000000000000000000000000a286c189010218360c46004a0a14391003a0a143910000000000000000000000006a0c1838500218360c460043281838500118ac1890100c142850c800c142850c800c183060c100c183060c100000000000000000000000a60a1b0901025060c962004a0a0c591003a0a0c5910000000000000000000000006a0c183850023060d8460043280c6850011b029890102c060d830100a141890e000c141890c800c141890c8000000000000000000000006328183850026060cc4600418ca03850011b0298901009181890e000a0a5050e000c1818c0c100c1818c0c100c1818c0c100a0c4850e000c1818c0c100c1818c0c100c1818c0c100c1214c0c8005301890c80063018c0c10063018c0c10063018c0c10063018c0c1009182850e000c0c6060c100c0c6060c100c0360c181001b060c0c100c183060c100c0360c181001b060c0c100c0360c18100a14183260000000000000000000000006a033068500230644362004305a0389001c0660a9010000000000000000000000063281838500260c1834600418ca03850011b060a9010091818326000a0a5050e000a0a5050e000c1818330100c1818330100a0c4850e000c1818330100c1818330100c0650324800c0a5050c800c0a5050c800c0a5050c800c0a5050c800c0c4850c800c0c4850c800c0c4850c800c1818330100c18183301009182850e000c180c630100000000000000000000000618ca038500231818346004a0630385001606c0a901009182850e000a142850e000c0c6060c100c0c6060c100a142850e0
def hw_11 : ℕ := 0x12c180ca0c40291814c4420291824544200000000000000000000000090a0c91900291815130202c1814c14202c1824514200000000000000000000000090a1490d00291825114202c1824514212c0a0d8244000000000000000000000000c0c1832500289830544204624183848010f060c902000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002183318250005060cc25000503286250005062432500000000000000000000000005060c93100bc1818c1a00218360c50102183609501000000000000000000000000503289190021836143010218360c150021836091500000000000000000000000005062490d002483318141021836052500a286630520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002183318250000d418c250002940c6250002941432500000000000000000000000000d4189310006060cc15000603286150006062431500000000000000000000000002940c919000603285190006033060d0006053030d00000000000000000000000002941490d0006062450d0006053030d00818a63052002c0360c14200a142850d000c142850c800c142850c8009182850d000c183060c100c183060c1020f060c142006242850d0005282850d0004a83050d000c123050c8005302850c8006303060c1006303060c1006303060c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023060d8250000d418c250002940c6250002941432500000000000000000000000000d4189310006060cc150006060ca150006060c91500000000000000000000000002940c9190006060c5290011982b0520011982b0c040000000000000000000000002941490d0006060c5250011982b0c04081982b052002c060d830100a141890d000c141890c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020cc1982500050318c2500050a0c62500050a1432500000000000000000000000005031893100060318c1500060a0c61500060a14315000000000000000000000000050a0c91900060a0c5190003180c60d0003181430d000000000000000000000000050a1490d00060a1450d0003181430d0086062b0520009181890d000a0a5050d000c1818c0c100c1818c0c100c1818c0c100a0c4850d000c1818c0c100c1818c0c100c1818c0c102c050d830200a065090d000c065090c800c065090c8003284850d000c0a5050c800c0a5050c800c0a5050c800c0c4850c800c0c4850c800c0c4850c80063018c0c10063018c0c10063018c0c10063018c0c1009182850d000c0c6060c100c0c6060c1009066090d0003226050d000c0660c0c100c0660c0c100c0660c0c100c0c6060c100c0c6060c100c0360c181001b060c0c100c183060c1002a46050d000c0660c0c100c0660c0c100c0360c18100c0c6060c100c0360c181001b060c0c100c0660c0c100c0360c18100c0c6060c100c0360c18100c1214c0c8005301890c80063018c0c10063018c0c10063018c0c10063018c0c1005302850c800c142850c800c123050c800c123050c8005302850c8006300cc181006300cc181006300cc18100606c0c0c100a0a5050d000a0a5050d000a0c4850d000a0650325000a0a5050d0003284850d000c0a5050c800c0a5050c800c0c4850c800c0c4850c8009182850d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000250a0c6250000000000000018c0d42500048c0c62500019424325000000000000001980d430100000000000001980c5310002980c615000198243150000000000000060c0d218100000000000002980c51900060c0c60d0003056030d0000000000000018c6110c100000000000001982450d0003056030d0082981b0520009182850d000a142850d000a142850d000906603250002a46050d0003226050d000c0660330100c0660330100c0360630100a0c4850d000c0c6060c100c0c6060c100c0c6060c100a123050d0002a46050d000c0660330100a0a5050d000c0360630100c0360630100c0c6060c100c06603301003284850d000c0360630100c0c6060c100c060d424800c0a1540c800c0a1540c800c0a1540c800c0a1540c800c0c1910c800c0c1910c800c0c1910c800c1818330100c1818330100c0a0d414800c052940c800c052940c800c062540c8006300c6301006300c6301006300c6301006300c630100c063110c8006303060c1006303060c1006303060c1009066090d000c06603301009066090d0009066090d000a065090d000c063180c100c063180c100a065090d000c063180c100c060d830100c060d830100c060d830100c060d830100c0319830100c0c1980c100c0c1980c100c0c1980c1003301980c100630183301006301833010063018330100c050d8302001b00d830100c03318181001b03180c100c03318181002a46050d000c0660c0c100c060d830100c060d830100c0319830100c0319830100c0c1980c10063018c0c10063018c0c1001700d8302001b00d830100c0331818100c0331818100c060d830100c0319830100c0c1980c10063018c0c1001700d830200c0331818100318c060c100c1814330200c1818330100605c033020063014330200606c03301006300cc181006300cc18100606c0c0c1006300cc181003284850d000a0c4850d000a0a5050d000a0a5050d0003284850d000a0a1540d0003281910d0001682940d000c0a0d41480018ca110d000c052940c800c052940c800c062540c8009066090d000a065090d000a065090d000a065090d0002a41580d0003221580d0003281910d000c0a1580c400a0c1910d000c0c1980c100c0c1980c100c0c1980c100c0c0d818100c0c0d818100c0c0d818100c0c1580c200c063180c1002a46050d0002a41580d000a0a1540d0003281910d000c0a1580c400c0a1580c400c0a0d814400c0a0d814400c0c0d818100c0c0d8181003281520d000c0a1580c400c0a0d814400c0c0d818100c182850c400c183060c100c183060c10063028314400630303181006303031810063030318100630303181006303050c20063018c0c1009066090d0009060d8250003221580d000c060d824400c0c1980c100c0c1980c100c0c1980c1009066090d0009060d8250002a41580d0003221580d000c060cc60100c060cc60100c0318c60100c0318c60100c0c1980c100c0c1980c1003221580d000c060cc60100c0318c60100c0c1980c100330183601003300c6601006303060c1006303060c1006303060c1006303060c1001b030360100c0530360200c0330560200c0318c60100c03198301002a40d815000c0319830100c18183301006300c6301006300c6301006300c630100c0330660100630183301001b0243604001b03036010017030360200c0318c60100c18183301006300c63010063030318100c052836040017030360200c03305602006031b0301006031b030100603c06301003036301810018c6300c1006033301810018363030100303630181004850f0308006060f0301003180f0181006031b0301003180f0181
def hw_12 : ℕ := 0xc0360630100c0360630100c0660330100c066033010016848331000c0360630100c0c60318100c1818330100c18183301006300c6301006300c6301006300c6301006300c63010063030318100630303181006301833010088560331000c06603301008981433100088560331000306443a1000c0660330100c0660330100305483a1000c066033010063018330100630183301006301833010063018330100c050d8302001b00d830100c0331818100c0331818100c0319830100a0348531000c0360c181006300cc181006300cc181001700d8302001b00d830100c0331818100c03198301006300c6301001700d830200c0331818100303630181000cc63018100303630181000cc630181002850d4c080060c0c6c01001890d4c08002850d4c080060c0c6c01000d8306c01003180c6c01000d8306c0100603306c0100603306c010060c0c6c010060c0c6c0100303606c010018c603c0100243606c0400303606c0100303606c01000cc63018100183318c0100183318c0100183318c0100183318c0100303198c0100303198c01003060d8c010018c0d8c01003060d8c010018c0d8c01003060d8c0100c0c0d818100c0c0d8181003060d8c01000c6318c01003060d8c0100183318c010018c0d8c010018c0d8c010018c0d8c01003060d8c0100603330181003060d8c0100c0331818100c0c0d81810018c0d8c0100c0c0d818100303198c010018c0d8c01003060d8c01000c6318c0100183318c0100303198c010060318cc01000c6318c01006060ccc01000cc198c0100c0c0d8181006060ccc01000c6318c01001980ccc01001980ccc01001980ccc01000cc198c01006060ccc0100c0331818100183318c0100c0c0d818100283158c0400303198c01000c660cc01003060d8c01000c6318c01006060ccc01003180c6c01003180c6c01000cc198c01006060ccc0100c0331818100c0c0d818100303198c01003060d8c01000c6318c010000000000000000000000003060c9c100260c151882049060e160801c183240c20050a143c080060c183c0102c183050c200a0a14351000c0a1435080060c183c0100606303c0100194243c0800294143c0800606303c0100318183c0100198303c0100318183c0100c1830318100c1830318100318183c01000d8306c0100c183031810060c183c010060c183c0100c0624350800606303c0100c0a1435080050a143c0800603306c010048c143c080060c183c010060c183c0100630303181006303031810063030318100606303c01000d818cc0100318183c01000d818cc0100285503c0800283505c080014a503c080060318cc010060318cc010060c183c010060c183c01001980ccc010018c603c010018c603c010018c603c0100306603c010018360cc01000c660cc0100306603c01006060ccc0100306603c0100c0360c1810018c603c0100c0c6031810018c603c0100c0c603181000d8306c01000c660cc0100606303c0100303606c0100c0360c1810018360cc0100c0c60318100606303c0100303606c0100c0360c18100c0c60318100c180cc18100c180cc181006300cc181006300cc181006300cc181006060ccc0100630303181006303031810063030318100303606c010018c603c0100283605c0400303606c0100303606c010060a0c5c040060c0c6c010060c0c6c010060c0c6c0100306603c01000c6318c0100306603c0100306603c0100303198c010060c183c010060c183c010060c183c0100c0c0d81810018c0d8c0100c0c0d8181000cc158c02000c6318c01000c660cc010060318cc010060318cc0100c090d8184001890d8c0400c0c0d818100c0c0d81810060318cc0100c090d818400c0c0d818100183318c0100c06303601003060d8c0100183318c0100183330601001833306010018c0d8c010018c0d8c0100c060cc601003060d8c0100183318c01003060d8c010018c0d8c0100c060cc60100c060cc601002850d8c04003060d8c010018360cc0100183318c0100c060cc601003060d8c01003060d8c010018c0d8c0100c060cc601003060d8c0100183318c010050a143c080090a14361000c0c18360100506243c0800606303c0100194243c0800312143c0800c0630360100c0630360100606303c0100198303c0100c0c18360100c0c18360100c0630360100c0630360100606303c0100c0c18360100c0c18360100c03306601001b030360100294143c0800312143c08001980ccc010060c183c01001980ccc0100318183c0100318183c0100183509c0800285503c0800306443c08006060ccc01006060ccc0100c0318c6010018c443c0800c0c18360100c0c18360100c0c1836010018360cc0100c060cc60100198303c010018360cc0100306603c0100c0630360100c0630360100306603c0100c06303601003301836010063018c0c10063018c0c1006060ccc0100c050cc602001b00cc60100c03306601001b030360100c033066010014a503c080018c443c0800306603c0100285603c0400306603c0100306603c010060a143c040060c183c010060c183c010060c183c0100c0c0c660100c0c0c660100c0c0c660100c0c14360200c0630360100183318c01003060d8c0100c0c18360100c0c18360100c0c1836010018360cc01006060ccc01006060ccc0100c0318c60100c0318c601000cc198c0100c060cc601006060ccc0100c0318c60100c0c0c660100c060cc601006060ccc01000c6318c01001980ccc0100c060cc601002850d8c040018360cc0100c0c18360100606303c0100294143c0800c0630360100606303c0100198303c0100c1818330100c0c18360100c0630360100606303c0100c0330660100c0c18360100c03306601001b030360100294143c0800318183c01001980ccc0100318183c01000d818cc0100285503c08006060ccc0100189503c0800c0318c60100c0318c60100c0c1836010018c603c010018360cc0100306603c0100c0660330100c06603301000c660cc0100c063036010063018330100630183301001700cc602001b00cc60100c0330660100c0330660100283505c0800189503c0800285603c0400306603c0100285603c040060a143c040060a143c0400c0a0c560400c0a0c560400c0c0c660100c0c0c660100183609c0400183318c0100c060d830100c060d830100c0319830100c0319830100c0c18360100c0c18360100c0318c60100c0318c60100606303c0100c1818330100c0c18360100606303c0100c0330660100c0c18360100c0330660100318183c0100318183c01000d818cc01006060ccc010014a503c0800c0318c60100c0c1836010018c603c0100306603c0100c06603301000c660cc0100c0630360100630183301001700cc60200c033066010014a503c0800306603c0100285603c040060a143c0400c0a0c560400c0c0c660100183318c0100c060d830100c0319830100c0c18360100c0318c6010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146060cc150005060cc2500050a0c62500050a1432500000000000000000000000005060c93100bc1818c1a0020d814c502020d830544200000000000000000000000050a0c9190020d81543020bc0c1982a0032a41610c800000000000000000000000050a1490d0020d8311142032a41438481460c0c60d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c0c158242009060cc2500090a0c62500090a1432500000000000000000000000009060c9310
def hw_13 : ℕ := 0x90624361000a1214331000c0630360100c063036010090a14361000c1818330100c0c18360100906243610002a414361000c0630360100c0630360100c0330660100c0c18360100c0330660100c0330660100330183601006301833010063018330100a121433100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002283189510000000000000030350919000303189490005090c9190000000000000060350c181000000000000060314c19000603185290006090c51900000000000000303486601000000000000060314629000303183610001580c331000000000000003184431810000000000000609143190001580c331008286c146200090a1436100090a14361000c181833010088c14361000c0c18360100c0c183601009060c9610002a414361000c060cc6010090a14361000c0318c60100c0318c60100c0318c60100c0c18360100c0c18360100c0c1836010091824319000c0c60318100c06603301009062436100090624361000c0660330100c0660330100c0660330100c0c60318100c0660330100c06303601002a414361000c0630360100c0630360100c0330660100c0630360100c0630360100c0330660100c0c18360100c060cc60100c060cc60100c0318c60100c0318c60100c0318c60100c0c18360100c0c18360100c0c1836010063018330100330183601006301833010063018330100c0c0c660100c0c0c6601001700cc602001b00cc60100c0630360100c03306601001b030360100c0330660100a0a1435100090a14361000a142431900090624361000a0624351000906243610001a424361000a0a143510002a41436100090a14361000909183610002a414361000a0a1435100090a14361000c0a14360400c0a14360400c0c18360100c0c18360100c0a0c5604001a424361000c0c0c660100c0c0c660100c0c0c660100c06303601009062436100090a143610009062436100032214361000321183610009060c9610002a41436100032214361000c060d830100c060d830100c031983010088c14361000c0c18360100c0c18360100c0c18360100a03285510002a40c561000c060cc6010090a0c561000c0318c60100c0318c60100c060cc60100c060cc601009090c661000c0318c60100c0c0c660100c1818330100c18183301003300c6601006300c6301006300c6301006300c630100630303181006303031810063018330100c05283604001b024360400170303602001b03036010017030360200c0330560200c0318c60100443c0c18800603c0c18100603c0c18100603c0c18100603c0c181000d8c0c18100c180cc18100603c0c181000d8c0c1810060cc060c100606c0c0c100443c0c18800443c0c18800603c0c18100c0360c18100c0360c18100603c0c18100c0c6060c100c0660c0c100603c0c18100c0360c18100603c0c18100c0360c18100c0660c0c100603c0c18100c0360c18100c0c6060c1004850cca10004850cca10004850cca1000c110c630800c110c630800c180c630100c180c6301004850cca10001910cca1000a110c631000c110c6308005090c6a10001910cca10003110c6a1000c180c630100c180c630100c180c630100a110c631000c180c630100c180c630100c180c6301006300c6301006300c6301006300c6301006300c6301001910cca1000c180c630100c180c630100c03606301001b060330100c1830318100c0360630100c0360630100c03606301001434b0308006031b0301006031b0301000d81b0301003180f0181000d81b030100183630301001836303010030363018100c0360630100c0360630100303630181000c663030100303630181001836303010018c6300c1000cc6301810018c6300c1003066300c10060333018100c0360630100603330181000c6630301001836303010018363030100183630301000c6630301006031b03010030363018100303630181000cc630181002850d4a10004850f0308006060f0301004850f0308006060f0301006060f0301001910f0308002540f0188006060f0301003180f0181001980f0301003180f018100c180c630100c180c6301003180f0181000d81b030100c180c63010060c0f0181006060f0301006300c6301006300c6301006300c6301006060f0301000d81b0301003180f0181000d81b0301006031b0301006031b03010060c0f0181006060f0301001980f03010060c0f0181001980f0301001980f0301003180f0181006060f0301006060f030100c03606301000cc6301810018c6300c100c06603301000d83301810060333018100c0360630100183630301000c6630301006031b030100c03606301000cc630181001836303010018363030100183630301001836303010018363030100183630301000c663030100c031983010030363018100303630181000cc630181004850f030800c060d8301004850f0308006060f0301001910f0308003110f018800c060d830100c060d8301006060f0301001980f030100c0c0d818100c060d830100c03198301001b00d8301002540f0188003110f0188001980f03010060c0f0181001980f0301001980f0301003180f0181006060f0301006060f030100c0319830100c0c0d818100c0c0d818100c060d830100c060d8301000d833018100c0331818100c0331818100c0319830100c03198301006031b0301000c66303010018363030100c060d8301006060f0301002540f018800c060d8301006060f0301001980f0301001980f030100c060d830100c03198301001b00d8301002540f0188001980f0301001980f0301001980f0301000d81b0301006060f030100c0319830100c0319830100c060d8301001980f030100c060d830100c060d830100c03198301006060f030100c180c630100c0c0d818100c03198301003180f0181003180f0181000d81b0301006060f030100c0319830100c0c0d8181001980f030100c060d830100c03318181000000000000000000000000000000000000000000000028530391000000000000000000000000000000000000303183a1000183306a0100000000000000000000000028524391000183305a0100303183a01000000000000050a143a100048c143a1000506243a1000294143a1000194243a1000a1214331000c1214330800c121433080089814331000c1818330100c1818330100c1214330800c1214330800630183301006301833010063018330100294143a10001940c9a1000a1214331000c121433080050a143a100089814331000312143a1000c1818330100c1818330100c1818330100294143a1000c1818330100c1818330100c1818330100c0644330800c0644330800c0950318800c0950318800c0950318800c0c44318800c0c44318800c064433080063018330100630183301006301833010063018330100194243a1000c0c60318100c0660330100c0660330100c0660330100c0660330100c0c60318100c0660330100c03606301001b060330100c1830318100c0660330100c0660330100c0360630100c0660330100c03606301001b060330100c0660330100c0360630100c0c60318100c03606301006300c6301006300c6301006300c630100606c0330100a1214331000312143a1000294143a1000a0644331000a095031900032844319000c0950318800c0950318800c0c44318800c064433080019824391000194243a1000194243a1000194243a1000a142431900088560331000a0644331000306443a1000c0660330100c0660330100c036063010018c443a1000c0c60318100c0c60318100c0660330100a1214331000a0644331000c06603301001a8443310
def hw_14 : ℕ := 0xc5318c031a100000000000c10f015832200000000000c76303031a1c6c18183321c5318c031a100000000000c10f015832200000000000c71b0603321c660cc031a1c5c1818332100000000000c1603c0532200000000000c7c033181a1c6318c031a1c5603c0632100000000000c160317032200000000000c7c033181a1c6318c031a1c5c1818332100000000000c10f060532200000000000c7c0360c1a1c66031b0321c56031b032100000000000c1c0360532200000000000c7c18143322c6c18143322c5605c03322c4605c033220000000000000000000000c7c05603322c6605c03322c5630143322c4158c033220000000000000000000000c7630143322c6c18143322c5158c03322c46301433220000000000000000000000c7c05603322c6605c03322c5c18143322c4603c053220000000000000000000000c7170603322c6158c03322c5c18143322c46300c53220000000000000000000000c7c03605322c6603c05322c5603c05322c4c1814332200000000000001432a8510001432a851000c0318c601001432a8510002431a8510001432a8510002431a851000c0318c60100c0318c601001432a851000c0318c60100c0c0c660100c0318c60100c0318c60100c0318c601006300cc18100c060cc60100183c0c60100183c0c60100603c0c18100183c0c601000c6c0c60100c0318c60100603c0c181000c6c0c60100303c0660100183c0c60100303c0660100303c06601000ccc066010060cc060c100606c0c0c100603c0c18100c0318c60100c0318c60100303c06601000ccc066010060cc060c100606c0c0c100183c0c60100183c0c60100c0360c18100303c0660100183c0c60100303c0660100303c06601000ccc066010018cc0360100c060cc60100c0360c18100c0360c18100303c066010018cc0360100c060cc60100c0330660100603c0c181000c6c0c60100603c0c18100183c0c60100183c0c601000c6c0c60100c0330660100603c0c18100183c0c601000c6c0c60100603c0c18100c0318c601000ccc0660100603c0c18100c0318c601000ccc06601002850e4610004850e8310008850cc61000c060cc601004850e8310002850e4610008850cc610002850e461000c060cc60100c060cc601001890e461000c180c630100c0c0c660100c060cc60100c060cc60100c0318c60100c0c0c660100c0318c60100c0318c601003300c6601006300c630100c060cc601002850e4610005090e8190001890e4610009090c661000c180c6301002850e461000c0c0c660100c060cc601008850cc610002850e461000c060cc601009090c661000c0318c60100c0318c60100c0318c60100c0c0c660100c0c0c660100c060cc601008850cc61000c0c0c660100c060cc601008850cc610003050e261000c060cc60100c060cc60100c060cc60100c0c0c660100c060cc60100c063036010028316461000c0330660100c0330660100c0330660100c0630360100c0318c60100c0318c60100c0c183601006300c6301003300c6601006300c630100c060cc601001700cc602001b00cc60100c0330660100c0330660100c0318c601003031b0601000cc1b0601002431b0604003031b060100183630301003036301810018363030100303630181003036301810018c0f0601003060f0601000c6630301003036301810018c0f060100603330181000c63306010060333018100183330601000c6330601000c633060100183330601006031b0301003031b0601000cc1b0601003031b0601003060f06010018c0f0601006060f03010018c0f0601000cc1b060100c0c0c6601006060f0301000c6330601003180f0181001980f0301003180f0181003180f0181000cc1b06010060c0f0181006060f030100183330601000c6330601006060f0301003031b060100c0330660100c03306601003031b060100c0c0c66010060c0f0181006060f030100283170604003031b06010018c0f0601003060f0601000c6630301003060f06010018c0f0601000c6330601000c633060100183330601003031b0601006031b0301003031b06010060c0f0181006060f030100c090c660400c0c0c66010018c0f060100c0c0c6601000c63306010018363030100183330601001833306010018333060100183330601000c6330601001833306010018333060100c03198301003031b0601000cc1b0601003031b06010018c0f06010018c0f060100c060d8301003060f060100183330601003060f0601003060f06010018c0f06010018c0f060100c060d830100183330601003060f060100c060d830100c060d8301003060f06010018c0f060100c060d83010018c0f0601003060f0601002850f0604003060f06010018c0f060100183630301000c63306010018333060100183330601003031b0601006060f0301003060f060100c0319830100c0c0d81810018c0f060100c060d830100c03198301000c633060100183330601000c633060100c060cc601006060f0301000c6330601006060f0301001980f0301001980f030100c060cc601000c633060100c060cc601006060f030100c0318c60100c060cc601001980f0301000cc1b0601002850f0604003031b06010018c0f060100183630301003060f0601000c6330601006060f030100c0318c60100c0318c60100c060cc601006060f030100c180c630100c0c0c6601006060f030100c0318c60100c0c0c6601003180f0181000cc1b0601003031b06010018c0f0601003060f0601000c6330601006060f030100c0318c60100c0c0c66010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141833056100018330951000283189510002850c951000000000000000000000000018324c5100018330561000283185610002850c56100000000000000000000000002832465100028314661000303183610003050c361000000000000000000000000028524351000285143610003050c3610143031836100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020cc6091900018330951000483189310004850c931000000000000000000000000018324c51000183305610000ca185610001890c5610000000000000000000000000483246310000ca146610000cc1836100014c0c3610000000000000000000000000485243310001891436100014c0c361008298c141a00090a14361000c0c1836010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021836093100018330951000483189310004850c931000000000000000000000000018324c5100018330561000183285610001832456100000000000000000000000004832463100018314a6100160ac141a00160ac30184000000000000000000000000485243310001831496100160ac301840860ac141a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002183609310000c630951000283189510002850c95100000000000000000000000000c624c5100060330519000283185610002850c56100000000000000000000000002832465100028314661000603183310006050c331000000000000000000000000028524351000285143610006050c33100818ac14620
def hw_15 : ℕ := 0xc7c180c632100000000000c5603c06321c46300cc1a1c10c5c1832200000000000c7c180c632100000000000c5c140ca168c463014c0e2c10f015832200000000000c7c180c632100000000000c56300c6321c4606c0c0e1c10c5c1832200000000000c7c180c632100000000000c5c18183321c460cc031a1c1143c1832200000000000c7c1830316200000000000c5606c03321c460c1b00e1c15032701a800000000000c7c1818332100000000000c5198c03321c460c1b00e1c114363032200000000000c7c0660332100000000000c5c18183321c4318c050e2c10d8c0532200000000000c7c0660332100000000000c5198c03321c43181b00e1c10d817032200000000000c763018332100000000000c5c18183321c43181b00e1c10f060532200000000000c763018332100000000000c5630183321c43181b00e1c114363032200000000000c763018332100000000000c5630183321c43181b00e1c10d817032200000000000c7c0319832100000000000c56031b0321c4318c060e1c10f060532200000000000c7c0360632100000000000c5603c06321c4318c060e1c10f060532200000000000c73306031a100000000000c560c0f01a1c460cc031a1c1143c1832200000000000c7c183031a100000000000c560cc031a1c460c0f01a1c114333062200000000000c7c183031a100000000000c560cc031a1c460cc031a1c114363032200000000000c73306031a100000000000c5c18183321c4603c05322c1303c0562200000000000c76303031a100000000000c5318c031a1c43180f01a1c10f030562200000000000c76303031a100000000000c5318c031a1c43180f01a1c114333062200000000000c76303031a100000000000c5318c031a1c43180f01a1c10d817032200000000000c76303031a100000000000c5318c031a1c46031b0321c114363032200000000000c7c0360c1a100000000000c5603c05322c4c18183321c10f030562200000000000c7c0360c1a100000000000c56031b0321c4318c031a1c10f0605322d5c09a141830000000000000000000000cdc09a14183c4483c28305c3483c2830500000000000000000000000000000000000000000000000000000000000000000000000000000d2c18183305c088330561800000000000c0903605292c09066090d100000000000c0883305618d060a903c0500000000000c2c0548330cc1449a06c0600000000000000000000000000000000000000000000000000000000000000000000000000000c090360548ac2c0548330c00000000000c2c05603306c1449a0691200000000000c0906609443c1449a061b000000000000c1449a06522cc609183c14c2c2460a1430000000000000000000000c54b0a0c143c44b0a03305c34b00e8305c2c059182830000000000000000000000c5483c28305c4483c0ca05c3483c2830500000000000cb0cc170622c6c141890e800000000000c45300ca168c35300ca16800000000000cb0cc170622c6c141890e800000000000c45300ca168c35300ca16800000000000c7c141890e8c6c141890e800000000000c46300c6321c10d8246c2400000000000c7c1818c0e1c663018c0e100000000000c4606c03321c10c560cc2200000000000c7c1818c0e1c663018c0e100000000000c4606c03321c10c560cc2200000000000cb0d814cc22c6c1414a0e800000000000c45300ca168c35300ca16800000000000c7c1818c0e1c663018c0e100000000000c4603c06321c10c560cc2200000000000c7c0c4850e8c6c0c4850e800000000000c4606c03321c1243c181a400000000000c76303060e1c660cc060e100000000000c4630183321c1303158c2200000000000c76303060e1c660cc060e100000000000c4198c03321c1303158c2200000000000c7c0660c0e1c660cc050e200000000000c4c18183321c1603305c2200000000000c71b060c0e1c660c1b00e100000000000c4c18183321c1603305c2200000000000c7c0560c0e2c660cc060e100000000000c4603c06321c1283605c2400000000000cb0d42701a8c6c120cc16800000000000c417048c0e8c3c110cc1a800000000000c7c120cc168c6c120cc16800000000000c46300cc1a1c10e844c1b000000000000c7c180cc162c66300cc16200000000000c46300cc1a1c10e160c1b000000000000c7c180cc162c66300cc16200000000000c4606c0c0e1c10d884c1b0c2c059182830000000000000000000000c5483c28305c4483c28305c3483c0ca0500000000000cb0d814cc22c6c140ca16800000000000c417048c0e8c35300c91a800000000000c7c140ca168c6c140ca16800000000000c46300cc1a1c10f02581a400000000000c7c180c6321c66300c632100000000000c46300cc1a1c10c5c1832200000000000c7c180c6321c66300c632100000000000c4606c0c0e1c10c5c1832200000000000c7c18183321c6c1818332100000000000c460cc031a1c1143c1832200000000000c7c06603321c6606c0332100000000000c4318c031a1c1143c1832200000000000c7c06603321c6606c0332100000000000c43181b00e1c10d817032200000000000c7630183321c6c1818332100000000000c43181b00e1c10f015832200000000000c7630183321c6c1818332100000000000c43181b00e1c114363032200000000000c7630183321c6c1818332100000000000c43181b00e1c10d817032200000000000c7c06603321c6606c0332100000000000c460a1700e4c160317032200000000000c71b0603321c6198c0332100000000000c46031b0321c160317032200000000000c7c03198321c66031b032100000000000c4c18183321c10f060532200000000000c7c03606321c6603c0632100000000000c40d8c06321c10f060532200000000000c7c18183321c6c1818332100000000000c460cc031a1c1143c1832200000000000c73306031a1c660cc031a100000000000c4318c031a1c1143c1832200000000000c76303031a1c6318c031a100000000000c43180f01a1c10f015832200000000000c76303031a1c660cc031a100000000000c43180f01a1c114333062200000000000c76303031a1c660cc031a100000000000c43180f01a1c10d817032200000000000c76303031a1c660cc031a100000000000c4318c031a1c114363032200000000000c71b0603321c660cc031a100000000000c46031b0321c160317032200000000000c7c05603322c660cc031a100000000000c46031b0321c12436301a400000000000c7c0360c1a1c6603c0532200000000000c4c18183321c10f030562200000000000c7c0360c1a1c66031b032100000000000c4630183321c10f060532200000000000c7c180c6321c66300c6321c5603c0632100000000000c10c5c1832200000000000c7c18183321c6c18183321c5606c0332100000000000c1143c1832200000000000c7c06603321c6606c03321c563018332100000000000c1143c1832200000000000c7630183321c6c18183321c5198c0332100000000000c10f015832200000000000c7c06603321c6606c03321c5c1818332100000000000c1603c0532200000000000c71b0603321c6198c03321c5c1818332100000000000c10f060532200000000000c7c03606321c6603c06321c5603c0632100000000000c1c0360532200000000000c7c18183321c6c18183321c560cc031a100000000000c1143c1832200000000000c73306031a1c6318c031a1c53180f01a100000000000c10f015832200000000000c76300c6321c660cc031a1c53180f01a100000000000c1143c1832200000000000c7c06603321c660cc031a1c53180f01a100000000000c1143c1832200000000000c76303031a1c6603c06321
def hw_16 : ℕ := 0xc11832706240000000000000000000000c6c183031a1c560cc031a1c460cc031a1c11436302a40000000000000000000000c6c0c6031a1c53306031a1c43036301a1c1283c056240000000000000000000000c6c183031a1c53306031a1c43180f01a1c11890f06240000000000000000000000c6c183031a1c53306031a1c43180f01a1c10d82701a40000000000000000000000c63180f01a1c53180f01a1c43306031a1c12b00c56240000000000000000000000c660c0f01a1c53180f01a1c4318c031a1c10cac056240000000000000000000000c660c0f01a1c53180f01a1c43306031a1c10d8c091a40000000000000000000000c660c0f01a1c53180f01a1c43036301a1c10c9c181a4d5c0389830500000000000cec09a1418300000000000c4505c28283c3505c2828300000000000cb1890f062400000000000c5c141890e8c41b05090e8c31b05090e800000000000cb2850f062400000000000c5c141890e8c4c065090e8c31b05090e8c2c2830644300000000000c6530a0a143c5530285a0300000000000c3530a0528300000000000cb143c0a62400000000000c5c142850e8c4c123050e8c34b03050e800000000000cb143c0a62400000000000c5c123050e8c45302850e8c3c142850e800000000000cb143c0a62400000000000c5c123050e8c4c142850e8c35302850e800000000000cb0c91b062400000000000c5c142850e8c45302850e8c3c142850e800000000000cb28317062400000000000c5506c090e8c4c0548c0e8c3c0548c0e800000000000cb0ca17062400000000000c5506c090e8c4194c090e8c3194c090e800000000000cb28317062400000000000c5194c090e8c4506c090e8c3506c090e800000000000cb18327062400000000000c5c141890e8c4506c090e8c3c065090e800000000000cb2850f062400000000000c5c141890e8c4c065090e8c31b05090e800000000000c7c0c6031a100000000000c563018c0e1c4606c0c0e1c10cc17062200000000000c7c183031a100000000000c563014c0e2c4c141890e8c10cc17062200000000000c7c183031a100000000000c5606c0c0e1c463018c0e1c10cc17062200000000000cb243c0662400000000000cf60a143c24c4c142850e8c3c113060e800000000000cb2431b062400000000000cd60a0f0164c4c142850e8c3c142460e800000000000cb28317062400000000000c5506c090e8c4505c0a0e8c3505c0a0e800000000000cb28317062400000000000c5506c090e8c4194c090e8c3505c0a0e800000000000cb1890f062400000000000c5c141890e8c41b05090e8c3c1414a0e800000000000cb1890f062400000000000c5c141890e8c41b05090e8c353014a0e800000000000c7c180cc1a100000000000c5c141890e8c463014c0e2c10f014c62200000000000c7c180cc1a100000000000c563018c0e1c4606c0c0e1c10c5c0c62200000000000c7c0660c0e100000000000c563018c0e1c4606c0c0e1c10c5c0c62200000000000cb0d8246c2400000000000c5505c0a0e8c4505c0a0e8c3194c090e800000000000cb0d8246c2400000000000c5c1414a0e8c453014a0e8c31b05090e800000000000c7c0c6060e100000000000c563018c0e1c4606c0c0e1c10c5c0c62200000000000c7c0c6031a100000000000c5c0c4850e8c460cc050e2c1303c0562200000000000c7c183031a100000000000c560cc060e1c460c1b00e1c130317062200000000000c73301980e100000000000c560cc060e1c460c1b00e1c130317062200000000000c7c183050e200000000000c560cc050e2c4c0c4850e8c1483305c2800000000000c7c1818c0e100000000000c560c1b00e1c460cc060e1c114360cc2200000000000c7c183060e100000000000c560cc060e1c460cc060e1c114360cc2200000000000cb0c5c1888cc6c1414aa0300000000000c4530285a03c3530285a0300000000000cb0c5c1888cc6c1414aa0300000000000c4530285a03c3530285a0300000000000cb0c91b062400000000000c55302850e8cc6090f01a4c3c120cc16800000000000cb0d81702a400000000000c51b044c0e8c4c120cc168c3c120cc16800000000000cb0d81702a400000000000c517048c0e8c44b00cc168c3c120cc16800000000000cb1436302a400000000000c5505c0a0e8c4483c0c168c3c120cc16800000000000cb1436302a400000000000c5194c090e8c4c120cc168c34b00cc16800000000000c7c181890e400000000000c56300cc1a1c4603c0c162c10c9c141a800000000000c7c1814a0e400000000000c563014c0e2c4c120cc168c10cc1704a800000000000c7c066090e400000000000c5606c0c0e1c46300cc162c10d42701a800000000000cb0d1c06a0cc6c12305a0300000000000c4530285a03c3c11306a0300000000000cb0c91b062400000000000c55302850e8c4530283168c35300ca16800000000000cb0d81702a400000000000c51b044c0e8c45300ca168c35300ca16800000000000cb0d81702a400000000000c51b044c0e8c45300ca168c35300ca16800000000000cb0d81702a400000000000c5506c090e8c45300ca168c3c140ca16800000000000cb0d81702a400000000000c5506c090e8c4c140ca168c35300ca16800000000000c7c1818c0e100000000000c5606c0c0e1c46300c6321c10c560cc2200000000000c7c1818c0e100000000000c56300cc1a1c4606c03321c10c560cc2200000000000c7c1818c0e100000000000c5606c0c0e1c4606c03321c10c560cc2200000000000c7c0c6050e200000000000c563018c0e1c4606c03321c10c5c0c4a800000000000c7c0660c0e100000000000c563018c0e1c4606c03321c10d814cc2200000000000c7c0660c0e100000000000c5606c0c0e1c4630183321c10d814cc2200000000000cb0d8246c2400000000000c517048c0e8c45300ca168c35300ca16800000000000cb0d8246c2400000000000c5505c0a0e8c45300ca168c3c140ca16800000000000c7c1818c0e100000000000c56300cc1a1c4603c06321c10c560cc2200000000000c7c0c6060e100000000000c563018c0e1c4603c06321c10cc158c2200000000000c7c183060e100000000000c563014c0e2c4c140ca168c10cc158c2200000000000c7c0c6060e100000000000c560c1b00e1c4606c03321c1303158c2200000000000c7c183060e100000000000c560cc031a1c4630183321c1303158c2200000000000c7c183060e100000000000c560c1b00e1c4198c03321c1303158c2200000000000c7c063180e100000000000c5318c060e1c41980f0321c10d8305c2200000000000c73301980e100000000000c5318c060e1c46031b0321c1303605c2200000000000c7c0660c0e100000000000c5318c050e2c4c18183321c10d8305c2200000000000c763018c0e100000000000c53181b00e1c4630183321c1303605c2200000000000c763018c0e100000000000c53181b00e1c4c18183321c114360cc2200000000000c763018c0e100000000000c53181b00e1c4630183321c10d8305c2200000000000c76303060e100000000000c5318c060e1c4603c06321c114360cc2200000000000cb6032701a400000000000c5483c0c168c4505c0a0e8c3c110cc1a800000000000c7c180cc16200000000000c5603c0c162c46300cc1a1c10f044c1a800000000000c7c180cc16200000000000c5c120cc168c463014c0e2c10f044c1a800000000000c7c180cc16200000000000c56300cc162c4606c0c0e1c10d1c0c1a800000000000cb0d8246c2400000000000c55300ca168c417048c0e8c35300c91a800000000000cb603246c2400000000000c5503c0a168c4505c0a0e8c3c140c91a800000000000
def hw_17 : ℕ := 0xc5606c0c0e1c4605c0c0e2c10c5c182a40000000000000000000000c663018c0e1c5606c0c0e1c4605c0c0e2c10c5c182a40000000000000000000000c663018c0e1c5605c0c0e2c4606c0c0e1c10c5c182a40000000000000000000000c6c1818c0e1c560cc060e1c460cc060e1c1143c182a40000000000000000000000c66300cc1a1c90d8246c24c463014c0e2c10f01582a40000000000000000000000c66300cc1a1c563018c0e1c4606c0c0e1c10c5c182a40000000000000000000000c660cc060e1c563018c0e1c4318c060e1c1143c182a40000000000000000000000c6603c0c1a1c5318c060e1c463018c0e1c10f01582a40000000000000000000000c63306060e1c56063300e1c41983300e1c12850f06240000000000000000000000c6c0c6031a1c5c0c6060e1c43066300e1c1283c056240000000000000000000000c6c183031a1c5c0c6060e1c418c6300e1c12850f06240000000000000000000000c63181b00e1c5c0c6060e1c418c6300e1c11436302a40000000000000000000000c63180f01a1c53066300e1c43306060e1c1283c056240000000000000000000000c6c183050e2c53066300e1c4c0c6060e1c1503285c280000000000000000000000c6c183050e2c518c6300e1c4c0c6060e1c1183609c240000000000000000000000c63306060e1c5c0c6060e1c460cc060e1c1143c182a40000000000000000000000c6c183060e1c560cc060e1c4c0c6060e1c1183258c240000000000000000000000c6c183060e1c560cc060e1c460cc060e1c1183609c24c2c2460a0c50000000000000000000000c54b0a0c143c44b0328143c34b0a0c1430000000000000000000000ca0c5c182a4c56303060e1c46300cc162c10d13301a80000000000000000000000ca0c5c182a4c56303060e1c46300cc162c10d13301a80000000000000000000000ca0c91b0624c56303060e1c80d13301a8c10c96301a40000000000000000000000ca0d81702a4c56300cc1a1c46300cc162c10d82701a40000000000000000000000ca0d81702a4c56300cc1a1c46300cc162c10d82701a40000000000000000000000ca0d81702a4c56300cc1a1c46300cc162c10d82701a40000000000000000000000c66301890e4c56300cc1a1c4603c0c162c10c96301a40000000000000000000000c66301890e4c56300cc1a1c4603c0c162c10c96301a40000000000000000000000c66301890e4c5606c0c0e1c46300cc162c10d82701a40000000000000000000000c6c181890e4c5318c060e1c4603c0c162c12436301a40000000000000000000000c6198c090e4c5c1814c0e2c4c180cc162c16032701a40000000000000000000000c6605c0a0e4c5c1818c0e1c4603c0c162c12436301a40000000000000000000000ca0c9c06624c56303050e2c4630183321c10d1306c28c2c2460a0c50000000000000000000000c54b0a0c143c44b0a0c143c34b03281430000000000000000000000ca0c91b0624c563018c0e1c4630183321c10c9606c240000000000000000000000ca0d81702a4c56300cc1a1c46300c6321c10d8246c240000000000000000000000ca0d81702a4c56300cc1a1c46300c6321c10d8246c240000000000000000000000ca0d81702a4c56300cc1a1c46300c6321c10d8246c240000000000000000000000ca0d81702a4c56300cc1a1c46300c6321c10d8246c240000000000000000000000c663018c0e1c5606c0c0e1c46300c6321c10c560ac240000000000000000000000c663018c0e1c5606c0c0e1c46300c6321c10c560ac240000000000000000000000c663018c0e1c56300cc1a1c4606c03321c10c9606c240000000000000000000000c663018c0e1c5606c0c0e1c4606c03321c10d8246c240000000000000000000000c6c1818c0e1c5c180cc1a1c4198c03321c1243606c240000000000000000000000c6c1818c0e1c5198c0c0e1c4c180c6321c10c9606c240000000000000000000000c6c1818c0e1c56300cc1a1c46300c6321c10d8246c240000000000000000000000c6198c0c0e1c5c1818c0e1c4603c06321c160314ac240000000000000000000000c6198c0c0e1c5603c0c1a1c4c18183321c1603246c240000000000000000000000c6318c050e2c5c1818c0e1c4630183321c1243606c240000000000000000000000ca0d8246c24c56300cc1a1c46300c6321c10f02581a40000000000000000000000ca0d8246c24c56300cc1a1c46300c6321c10f02581a40000000000000000000000c663018c0e1c5606c0c0e1c46300c6321c10f02581a40000000000000000000000c663018c0e1c56300cc1a1c4603c06321c10c9c181a40000000000000000000000c6c1818c0e1c5318c060e1c4603c06321c10c9c181a40000000000000000000000c660cc060e1c5c1818c0e1c4603c06321c1243c181a40000000000000000000000c6318c060e1c5603c0c1a1c46300c6321c10f02581a40000000000000000000000c6c0c6060e1c5c0c6031a1c4606c03321c1243c181a40000000000000000000000c6c183060e1c53066300e1c41b0603321c12850d8c240000000000000000000000c6c183060e1c5c0c6031a1c4198c03321c12436301a40000000000000000000000c66063300e1c53306060e1c41980f0321c12580f01a40000000000000000000000c63066300e1c53180f01a1c41b0603321c10d8c091a40000000000000000000000c66063300e1c53306050e2c4c180c6321c10d8285c240000000000000000000000c660c1b00e1c53306050e2c4330603162c10d8285c240000000000000000000000c6c0c6060e1c53306060e1c4603c06321c1243c181a40000000000000000000000c6c183060e1c53306060e1c4c180c6321c11890d8c240000000000000000000000c6c183060e1c53306060e1c46300c6321c10d8285c240000000000000000000000c66300cc162c5603c0c162c46300cc1a1c10f044c1a80000000000000000000000c6c180cc162c5603c0c162c4318c060e1c10f044c1a80000000000000000000000c6603c0c162c5c180cc162c4c1814c0e2c10f044c1a80000000000000000000000c6603c0c162c5603c0c162c4c1818c0e1c1c0344c1a80000000000000000000000ca0d8246c24c56300c6321c46300cc1a1c10f02581a40000000000000000000000c66300c6321c5603c06321c46300cc1a1c10f02581a40000000000000000000000c6c180c6321c5603c06321c4318c060e1c10f02581a40000000000000000000000c6603c06321c5c180c6321c40d8c0c1a1c1243c181a40000000000000000000000c6603c06321c5603c06321c4c1818c0e1c1c032581a40000000000000000000000c6c180c6321c5c06603321c418c6300e1c1243c181a40000000000000000000000c6c18303162c5606c03321c4c0c6031a1c15032701a80000000000000000000000c6c18183321c5198c03321c4c0c6031a1c11436302a40000000000000000000000c6c06603321c5c180c6321c43306050e2c12580f01a40000000000000000000000c6c06603321c51b0603321c43180f01a1c10d82701a40000000000000000000000c6c18183321c5330603162c43306050e2c10d82701a40000000000000000000000c66060f0321c51980f0321c43306060e1c10d8c091a40000000000000000000000c6c180c6321c5c180c6321c43306060e1c12700d81a40000000000000000000000c6c180c6321c56300c6321c4318c060e1c10c9c181a40000000000000000000000c6c180c6321c56300c6321c43306060e1c10d8c091a40000000000000000000000c63306031a1c5c0c6031a1c460cc031a1c1243c181a40000000000000000000000c6c183031a1c560cc031a1c4c0c6031a1
def hw_18 : ℕ := 0xc66300cc1a1c90d81702a4c463014a0e4c10f01582a40000000000000000000000c66300cc1a1c90d81702a4c463014a0e4c10f01582a40000000000000000000000c66300cc1a1c56301890e4c4606c090e4c10c5c182a40000000000000000000000c66300cc1a1c56301890e4c4606c090e4c10c5c182a40000000000000000000000c66300cc1a1c56301890e4c4606c090e4c10c5c182a40000000000000000000000c66300cc1a1c56301890e4c4606c090e4c10c5c182a40000000000000000000000c6606c0c0e1c56301890e4c4606c090e4c10c5c182a40000000000000000000000c6606c0c0e1c56301890e4c4606c090e4c10c5c182a40000000000000000000000c6318c060e1c5c181890e4c4198c090e4c1143c182a40000000000000000000000c6606c0c0e1c5606c090e4c46301890e4c10d81702a40000000000000000000000c6c1814c0e2c5198c090e4c4c181890e4c11832706240000000000000000000000c6c1818c0e1c5605c0a0e4c4605c0a0e4c11436302a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c1230318900000000000c548c143a24c2c03306509c2c123050c900000000000c090560348c00000000000d2c0360c183c290a143518c29182850d100000000000c091828344600000000000c291818344cc2c1818314cc2c182850c500000000000c090560a44300000000000c2918283445c2c18283145d2c0330560ac2c242850d80000000000000000000000c54b0305a03c44b0305a03c34b0305a0300000000000cb0c9c1890600000000000c5530285a03c44b0305a03c3c12305a030000000000000000000000ca0c9c181a4c56303060e1c46303050e2c10c9c066240000000000000000000000c6630283164c56303060e1c80c9c06624c10c9c066240000000000000000000000c6630283164c56303060e1c80c9c06624c10c9c066240000000000000000000000c6630283164c56303060e1c46303050e2c10c9c0662400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c1428318900000000000c548c143a24c2c0c0c6509c2c142850c900000000000c090660344c00000000000d2c03318183c2906243518c29182850d100000000000c089830344600000000000c290660344cc2c0660314cc2c182850c500000000000c090660944300000000000c2918283445c2c18283145d2c060cc609c2c2460a0c50000000000000000000000c54b0305a03c44b0305a03c34b0305a0300000000000cb0c9c1890600000000000c54b0305a03c4530285a03c3530285a0300000000000cb0c9c1890600000000000c5c12305a03c4530285a03c3530285a030000000000000000000000ca0c9c181a4c56303060e1c463018c0e1c10c91b06240000000000000000000000ca0c9c181a4c56303060e1c463018c0e1c10c91b06240000000000000000000000c66303031a1c90c5c182a4c463018c0e1c10c52b06240000000000000000000000c66303031a1c90c5c182a4c463018c0e1c10c52b06240000000000000000000000c66303031a1c56303060e1c80c56302a4c10c91b06240000000000000000000000c66303031a1c56303060e1c463018c0e1c10c91b062400000000000cb0d1330a0600000000000c5530285a03c4530285a03c3530285a030000000000000000000000ca0c91b0624c56303060e1c463018c0e1c10c91b06240000000000000000000000c66303031a1c90c9198c24c463018c0e1c10c56302a40000000000000000000000c66303031a1c56303060e1c80c91b0624c10c56302a40000000000000000000000ca0d82701a4c56300c6264c46300c52a4c10f02466240000000000000000000000ca0d82701a4c56300c6264c46300c52a4c10f02466240000000000000000000000c6630183321c5606c0c0e1c4605c0c0e2c10c56302a40000000000000000000000c6630183321c5606c0c0e1c4605c0c0e2c10c56302a40000000000000000000000c6630183321c5606c0c0e1c4605c0c0e2c10c56302a40000000000000000000000c6630183321c5605c0c0e2c4606c0c0e1c10c56302a40000000000000000000000c6630183321c5605c0c0e2c4606c0c0e1c10c56302a40000000000000000000000c6630183321c5605c0c0e2c4606c0c0e1c10c56302a40000000000000000000000c6630183321c5605c0c0e2c4606c0c0e1c10c56302a40000000000000000000000c6630183321c5606c0c0e1c4606c0c0e1c10c56302a40000000000000000000000c6630183321c5606c0c0e1c4606c0c0e1c10c56302a40000000000000000000000c6c18183321c560cc060e1c4198c0c0e1c11436302a40000000000000000000000c6605c03322c563018c0e1c4606c0c0e1c10c9c066240000000000000000000000c6605c03322c563018c0e1c4606c0c0e1c10c9c066240000000000000000000000c6606c03321c563018c0e1c4606c0c0e1c10d81702a40000000000000000000000c660cc031a1c5c1818c0e1c4198c0c0e1c1243c066240000000000000000000000c6630143322c563014c0e2c80d81702a4c10cc1704a80000000000000000000000c6606c03321c5606c0c0e1c463018c0e1c10d81702a40000000000000000000000c6318c031a1c5318c060e1c463018c0e1c10f02466240000000000000000000000c660cc031a1c5318c060e1c4c1818c0e1c10ca1706240000000000000000000000c660cc031a1c5318c060e1c463018c0e1c10d81702a40000000000000000000000c660cc031a1c5318c060e1c4318c050e2c11436302a40000000000000000000000c66303050e2c90c9c06624c46303060e1c10d1306c2800000000000cb0d1330a0600000000000c5530285a03c4530285a03c3530246a030000000000000000000000c663018c0e1c90c91b0624c46303060e1c10c560ac240000000000000000000000ca0d82701a4c56300c52a4c46300c6264c10f02466240000000000000000000000c663018c0e1c5606c0c0e1c4605c0c0e2c10f02466240000000000000000000000c663018c0e1c5606c0c0e1c4605c0c0e2c10f02466240000000000000000000000c663018c0e1c5606c0c0e1c4605c0c0e2c10f02466240000000000000000000000c663018c0e1c5606c0c0e1c4605c0c0e2c10f02466240000000000000000000000c663018c0e1c5606c0c0e1c4606c0c0e1c10c9c066240000000000000000000000c6c1818c0e1c5198c0c0e1c460cc060e1c1143c0a6240000000000000000000000c66300cc1a1c90d81702a4c463014c0e2c10f014a6240000000000000000000000c66300cc1a1c90d81702a4c463014c0e2c10f014a6240000000000000000000000c66300cc1a1c563018c0e1c4606c0c0e1c10c9c066240000000000000000000000c6606c0c0e1c563018c0e1c4606c0c0e1c10c9c066240000000000000000000000c6c180cc1a1c5c1818c0e1c4318c060e1c1243c066240000000000000000000000c6c180cc1a1c563018c0e1c4318c060e1c10c9c066240000000000000000000000c6606c0c0e1c563018c0e1c4318c060e1c10c9c066240000000000000000000000c6603c0c1a1c5198c0c0e1c4c1818c0e1c10f02466240000000000000000000000c6c1818c0e1c5318c050e2c4318c060e1c10f02466240000000000000000000000ca0d82641b0c56300c6264c46300c6264c10f02466240000000000000000000000c663018c0e1
def hw_19 : ℕ := 0xc1243c066240000000000000000000000c660cc031a1c5c1818c0e1c4603c0c1a1c1243c066240000000000000000000000c6318c031a1c5603c0c1a1c463018c0e1c10f02466240000000000000000000000c6318c031a1c5603c0c1a1c4c1818c0e1c10f02466240000000000000000000000c6318c031a1c5c1818c0e1c463018c0e1c10f02466240000000000000000000000c6c0c6031a1c53306060e1c4198c0c0e1c1243c066240000000000000000000000c6c183031a1c53306060e1c4c180cc1a1c11890f06240000000000000000000000c6c183031a1c53306060e1c46300cc1a1c11890f06240000000000000000000000ca243c06624c9243c06624c4c183060e1c1443306c2800000000000cb0d1a30306c6c142a8143c55302a814300000000000c35302a81430000000000000000000000ca0c91b0624c563018c0e1c46303060e1c10c9606c240000000000000000000000ca2431b0624c92431b0624c4c183060e1c1443306c280000000000000000000000ca283170624c5603c0c1a1c4c180cc1a1c1c032466240000000000000000000000ca283170624c5c180cc1a1c4c180cc1a1c10f02466240000000000000000000000c6c1818c0e1c5603c0c1a1c4318c060e1c10f02466240000000000000000000000c6c1818c0e1c5198c0c0e1c4318c060e1c10f02466240000000000000000000000c6603c0c1a1c5c1818c0e1c40d8c0c1a1c1243c066240000000000000000000000c6198c0c0e1c5c1818c0e1c4c1814c0e2c1243c066240000000000000000000000c6603c0c1a1c5603c0c1a1c4c1818c0e1c1c032466240000000000000000000000c6603c0c1a1c5603c0c1a1c4c1818c0e1c1c032466240000000000000000000000c6c180cc1a1c5c180cc1a1c43306060e1c12700c66240000000000000000000000c6c180cc1a1c51b060c0e1c4318c060e1c10c9c066240000000000000000000000c6c0660c0e1c56300cc1a1c43306060e1c10c9c066240000000000000000000000ca0d8246c24c5c180cc1a1c46300cc1a1c10f02466240000000000000000000000c6c1818c0e1c5318c060e1c4318c060e1c10f02466240000000000000000000000c6318c060e1c5c1818c0e1c40d8c0c1a1c1243c066240000000000000000000000c6603c0c1a1c5603c0c1a1c4c1818c0e1c1c032466240000000000000000000000c6c0c6060e1c53306060e1c4318c060e1c10c9c066240000000000000000000000c6c0c6031a1c5c0c6031a1c4306c180e1c1285c036240000000000000000000000c6c183031a1c5306c180e1c418c6300e1c12850f06240000000000000000000000c63301980e1c5c0c6031a1c418cc180e1c12850f06240000000000000000000000c6c183050e2c5306c180e1c4c0c6031a1c1506243c280000000000000000000000c6c1818c0e1c518cc180e1c4c0c6031a1c1183609c240000000000000000000000c6c183060e1c5305c180e2c4305c180e2c1183609c2400000000000cb243c1890600000000000cd60ac05903c4c14283a05c3c14283a0500000000000cb0c9c1890600000000000c5c14283a05c4530283a05c3c14283a0500000000000000000000000000000000000000000000000000000000000000000000000000000c2c0c1830d8c0a0a60550300000000000c0918286443c091824644300000000000000000000000000000000000000000000000000000000000000000000000000000c090a605503c550632884300000000000c2a03314485c2a0c0d244500000000000c090a611183c2c0c28350500000000000c2c06303158c2c0a14315800000000000c090a611143c2c0c2910c500000000000c2c0a1450d8d6c0318c0d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f029890600000000000c2a03306458c450a143a24c350a143a2400000000000c0a140c644c00000000000d2c0360c183c2a03306511c29182850d100000000000c0a1428344600000000000c291818344cd3c03198305c3506a0984300000000000c0a1428544300000000000c2918283445c3506a090e1d2c0330660900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c1230318900000000000c2a03306458c2c03306509c2c123050c900000000000c0a140c644c00000000000d2c0360c183c2a03306511c29182850d100000000000c0a1428344600000000000c291818344cc2c1818314cc2c182850c500000000000c0a1428544300000000000c2918283445c2c18283145d2c0330660900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c1428318900000000000c2a0c183458c2c0c183509c2c142850c900000000000c090660344c00000000000d5c060cc609c2a0c183511c2a142850d100000000000c0a1428344600000000000c2a1418344cc2c1818314cc2c182850c500000000000c0a1428544300000000000c2a14283445c2c18283145d6c180cc18300000000000cb0c9c1890600000000000c5530189a03c453014aa03c353014aa0300000000000cb0c9c1890600000000000c5530189a03c453014aa03c353014aa0300000000000cb0c9c1890600000000000c5c14189a03c453014aa03c3c1414aa030000000000000000000000c66300cc1a1c90c56302a4c463014a0e4c10c5c182a400000000000cb243c1890600000000000c5c14189a03c4c1414aa03c353014aa030000000000000000000000c66300cc1a1c56301890e4c80c5c182a4c10c5c182a40000000000000000000000c66300cc1a1c56301890e4c80c5c182a4c10c5c182a40000000000000000000000c66300cc1a1c56301890e4c463014a0e4c10c5c182a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0cac1890600000000000c2a0c0c6458c450a143a24c3509183a2400000000000c0a0650344c00000000000d2c03318183c2a0c0c6511c2a142850d100000000000c0a1230344600000000000c290660344cd3c060d8305c3506a0984300000000000c0a1230544300000000000c2a14283445c3506a090e1d2c0330660900000000000cb0c9c1890600000000000c553014aa03c4530189a03c3530189a0300000000000cb243c1890600000000000cd60ac05903c4c14189a03c3c14189a0300000000000cb243c1890600000000000c5c1414aa03c4c14189a03c3530189a030000000000000000000000c66303060e1c90c5c182a4c46301890e4c10c52b06240000000000000000000000c66303060e1c90c5c182a4c46301890e4c10c52b062400000000000cb443330a0600000000000c5c14189a03c4530189a03c3c14189a030000000000000000000000c66303060e1c90c91b0624c46301890e4c10c56302a40000000000000000000000c663018c0e1c5606c090e4c4605c0a0e4c10c5c182a40000000000000000000000c663018c0e1c5606c090e4c4605c0a0e4c10c5c182a40000000000000000000000c663018c0e1c5605c0a0e4c4606c090e4c10c5c182a40000000000000000000000c663018c0e1c5606c090e4c4606c090e4c10c5c182a40000000000000000000000c66300cc1a1c90d81702a4c463014a0e4c10f01582a400000000000
def hw_20 : ℕ := 0xc56303031a1c46303031a1c10c91b06240000000000000000000000ca0c9c06624c56303031a1c46303031a1c10c91b06240000000000000000000000c66300cc1a1c90c91b0624c46303031a1c10c5c0a62400000000000cb0d1c2830600000000000c5c142a8143c4c12328143c34b03281430000000000000000000000c66300cc1a1c56303031a1c80c5c0a624c10c5c0a6240000000000000000000000c66300cc1a1c56303031a1c80c5c0a624c10c5c0a6240000000000000000000000c66300cc1a1c56303031a1c46303031a1c10c5c0a6240000000000000000000000c6c180cc1a1c5c183031a1c46303031a1c1143c0a6240000000000000000000000c6c180cc1a1c56303031a1c8143c0a624c1143c0a6240000000000000000000000c6c180cc1a1c56303031a1c4c183031a1c1143c0a6240000000000000000000000c6c180cc1a1c56303031a1c46303031a1c1143c0a62400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0e853028600000000000c2a0c0d2158c450a1680e4c35091a80e400000000000c0a065110cc00000000000d2c03306603c2a060d4311c2a1428315100000000000c0a123110c600000000000c2a140d214cd3c0660c0c5c350aa2114300000000000c0a1231114300000000000c2a140d2245c3506a090e1d2c063180c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c0360c183c0c06503309c0c12303189c0c123050c90000000000000000000000c0c0650324cc0c06603305c0c0a603185c0c0a6050c50000000000000000000000c0c12303246c0c0a603146c0c18303183c0c183050c30000000000000000000000c0c12305243c0c0a605143c0c183050c3d2c0330660900000000000cb0d1c2830600000000000c54b0328143c45302a8143c35302a81430000000000000000000000ca0c9c06624c56303031a1c46303031a1c10c91b06240000000000000000000000ca0c9c06624c56303031a1c46303031a1c10c91b062400000000000cb0d1c2830600000000000c5c12328143c4c142a8143c35302a81430000000000000000000000c66303060e1c90c5c0a624c46303031a1c10c52b06240000000000000000000000c66303060e1c90c5c0a624c46303031a1c10c52b06240000000000000000000000c66303060e1c56303031a1c46303031a1c10c91b06240000000000000000000000c6c183060e1c9143c0a624c46303031a1c11432b06240000000000000000000000c6c183060e1c9143c0a624c4c183031a1c11432b06240000000000000000000000ca0c9198c24c56303031a1c46303031a1c10c91b062400000000000cb443a3030600000000000c5c142a8143c45302a8143c3c142a81430000000000000000000000c66303060e1c90c91b0624c46303031a1c10c52b06240000000000000000000000c66303060e1c56303031a1c80c91b0624c10c91b06240000000000000000000000c6c183060e1c90c91b0624c46303031a1c11432b06240000000000000000000000c6c1818c0e1c5318c031a1c4318c031a1c1143c0a6240000000000000000000000c6c1818c0e1c5318c031a1c4318c031a1c1143c0a6240000000000000000000000c6c1818c0e1c5318c031a1c4318c031a1c1143c0a6240000000000000000000000c6c1818c0e1c5318c031a1c4318c031a1c1143c0a6240000000000000000000000c6c1818c0e1c560cc031a1c460cc031a1c1143c0a6240000000000000000000000c6c1818c0e1c560cc031a1c460cc031a1c1143c0a6240000000000000000000000c6603c0c1a1c9283170624c4c1814a0e4c1c0314a6240000000000000000000000c6318c060e1c5c181890e4c463014a0e4c10f014a6240000000000000000000000c6318c060e1c5c181890e4c4318c031a1c10f014a6240000000000000000000000c660cc060e1c5c181890e4c4c1814a0e4c12831706240000000000000000000000c660cc060e1c56301890e4c4318c031a1c1143c0a6240000000000000000000000c660cc060e1c56301890e4c4318c031a1c1143c0a6240000000000000000000000c660cc060e1c56301890e4c4318c031a1c1143c0a6240000000000000000000000c6603c0c1a1c560ac03164c4c181890e4c1c0314a6240000000000000000000000c6318c060e1c5c1814a0e4c4c181890e4c10f014a6240000000000000000000000c6603c0c1a1c5318c031a1c46301890e4c10f014a6240000000000000000000000c6603c0c1a1c5318c031a1c4c181890e4c10f014a6240000000000000000000000c6318c060e1c5c181890e4c46301890e4c10f014a6240000000000000000000000c6c1818c0e1c5318c031a1c4318c031a1c10f014a6240000000000000000000000c63306060e1c5c0c6031a1c460cc031a1c1143c0a6240000000000000000000000c6c183060e1c560cc031a1c4c0c6031a1c11832706240000000000000000000000c6c183060e1c560cc031a1c460cc031a1c1183270624c2c242836050000000000000000000000cd268506c03c44b0a0c143c34b0a0c1430000000000000000000000ca0c5c0a624c56303060e1c46303050e2c10c9c066240000000000000000000000ca143c0a624c5c183060e1c8243c06624c1243c066240000000000000000000000ca143c0a624c5c183060e1c4c183050e2c1243c066240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0c0c6609c2906243618c2c140c6309c2c142831490000000000000000000000c2906243618d5c0c183609c2906603311c29182831510000000000000000000000c2c140c624cc290660344cc2c06603305c2c182831450000000000000000000000c2c14283245c2918283445c2c18283145d2c060cc609c2c242836050000000000000000000000c54b0a0c143c44b0328143c34b0a0c14300000000000cb0d1c28306c6c1232814300000000000c45302a8143c35302a81430000000000000000000000ca0c5c0a624c56303060e1c463018c0e1c10c91b06240000000000000000000000ca0c5c0a624c56303060e1c463018c0e1c10c91b06240000000000000000000000ca143c0a624c5c183060e1c463018c0e1c12431b06240000000000000000000000ca143c0a624c5c183060e1c4c1818c0e1c12431b062400000000000cb0d1a30306c6c142a814300000000000c45302a8143c35302a81430000000000000000000000ca0c91b0624c56303060e1c463018c0e1c10c91b06240000000000000000000000ca0c91b0624c5c183060e1c463018c0e1c12431b06240000000000000000000000ca283170624c5603c0c1a1c4c180cc1a1c1c032466240000000000000000000000ca0ca170624c5c180cc1a1c46300cc1a1c10f02466240000000000000000000000c6c181890e4c5318c060e1c4198c0c0e1c10f02466240000000000000000000000ca283170624c5c180cc1a1c4c180cc1a1c1243c066240000000000000000000000c6c181890e4c5318c060e1c4603c0c1a1c10c9c066240000000000000000000000c6c181890e4c5318c060e1c4c180cc1a1c10c9c066240000000000000000000000c6c181890e4c5318c060e1c46300cc1a1c10c9c066240000000000000000000000c660cc031a1c5c1818c0e1c4603c0c1a1
def hw_21 : ℕ := 0xc0a0c49114300000000000c29180d2245c3506a090e1d2c0c1980c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca0f028662400000000000c0c0c1940c9c0c0c4860c9c0c0c4850c900000000000c0a141910cc00000000000c0c181850ccc0c180c6285c0c1818324500000000000c0a0c4910c600000000000c0c180c6246c0c180c6303c0c1814330300000000000c0a0c49114300000000000c0c18185243c0c18143303d2c0c1980c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca0ca606c2400000000000c0c0c1940c9c0c0c4860c9c0c0c4850c900000000000c0a141910cc00000000000c0c181850ccc0c180c6285c0c1818324500000000000c0a0c4910c600000000000c0c180c6246c0c180c6303c0c1814330300000000000c0a0c49114300000000000c0c18185243c0c18143303d4c0c6030c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ce60a185c2100000000000c5c122a8145c4c122a8145c2c1418324900000000000c5c1228916400000000000d160a1540f0c4c122680c6c291118325800000000000c4c1228916400000000000c29050d260cc2c050c660cc3c1226814300000000000c3c1228916400000000000c29050d2609c2c050c6609ce60a1540f000000000000cb0d1c2830600000000000c55302a8143c45302a8143c35302a81430000000000000000000000ca0c9606c24c5630283164c4630283164c363028316400000000000cb443c2830600000000000cd60a164c03c4c142a8143c3c142a814300000000000cb443c2830600000000000c5c142a8143c45302a8143c3c142a81430000000000000000000000c66303060e1c90c5c0a624c4630283164c10c5c0a6240000000000000000000000c66303060e1c90c5c0a624c4630283164c10c5c0a6240000000000000000000000c66303060e1c90c5c0a624c4630283164c10c5c0a6240000000000000000000000c66303060e1c90c5c0a624c4630283164c10c5c0a6240000000000000000000000c66303060e1c5630283164c80c5c0a624c10c5c0a6240000000000000000000000c66303060e1c5630283164c80c5c0a624c10c5c0a6240000000000000000000000c66303060e1c5630283164c4630283164c10c5c0a6240000000000000000000000c6c183060e1c9143c0a624c8143c0a624c1143c0a6240000000000000000000000c6c183060e1c9143c0a624c4c18283164c1143c0a62400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c060d230900000000000c548c1680e4c2c060d4309c2c060d130900000000000c09180d214c00000000000d2c183060c3c290a0d4158c290a14361100000000000c09182910c600000000000c29060d160cc2c060c560cc2c0a14360500000000000c091829114300000000000c290a0d1605c2c0a0c5605d2c0c1580ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c03192309c0c0360630900000000000c0c03294189c0c0a0d414900000000000c09184850ccc0c0329414c00000000000c0c182860c5c0c182460c500000000000c090a6110c6c0c0a2540c600000000000c0c180c3306c0c180c530300000000000c090a611143c0c0a25414300000000000c0c180c5303d4c031983030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c03306609c290a143618c2c03194309c2c123031490000000000000000000000c290a143618d5c060cc609c2918183311c29182831510000000000000000000000c2c0319424cc291818344cc2c18183305c2c182831450000000000000000000000c2c12303245c2918283445c2c18283145d2c033066090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c03306609c2a03306458c2c03194309c2c123031490000000000000000000000c2a03306611d6c0c183609c2918183311c29182831510000000000000000000000c2c0319424cc291818344cc2c18183305c2c182831450000000000000000000000c2c12303245c2918283445c2c18283145d2c033066090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c0360c183c0c140c6309c0c14283189c0c142850c90000000000000000000000c0c140c624cc0c180c6305c0c18283185c0c182850c50000000000000000000000c0c14283246c0c18283146c0c0c603183c0c0c6050c30000000000000000000000c0c14285243c0c18285143c0c0c6050c3d2c033066090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c03306609c0c140c6309c0c14283189c0c142850c90000000000000000000000c0c140c624cc0c180c6305c0c18283185c0c182850c50000000000000000000000c0c14283246c0c18283146c0c0c603183c0c0c6050c30000000000000000000000c0c14285243c0c18285143c0c0c6050c3d2c0330660900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c120c630900000000000c2a0c0d2158c2c060d4309c2c1428314900000000000c09066110cc00000000000d5c0c1980c9c2a060d4311c2a1428315100000000000c0a142910c600000000000c2a140d214cc2c180c614cc2c1828314500000000000c0a1429114300000000000c2a140d2245c2c180c6245d6c0c0c66030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0c183609c0c140c6309c0c14283189c0c142850c90000000000000000000000c0c140c624cc0c06603305c0c18283185c0c182850c50000000000000000000000c0c14283246c0c18283146c0c0c603183c0c0c6050c30000000000000000000000c0c14285243c0c18285143c0c0c6050c3d4c0c0d8183c2c242836050000000000000000000000c54b0328143c44b0328143c34b032814300000000000cb0d1c2830600000000000c55302a8143c4c12328143c3c1232814300000000000cb0d1c2830600000000000c55302a8143c44b0328143c3c123281430000000000000000000000ca0c9c06624c56303031a1c46303031a1c10c91b06240000000000000000000000ca0c9c06624c56303031a1c46303031a1c10c91b06240000000000000000000000ca0c9c06624
def hw_22 : ℕ := 0xc290a0d81510000000000000000000000c2c0319424cc290319844cc2c03198305c2c0a0d81450000000000000000000000c2c120cc245c290a0d8445c2c0a0d8145d2c063036090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0318c609c0c140c6309c0c14283189c0c142850c90000000000000000000000c0c140c624cc0c180c6305c0c18283185c0c182850c50000000000000000000000c0c14283246c0c18283146c0c0c603183c0c0c6050c30000000000000000000000c0c14285243c0c18285143c0c0c6050c3d2c063036090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c060cc609c0c140c6309c0c14283189c0c142850c90000000000000000000000c0c140c624cc0c06603305c0c18283185c0c182850c50000000000000000000000c0c14283246c0c18283146c0c0c603183c0c0c6050c30000000000000000000000c0c14285243c0c18285143c0c0c6050c3d4c180cc1830000000000000000000000ca0c52b0624c56303060e1c46303060e1c10c91b06240000000000000000000000ca0c52b0624c56303060e1c46303060e1c10c91b06240000000000000000000000ca0c52b0624c56303060e1c46303060e1c10c91b06240000000000000000000000c66302850e4c56303060e1c80c91b0624c10c91b06240000000000000000000000c66302850e4c56303060e1c46303060e1c10c91b06240000000000000000000000ca1432b0624c5c183060e1c46303060e1c12431b06240000000000000000000000ca1432b0624c5c183060e1c4c183060e1c12431b06240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c0c603183c0c06503309c0c12303189c0c123050c90000000000000000000000c0c0650324cc0c06603305c0c0a603185c0c0a6050c50000000000000000000000c0c12303246c0c0a603146c0c18303183c0c183050c30000000000000000000000c0c12305243c0c0a605143c0c183050c3d2c063036090000000000000000000000ca0c91b0624c56303060e1c46303060e1c10c91b06240000000000000000000000ca0c91b0624c56303060e1c46303060e1c10c91b06240000000000000000000000c66303060e1c90c91b0624c46303060e1c10c52b06240000000000000000000000c66303060e1c56303060e1c46303060e1c10c91b06240000000000000000000000ca2431b0624c92431b0624c4c183060e1c14431b03280000000000000000000000ca2431b0624c5c183060e1c4c183060e1c12431b06240000000000000000000000ca0c91b0624c56303060e1c46303060e1c10c91b06240000000000000000000000c66303060e1c90c91b0624c46303060e1c10c52b06240000000000000000000000c66303060e1c56303060e1c80c91b0624c10c91b06240000000000000000000000ca0c91b0624c5c183060e1c46303060e1c12431b06240000000000000000000000ce60c1700e2cd60c1700e2c4c182460e4c3c182460e40000000000000000000000ca1890f0624c5c182850e4c42b06050e4c32b06050e40000000000000000000000c6c182850e4c5c182850e4c43306060e1c11910f03280000000000000000000000ca2850f0624c5c182850e4c4c0a6050e4c32b06050e40000000000000000000000c6c0c6060e1c53306060e1c4318c060e1c11890f06240000000000000000000000c6c0c6060e1c53306060e1c4318c060e1c11890f06240000000000000000000000c6c0c6060e1c53306060e1c43306060e1c11890f062400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f062428600000000000c2a060d4258c450a0e8164c350a0e816400000000000c0a141910cc00000000000d2c183060c3c2a060d4311c2a1418325100000000000c0a140d224600000000000c2a140d214cd3c1814c0c6c35282a114300000000000c0a1419124300000000000c2a140d2245c3528283161d2c0c1980c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0348630900000000000c548c0e8164c2c060d4309c2c0c48314900000000000c09181910cc00000000000d2c183060c3c290a0d4158c290a14361100000000000c09180d224600000000000c29060d160cc2c060c560cc2c0a14360500000000000c091819124300000000000c290a0d1605c2c0a0c5605d2c0c1980c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f062428600000000000c2a0c0d2158c45052a80e4c35052a80e400000000000c0a121540cc00000000000d2c183060c3c2a060d4311c2a0c48315100000000000c0a0a5110c600000000000c2a0351214cd3c0660c0c5c35282a114300000000000c0a0a51114300000000000c2a03512245c3528283161d2c0c1980c900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0348630900000000000c2a0c0d2158c2c060d4309c2c0c48314900000000000c09181910cc00000000000d5c063180c9c2a060d4311c2a0c48315100000000000c0a0a5110c600000000000c2a0351214cc2c060c560cc2c0a14360500000000000c0a0a51114300000000000c2a03512245c2c0a0c5605d6c0330660300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca0f028662400000000000c0c03194309c0c0a5060c9c0c0a5050c900000000000c0a121540cc00000000000c0c181850ccc0c180c6285c0c1818324500000000000c0a0a5110c600000000000c0c180c6246c0c180c6303c0c1814330300000000000c0a0a51114300000000000c0c18185243c0c18143303d4c0360330600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0348630900000000000c0c03194309c0c0a5060c9c0c0a5050c900000000000c09181910cc00000000000c0c181850ccc0c180c6285c0c1818324500000000000c0a0a5110c600000000000c0c180c6246c0c180c6303c0c1814330300000000000c0a0a51114300000000000c0c18185243c0c18143303d4c0360330600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f062428600000000000c2a0a0d4158c45062680e4c35062680e400000000000c0a141910cc00000000000d2c0c6060c3c2a03194311c2a0a50315100000000000c0a0c4910c600000000000c29180d214cd3c0360c185c35282a114300000000000
def hw_23 : ℕ := 0xc2a0349414cd3c183060c5c350aa2114300000000000c0a1448914300000000000c2a03494245c35282460e1d2c063090d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca0ca1b062400000000000c0c0650c0c9c0c1418a0c9c0c1414a0c900000000000c288319831100000000000d2c0c1980c3c288350c158c29060d825100000000000c460aa050e400000000000c290349814cd3c183060c5c360a86414300000000000c360aa050e400000000000c2903498245c360a0e4161d2c063090d800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ca0ca1b062400000000000c0c0650c0c9c0c1418a0c9c0c1414a0c900000000000c0a144850cc00000000000d4c0360c189c288350c158c2a120cc15100000000000c0a144890c600000000000c2a0349414cd3c183060c5c350aa2114300000000000c0a1448914300000000000c2a03494245c35282460e1d4c180cc0c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c060cc609c290a0c5618c2c060d4309c2c0348c1490000000000000000000000c290a0c5618d5c06303609c29060d8311c290a0d81510000000000000000000000c2c060d424cc29060d844cc2c060d8305c2c0a0d81450000000000000000000000c2c0348c245c290a0d8445c2c0a0d8145d2c0c18360900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f0a14286c2c0a0cc15800000000000c45282850e4c2c0348c14900000000000c09184850ccc550ca060e100000000000c45282a10c6c2a0348c15100000000000c09184890c6c2c0a0d414c00000000000c2c060d814cc2c0319824500000000000c0918489143c2c0a0d424500000000000c2c060d8245d6c063180c30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c18303183c0c03506309c0c0a503189c0c0a5050c90000000000000000000000c0c0350624cc0c18183305c0c180ca185c0c181890c50000000000000000000000c0c0a503246c0c180ca146c0c180cc183c0c1814c0c30000000000000000000000c0c0a505243c0c18189143c0c1814c0c3d2c0c1836090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c060cc609c0c03506309c0c0a503189c0c0a5050c90000000000000000000000c0c0350624cc0c18183305c0c180ca185c0c181890c50000000000000000000000c0c0a503246c0c180ca146c0c180cc183c0c1814c0c30000000000000000000000c0c0a505243c0c18189143c0c1814c0c3d4c0360c1830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c060cc609c0c03506309c0c0a503189c0c0a5050c90000000000000000000000c0c0350624cc0c18183305c0c180ca185c0c181890c50000000000000000000000c0c0a503246c0c180ca146c0c180cc183c0c1814c0c30000000000000000000000c0c0a505243c0c18189143c0c1814c0c3d4c0360c18300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f0a1428600000000000c2a0348c158c450aa050e4c350aa050e400000000000c0a144850cc00000000000d2c0c1980c3c450aa210c6c2a120cc15100000000000c0a144890c600000000000c2a0349414cd3c183060c5c350aa2114300000000000c0a1448914300000000000c2a03494245c35282460e1d2c063090d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c18303183c0c14183309c0c0c483189c0c0c4850c90000000000000000000000c0c1418324cc0c18183305c0c180ca185c0c181890c50000000000000000000000c0c0c483246c0c180ca146c0c180cc183c0c1814c0c30000000000000000000000c0c0c485243c0c18189143c0c1814c0c3d2c0c1836090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c06603305c0c14183309c0c0c483189c0c0c4850c90000000000000000000000c0c1418324cc0c18183305c0c180ca185c0c181890c50000000000000000000000c0c0c483246c0c180ca146c0c180cc183c0c1814c0c30000000000000000000000c0c0c485243c0c18189143c0c1814c0c3d2c0c1836090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d3c0c603183c0c14183309c0c0c483189c0c0c4850c90000000000000000000000c0c1418324cc0c18183305c0c180ca185c0c181890c50000000000000000000000c0c0c483246c0c180ca146c0c180cc183c0c1814c0c30000000000000000000000c0c0c485243c0c18189143c0c1814c0c3d4c0c6031830000000000000000000000ca0c91b0624c56302850e4c46302850e4c36302850e40000000000000000000000ca0c91b0624c56302850e4c46302850e4c36302850e40000000000000000000000c66303060e1c90c52b0624c46302850e4c10c52b06240000000000000000000000c66303060e1c90c52b0624c46302850e4c10c52b06240000000000000000000000c66303060e1c90c52b0624c46302850e4c10c52b06240000000000000000000000c66303060e1c56302850e4c80c52b0624c10c52b06240000000000000000000000c66303060e1c56302850e4c80c52b0624c10c52b06240000000000000000000000c66303060e1c56302850e4c46302850e4c10c52b06240000000000000000000000ca2431b0624cd60c1700e2c4c182850e4c3c182850e40000000000000000000000ca0c91b0624c5c182850e4c46302850e4c3c182850e40000000000000000000000c6c183060e1c91432b0624c46302850e4c11432b06240000000000000000000000c6c183060e1c5c182850e4c46302850e4c11432b06240000000000000000000000c6c183060e1c56302850e4c4c182850e4c11432b06240000000000000000000000c6c183060e1c56302850e4c46302850e4c11432b06240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c0318c609c290a0c5618c2c03194309c2c120cc1490000000000000000000000c290a0c5618d5c0c183609c2903198311
def hw_24 : ℕ := 0xd3c0c443183000000000000000000000000000000000c2c0330560cd3c091835050000000000000000000000c2c03305609d2c0624360ac2c036053050000000000000000000000000000000000000000000000000000000cb0f0606306000000000000000000000000000000000cb0f030660ac0a121433060000000000000000000000d2c06243609c0a12143305c0a142431830000000000000000000000000000000000000000000000000000000c0c14285303000000000000000000000000000000000c0c14303283c0c121433060000000000000000000000c0c14285243c0c12143305c0c142431830000000000000000000000000000000000000000000000000000000c0c14285303000000000000000000000000000000000c0c14303283c0a121433060000000000000000000000c0c14285243c0a12143305c0a142431830000000000000000000000000000000000000000000000000000000d2c05603283000000000000000000000000000000000c2c0330560cc08981433060000000000000000000000c2c03305609c0898143305c09182431830000000000000000000000000000000000000000000000000000000c0c12305303000000000000000000000000000000000c0c18303183c0c183031830000000000000000000000c0c12305243c0c18285143c0c183050c3000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c18183305c0c14183309c0c14283189c0c142850c90000000000000000000000c0c1418324cc0c18183305c0c18283185c0c182850c50000000000000000000000c0c14283246c0c18283146c0c18303183c0c183050c30000000000000000000000c0c14285243c0c18285143c0c183050c3d4c1830318300000000000000000000000000000000000000000000c0c12305303000000000000000000000000000000000c0c12305283c0c121433060000000000000000000000c0c12305243c0c12143305c0c113031830000000000000000000000000000000000000000000000000000000c0530285303000000000000000000000000000000000c0530303283c0c121433060000000000000000000000c0530285243c0c12143305c0530243183000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4630183305c0530183309c0530283189c05302850c90000000000000000000000c053018324cc0630183305c0630283185c06302850c50000000000000000000000c0530283246c0630283146c0630303183c06303050c30000000000000000000000c0530285243c0630285143c06303050c3d46303031830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c18183305c0c14183309c0c14283189c0c142850c90000000000000000000000c0c1418324cc0630183305c0630283185c06302850c50000000000000000000000c0c14283246c0630283146c0630303183c06303050c30000000000000000000000c0c14285243c0630285143c06303050c3d4c183031830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d4c18183305c0c14183309c0c14283189c0c142850c90000000000000000000000c0c1418324cc0630183305c0630283185c06302850c50000000000000000000000c0c14283246c0630283146c0630303183c06303050c30000000000000000000000c0c14285243c0630285143c06303050c3d4c183031830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c2c060cc609c29060c9618c2c060d4309c2c120cc1490000000000000000000000c29060c9618d5c0c14360ac29060d8311c29060d82510000000000000000000000c2c060d424cc29060d844cc2c060d8305c2c060d82450000000000000000000000c2c120cc245c29120c9605c2c060d8149d2c0c18360900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb0f0a1428600000000000c2a0348c158c450aa050e4c350aa050e400000000000c0a144850cc00000000000d2c0c1980c3c450aa210c6c2a120cc15100000000000c0a144890c600000000000
def hwChunk (q : ℕ) : ℕ := if q = 0 then hw_0 else if q = 1 then hw_1 else if q = 2 then hw_2 else if q = 3 then hw_3 else if q = 4 then hw_4 else if q = 5 then hw_5 else if q = 6 then hw_6 else if q = 7 then hw_7 else if q = 8 then hw_8 else if q = 9 then hw_9 else if q = 10 then hw_10 else if q = 11 then hw_11 else if q = 12 then hw_12 else if q = 13 then hw_13 else if q = 14 then hw_14 else if q = 15 then hw_15 else if q = 16 then hw_16 else if q = 17 then hw_17 else if q = 18 then hw_18 else if q = 19 then hw_19 else if q = 20 then hw_20 else if q = 21 then hw_21 else if q = 22 then hw_22 else if q = 23 then hw_23 else if q = 24 then hw_24 else 0
def hwAt (i : ℕ) : ℕ := Nat.land (hwChunk (i / 512) / 2 ^ (44 * (i % 512))) 0xfffffffffff

noncomputable def chk2Wit (c0 c1 c2 c3 c4 c5 b0 b1 b2 b3 b4 b5 w : ℕ) : Bool :=
  let m0 := w % 64
  let m1 := w / 64 % 64
  let m2 := w / 4096 % 64
  let m3 := w / 262144 % 64
  let m4 := w / 16777216 % 64
  let m5 := w / 1073741824 % 64
  let p := w / 68719476736 % 32
  let sN := w / 2199023255552 % 8
  let hasInb := isInb2 c0 || isInb2 c1 || isInb2 c2 || isInb2 c3 || isInb2 c4 || isInb2 c5
  let sOk := if !hasInb then Nat.beq sN 6 else
    (Nat.beq sN 0 && isInb2 c0) || (Nat.beq sN 1 && isInb2 c1) || (Nat.beq sN 2 && isInb2 c2) ||
    (Nat.beq sN 3 && isInb2 c3) || (Nat.beq sN 4 && isInb2 c4) || (Nat.beq sN 5 && isInb2 c5)
  Nat.ble p 22 && sOk && good2P c0 c1 c2 c3 c4 c5 sN p b0 b1 b2 b3 b4 b5 m0 m1 m2 m3 m4 m5

def colCnt2 (c0 c1 c2 c3 c4 c5 col : ℕ) : ℕ :=
  (if (c0 % 64).testBit col then 1 else 0) + (if (c1 % 64).testBit col then 1 else 0) +
  (if (c2 % 64).testBit col then 1 else 0) + (if (c3 % 64).testBit col then 1 else 0) +
  (if (c4 % 64).testBit col then 1 else 0) + (if (c5 % 64).testBit col then 1 else 0)

def colInb2 (c0 c1 c2 c3 c4 c5 col : ℕ) : ℕ :=
  (if isInb2 c0 && (c0 % 64).testBit col then 1 else 0) +
  (if isInb2 c1 && (c1 % 64).testBit col then 1 else 0) +
  (if isInb2 c2 && (c2 % 64).testBit col then 1 else 0) +
  (if isInb2 c3 && (c3 % 64).testBit col then 1 else 0) +
  (if isInb2 c4 && (c4 % 64).testBit col then 1 else 0) +
  (if isInb2 c5 && (c5 % 64).testBit col then 1 else 0)

def pairCnt2 (c0 c1 c2 c3 c4 c5 col1 col2 : ℕ) : ℕ :=
  let m := 2 ^ col1 + 2 ^ col2
  (if Nat.beq (Nat.land (c0 % 64) m) m then 1 else 0) +
  (if Nat.beq (Nat.land (c1 % 64) m) m then 1 else 0) +
  (if Nat.beq (Nat.land (c2 % 64) m) m then 1 else 0) +
  (if Nat.beq (Nat.land (c3 % 64) m) m then 1 else 0) +
  (if Nat.beq (Nat.land (c4 % 64) m) m then 1 else 0) +
  (if Nat.beq (Nat.land (c5 % 64) m) m then 1 else 0)

noncomputable def okL12 (c0 c1 c2 c3 c4 c5 : ℕ) : Bool :=
  allLt 6 (fun col =>
    let tot := colCnt2 c0 c1 c2 c3 c4 c5 col
    let inb := colInb2 c0 c1 c2 c3 c4 c5 col
    Nat.ble inb 2 && Nat.ble tot 6 && (!(Nat.beq inb 0) || Nat.ble tot 5)) &&
  allLt 6 (fun col1 => allLt col1 fun col2 =>
    Nat.ble (pairCnt2 c0 c1 c2 c3 c4 c5 col2 col1) 4)

def cnt2Eq (c0 c1 c2 c3 c4 c5 v : ℕ) : ℕ :=
  (if c0 = v then 1 else 0) + (if c1 = v then 1 else 0) + (if c2 = v then 1 else 0) +
  (if c3 = v then 1 else 0) + (if c4 = v then 1 else 0) + (if c5 = v then 1 else 0)

def getAt6 (c0 c1 c2 c3 c4 c5 i : ℕ) : ℕ :=
  if i = 0 then c0 else if i = 1 then c1 else if i = 2 then c2 else
  if i = 3 then c3 else if i = 4 then c4 else c5

def hasDT1InCol (c0 c1 c2 c3 c4 c5 col : ℕ) : Bool :=
  Nat.ble 1 (cnt2Eq c0 c1 c2 c3 c4 c5 (256 + 2 ^ col) + cnt2Eq c0 c1 c2 c3 c4 c5 (448 + 2 ^ col))

noncomputable def hasGH (c0 c1 c2 c3 c4 c5 i : ℕ) : Bool :=
  let ci := getAt6 c0 c1 c2 c3 c4 c5 i
  if Nat.ble ci 128 || isInb2 ci then false
  else if Nat.beq (ci / 128) 2 then
    !(Nat.ble 2 (cnt2Eq c0 c1 c2 c3 c4 c5 ci) && Nat.ble 1 (cnt2Eq c0 c1 c2 c3 c4 c5 (448 + ci % 64)))
  else anyLt 6 fun col => (ci % 64).testBit col && !(hasDT1InCol c0 c1 c2 c3 c4 c5 col)

def hasGH2x2_48 (c0 c1 c2 c3 c4 c5 : ℕ) : Bool :=
  let tot := cost2 c0 + cost2 c1 + cost2 c2 + cost2 c3 + cost2 c4 + cost2 c5
  let n48 := cnt2Eq c0 c1 c2 c3 c4 c5 432
  let q4 := 6 - colCnt2 c0 c1 c2 c3 c4 c5 4
  let q5 := 6 - colCnt2 c0 c1 c2 c3 c4 c5 5
  let slack := 12 - tot
  Nat.beq n48 4 && (Nat.ble (slack + 1) q4 || Nat.ble (slack + 1) q5)

def setAt6 (i val k : ℕ) : ℕ := if k = i then val else 0
def set2At6 (i val1 j val2 k : ℕ) : ℕ := (if k = i then val1 else 0) + (if k = j then val2 else 0)
def packKey (j0 j1 j2 j3 j4 j5 : ℕ) : ℕ :=
  j0 * 33554432 + j1 * 1048576 + j2 * 32768 + j3 * 1024 + j4 * 32 + j5

def rw2Mono (W : ℕ) : Bool :=
  Nat.ble (W % 64) (W / 64 % 64) &&
  Nat.ble (W / 64 % 64) (W / 4096 % 64) &&
  Nat.ble (W / 4096 % 64) (W / 262144 % 64) &&
  Nat.ble (W / 262144 % 64) (W / 16777216 % 64) &&
  Nat.ble (W / 16777216 % 64) (W / 1073741824 % 64)

noncomputable def chkEntry (idx : ℕ) : Bool :=
  forceB (hkAt idx) fun key =>
  forceB (hmAt idx) fun md =>
  let j0 := key / 33554432 % 32
  let j1 := key / 1048576 % 32
  let j2 := key / 32768 % 32
  let j3 := key / 1024 % 32
  let j4 := key / 32 % 32
  let j5 := key % 32
  let c0 := tbl2 j0; let c1 := tbl2 j1; let c2 := tbl2 j2
  let c3 := tbl2 j3; let c4 := tbl2 j4; let c5 := tbl2 j5
  let btype := md % 8
  let i0 := md / 8 % 8
  let i1 := md / 64 % 8
  let off := md / 512
  if btype = 0 then
    chk2Wit c0 c1 c2 c3 c4 c5 0 0 0 0 0 0 (hwAt off)
  else if btype = 1 then
    Nat.ble 3 (cnt2Eq c0 c1 c2 c3 c4 c5 288) && Nat.beq (getAt6 c0 c1 c2 c3 c4 c5 i0) 288 &&
    allLt 5 fun col =>
      chk2Wit c0 c1 c2 c3 c4 c5 (setAt6 i0 (2^col) 0) (setAt6 i0 (2^col) 1) (setAt6 i0 (2^col) 2)
        (setAt6 i0 (2^col) 3) (setAt6 i0 (2^col) 4) (setAt6 i0 (2^col) 5) (hwAt (off + col))
  else if btype = 2 then
    let tot := cost2 c0 + cost2 c1 + cost2 c2 + cost2 c3 + cost2 c4 + cost2 c5
    Nat.ble 3 (cnt2Eq c0 c1 c2 c3 c4 c5 288) && Nat.beq tot 12 &&
    Nat.blt i0 i1 && Nat.beq (getAt6 c0 c1 c2 c3 c4 c5 i0) 288 && Nat.beq (getAt6 c0 c1 c2 c3 c4 c5 i1) 288 &&
    allLt 5 fun cb => allLt cb fun ca =>
      let bm := 2 ^ ca + 2 ^ cb
      chk2Wit c0 c1 c2 c3 c4 c5 (set2At6 i0 bm i1 bm 0) (set2At6 i0 bm i1 bm 1) (set2At6 i0 bm i1 bm 2)
        (set2At6 i0 bm i1 bm 3) (set2At6 i0 bm i1 bm 4) (set2At6 i0 bm i1 bm 5) (hwAt (off + 5 * ca + cb))
  else if btype = 3 then
    hasGH c0 c1 c2 c3 c4 c5 i0 &&
    let ui := getAt6 c0 c1 c2 c3 c4 c5 i0 % 64
    allLt 6 fun col => skipIf (ui.testBit col) <|
      chk2Wit c0 c1 c2 c3 c4 c5 (setAt6 i0 (2^col) 0) (setAt6 i0 (2^col) 1) (setAt6 i0 (2^col) 2)
        (setAt6 i0 (2^col) 3) (setAt6 i0 (2^col) 4) (setAt6 i0 (2^col) 5) (hwAt (off + col))
  else if btype = 4 then
    Nat.blt i0 i1 && hasGH c0 c1 c2 c3 c4 c5 i0 && hasGH c0 c1 c2 c3 c4 c5 i1 &&
    let u0 := getAt6 c0 c1 c2 c3 c4 c5 i0 % 64
    let u1 := getAt6 c0 c1 c2 c3 c4 c5 i1 % 64
    allLt 6 fun ca => skipIf (u0.testBit ca) <|
    allLt 6 fun cb => skipIf (u1.testBit cb) <|
      chk2Wit c0 c1 c2 c3 c4 c5
        (set2At6 i0 (2^ca) i1 (2^cb) 0) (set2At6 i0 (2^ca) i1 (2^cb) 1)
        (set2At6 i0 (2^ca) i1 (2^cb) 2) (set2At6 i0 (2^ca) i1 (2^cb) 3)
        (set2At6 i0 (2^ca) i1 (2^cb) 4) (set2At6 i0 (2^ca) i1 (2^cb) 5) (hwAt (off + 6 * ca + cb))
  else if btype = 5 then
    hasGH2x2_48 c0 c1 c2 c3 c4 c5 &&
    Nat.blt i0 i1 && Nat.beq (getAt6 c0 c1 c2 c3 c4 c5 i0) 432 && Nat.beq (getAt6 c0 c1 c2 c3 c4 c5 i1) 432 &&
    allLt 4 fun cb => allLt cb fun ca =>
      let bm := 2 ^ ca + 2 ^ cb
      chk2Wit c0 c1 c2 c3 c4 c5 (set2At6 i0 bm i1 bm 0) (set2At6 i0 bm i1 bm 1) (set2At6 i0 bm i1 bm 2)
        (set2At6 i0 bm i1 bm 3) (set2At6 i0 bm i1 bm 4) (set2At6 i0 bm i1 bm 5) (hwAt (off + 4 * ca + cb))
  else false

noncomputable def stepCheck (j0 j1 j2 j3 j4 j5 acc : ℕ) : ℕ :=
  forceN (rw2E j0 + rw2E j1 + rw2E j2 + rw2E j3 + rw2E j4 + rw2E j5) fun W =>
    bif !(rw2Mono W) then acc else
    forceN (tbl2 j0) fun c0 => forceN (tbl2 j1) fun c1 => forceN (tbl2 j2) fun c2 =>
    forceN (tbl2 j3) fun c3 => forceN (tbl2 j4) fun c4 => forceN (tbl2 j5) fun c5 =>
    let tot := cost2 c0 + cost2 c1 + cost2 c2 + cost2 c3 + cost2 c4 + cost2 c5
    let n0 := cnt2Eq c0 c1 c2 c3 c4 c5 128
    let ninb := (if isInb2 c0 then 1 else 0) + (if isInb2 c1 then 1 else 0) +
      (if isInb2 c2 then 1 else 0) + (if isInb2 c3 then 1 else 0) +
      (if isInb2 c4 then 1 else 0) + (if isInb2 c5 then 1 else 0)
    bif (Nat.beq tot 0 || Nat.ble 13 tot || Nat.ble 2 n0 || Nat.ble 5 ninb) then acc else
    bif !(okL12 c0 c1 c2 c3 c4 c5) then acc else
    bif (Nat.beq (cnt2Eq c0 c1 c2 c3 c4 c5 288) 4 && Nat.beq c4 0 && Nat.beq c5 0) then acc else
    bif (Nat.blt acc NALL && Nat.beq (hkAt acc) (packKey j0 j1 j2 j3 j4 j5)) then acc + 1 else WFAIL

noncomputable def walkA : ℕ :=
  walkFrom 0 30 (fun j0 a => forceN (tbl2 j0) fun c0 =>
  walkFrom 0 (j0 + 1) (fun j1 a => forceN (tbl2 j1) fun c1 =>
    bif Nat.ble 13 (cost2 c0 + cost2 c1) then a else
  walkFrom 0 (j1 + 1) (fun j2 a => forceN (tbl2 j2) fun c2 =>
    bif Nat.ble 13 (cost2 c0 + cost2 c1 + cost2 c2) then a else
  walkFrom 0 (j2 + 1) (fun j3 a => forceN (tbl2 j3) fun c3 =>
    bif Nat.ble 13 (cost2 c0 + cost2 c1 + cost2 c2 + cost2 c3) then a else
  walkFrom 0 (j3 + 1) (fun j4 a => stepCheck j0 j1 j2 j3 j4 0 a) a) a) a) a) 0

noncomputable def walkB : ℕ :=
  walkFrom 24 6 (fun j0 a =>
  walkFrom 9 (j0 - 8) (fun j1 a =>
  walkFrom 9 (j1 - 8) (fun j2 a =>
  walkFrom 9 (j2 - 8) (fun j3 a =>
  walkFrom 9 (j3 - 8) (fun j4 a =>
    bif Nat.ble 24 j4 then a else
  walkFrom 9 (j4 - 8) (fun j5 a => stepCheck j0 j1 j2 j3 j4 j5 a) a) a) a) a) a) ENDA

noncomputable def walkC : ℕ :=
  walkFrom 9 15 (fun j0 a =>
  walkFrom 9 (j0 - 8) (fun j1 a =>
  walkFrom 9 (j1 - 8) (fun j2 a =>
  walkFrom 9 (j2 - 8) (fun j3 a =>
  walkFrom 9 (j3 - 8) (fun j4 a =>
  walkFrom 9 (j4 - 8) (fun j5 a => stepCheck j0 j1 j2 j3 j4 j5 a) a) a) a) a) a) ENDB

lemma tbl2_mono (a b : Fin 30) : tbl2 a.1 ≤ tbl2 b.1 ↔ a.1 ≤ b.1 := by
  revert a b; decide +kernel

lemma tbl2_complete (c : Fin 512) :
    (c.1 = 0 ∨ c.1 = 128 ∨ c.1 = 320 ∨
      (c.1 / 128 = 2 ∧ c.1 / 64 % 2 = 0 ∧ pop6 (c.1 % 64) = 1) ∨
      (c.1 / 128 = 3 ∧ c.1 / 64 % 2 = 0 ∧ pop6 (c.1 % 64) = 2) ∨
      (c.1 / 128 = 3 ∧ c.1 / 64 % 2 = 1 ∧ pop6 (c.1 % 64) = 1)) →
    ∃ j : Fin 30, tbl2 j.1 = c.1 := by
  revert c; decide +kernel

lemma tbl2_inb_iff (j : Fin 30) : isInb2 (tbl2 j.1) = true ↔ j.1 = 8 ∨ 24 ≤ j.1 := by
  revert j; decide +kernel

lemma tbl2_d2_ge9 (j : Fin 30) : tbl2 j.1 / 128 = 3 ↔ 9 ≤ j.1 := by
  revert j; decide +kernel

lemma good2P_all_zero : good2P 0 0 0 0 0 0 6 0 0 0 0 0 0 0 0 0 0 0 0 0 = true := by
  decide +kernel

lemma allLt_intro {n : ℕ} {p : ℕ → Bool} (h : ∀ k < n, p k = true) : allLt n p = true := by
  induction n with
  | zero => rfl
  | succ m ih =>
    change (p m && allLt m p) = true
    rw [h m (Nat.lt_succ_self m), ih (fun k hk => h k (Nat.lt_succ_of_lt hk))]; rfl

lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) h

lemma nat_ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hq : Nat.ble a b; rfl; have := Nat.le_of_ble_eq_true hq; omega

lemma bit_sum6_lt (f : Fin 6 → Bool) :
    (∑ j : Fin 6, if f j then 2 ^ j.1 else 0) < 64 := by
  have hle : ∑ j : Fin 6, (if f j then 2 ^ j.1 else 0) ≤ ∑ j : Fin 6, 2 ^ j.1 :=
    sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have h63 : ∑ j : Fin 6, 2 ^ j.1 = 63 := by decide
  omega

lemma bit_sum6_testBit (f : Fin 6 → Bool) (k : Fin 6) :
    (∑ j : Fin 6, if f j then 2 ^ j.1 else 0).testBit k.1 = f k := by
  rw [Fin.sum_univ_six]
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (k : Fin 6),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0)).testBit k.1 =
      (match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
    decide +kernel
  have hk := h (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) k
  fin_cases k <;> exact hk

lemma land_pair_eq_iff (u : Fin 64) (col1 col2 : Fin 6) (hne : col1 ≠ col2) :
    (Nat.land u.1 (2 ^ col1.1 + 2 ^ col2.1) = 2 ^ col1.1 + 2 ^ col2.1) ↔
      (u.1.testBit col1.1 = true ∧ u.1.testBit col2.1 = true) := by
  have h2pow : ∀ x : ℕ, (2 ^ col1.1 + 2 ^ col2.1).testBit x = (decide (col1.1 = x) || decide (col2.1 = x)) := by
    intro x
    have hsum : 2 ^ col1.1 + 2 ^ col2.1 = Nat.lor (2 ^ col1.1) (2 ^ col2.1) := by
      have h1 : ∀ a b : Fin 6, a ≠ b → 2 ^ a.1 + 2 ^ b.1 = Nat.lor (2 ^ a.1) (2 ^ b.1) := by
        decide +kernel
      exact h1 col1 col2 hne
    rw [hsum]; change ((2 ^ col1.1) ||| (2 ^ col2.1)).testBit x = _
    rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  constructor
  · intro heq
    have h1 := congrArg (fun n => n.testBit col1.1) heq
    have h2 := congrArg (fun n => n.testBit col2.1) heq
    change (u.1 &&& (2 ^ col1.1 + 2 ^ col2.1)).testBit col1.1 = _ at h1
    change (u.1 &&& (2 ^ col1.1 + 2 ^ col2.1)).testBit col2.1 = _ at h2
    rw [Nat.testBit_and, h2pow] at h1 h2
    simp only [decide_true, Bool.true_or, Bool.or_true, Bool.and_true] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    apply Nat.eq_of_testBit_eq; intro x
    change (u.1 &&& (2 ^ col1.1 + 2 ^ col2.1)).testBit x = _
    rw [Nat.testBit_and, h2pow]
    by_cases hx1 : col1.1 = x
    · subst hx1; simp [h1]
    · by_cases hx2 : col2.1 = x
      · subst hx2; simp [h2]
      · simp [hx1, hx2]

lemma testBit_two_pow_sum (a b j : Fin 6) (hab : a.1 < b.1) :
    (2 ^ a.1 + 2 ^ b.1).testBit j.1 = true ↔ j.1 = a.1 ∨ j.1 = b.1 := by
  revert a b j; decide +kernel

lemma chk2Wit_sound (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (hmeet : ∀ c : Fin 6, (b₁ ∩ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).Nonempty)
    (cols0 : Fin 6 → Fin 6) (hcols0_inj : Function.Injective cols0)
    (vs : Fin 6 → Option (Fin 13))
    (hvs_inj : ∀ i j : Fin 6, ∀ x : Fin 13, vs i = some x → vs j = some x → i = j)
    (hvs_cov : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ∃ i : Fin 6, vs i = some v)
    (cs bon : Fin 6 → ℕ)
    (hcs_ok : ∀ i : Fin 6, match vs i with
      | none => cs i = 0
      | some v => 128 ≤ cs i ∧ cs i / 128 - 1 = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ∧
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 ∧
          (cs i / 64 % 2 = 1 ↔ v ∈ b₁) ∧
          ∀ j : Fin 6, v ∈ ((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1) → (cs i % 64).testBit j.1 = true)
    (hbon_lt : ∀ i : Fin 6, bon i < 64)
    (hbon_ok : ∀ i : Fin 6, ∀ v : Fin 13, vs i = some v → ∀ j : Fin 6, (bon i).testBit j.1 = true →
      v ∉ b₁ ∧ 1 ≤ (((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card)
    (w : ℕ)
    (hw : chk2Wit (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5)
      (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) (bon 5) w = true) :
    False := by
  unfold chk2Wit at hw
  dsimp only at hw
  simp only [Bool.and_eq_true, Nat.ble_eq] at hw
  obtain ⟨⟨hp22, hsOk⟩, hgood⟩ := hw
  let sN := w / 2199023255552 % 8
  let p : Fin 23 := ⟨w / 68719476736 % 32, by omega⟩
  let ms : Fin 6 → ℕ := fun i =>
    if i.1 = 0 then w % 64 else if i.1 = 1 then w / 64 % 64
    else if i.1 = 2 then w / 4096 % 64 else if i.1 = 3 then w / 262144 % 64
    else if i.1 = 4 then w / 16777216 % 64 else w / 1073741824 % 64
  have hinb_v : ∀ i : Fin 6, isInb2 (cs i) = true → ∃ v : Fin 13, vs i = some v ∧ v ∈ b₁ := by
    intro i hi
    simp only [isInb2, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hi
    cases hvi : vs i with
    | none => have hc := hcs_ok i; rw [hvi] at hc; omega
    | some v =>
      have hc := hcs_ok i; rw [hvi] at hc
      exact ⟨v, rfl, hc.2.2.2.1.mp hi.2⟩
  have hsN_ok : sN = 6 ∨ ∃ i : Fin 6, i.1 = sN ∧ ∃ v : Fin 13, vs i = some v ∧ v ∈ b₁ := by
    split_ifs at hsOk with hni
    · left; exact Nat.eq_of_beq_eq_true hsOk
    · right
      simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hsOk
      rcases hsOk with (((((⟨h0, hi⟩ | ⟨h0, hi⟩) | ⟨h0, hi⟩) | ⟨h0, hi⟩) | ⟨h0, hi⟩) | ⟨h0, hi⟩)
      · exact ⟨0, h0.symm, hinb_v 0 hi⟩
      · exact ⟨1, h0.symm, hinb_v 1 hi⟩
      · exact ⟨2, h0.symm, hinb_v 2 hi⟩
      · exact ⟨3, h0.symm, hinb_v 3 hi⟩
      · exact ⟨4, h0.symm, hinb_v 4 hi⟩
      · exact ⟨5, h0.symm, hinb_v 5 hi⟩
  exact good2P_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 hmeet
    cols0 hcols0_inj vs hvs_inj hvs_cov cs bon ms hcs_ok hbon_lt hbon_ok sN p hsN_ok hgood

-- Helper: stepCheck doesn't fail means if all filters are false, we found acc < NALL with hkAt acc = packKey!
lemma stepCheck_hit {j0 j1 j2 j3 j4 j5 acc : ℕ}
    (hne : stepCheck j0 j1 j2 j3 j4 j5 acc ≠ WFAIL)
    (hrw : rw2Mono (rw2E j0 + rw2E j1 + rw2E j2 + rw2E j3 + rw2E j4 + rw2E j5) = true)
    (htot1 : 1 ≤ cost2 (tbl2 j0) + cost2 (tbl2 j1) + cost2 (tbl2 j2) + cost2 (tbl2 j3) + cost2 (tbl2 j4) + cost2 (tbl2 j5))
    (htot12 : cost2 (tbl2 j0) + cost2 (tbl2 j1) + cost2 (tbl2 j2) + cost2 (tbl2 j3) + cost2 (tbl2 j4) + cost2 (tbl2 j5) ≤ 12)
    (hn0 : cnt2Eq (tbl2 j0) (tbl2 j1) (tbl2 j2) (tbl2 j3) (tbl2 j4) (tbl2 j5) 128 ≤ 1)
    (hninb : (if isInb2 (tbl2 j0) then 1 else 0) + (if isInb2 (tbl2 j1) then 1 else 0) +
      (if isInb2 (tbl2 j2) then 1 else 0) + (if isInb2 (tbl2 j3) then 1 else 0) +
      (if isInb2 (tbl2 j4) then 1 else 0) + (if isInb2 (tbl2 j5) then 1 else 0) ≤ 4)
    (hok : okL12 (tbl2 j0) (tbl2 j1) (tbl2 j2) (tbl2 j3) (tbl2 j4) (tbl2 j5) = true)
    (hns2 : ¬(cnt2Eq (tbl2 j0) (tbl2 j1) (tbl2 j2) (tbl2 j3) (tbl2 j4) (tbl2 j5) 288 = 4 ∧ tbl2 j4 = 0 ∧ tbl2 j5 = 0)) :
    acc < NALL ∧ hkAt acc = packKey j0 j1 j2 j3 j4 j5 := by
  unfold stepCheck at hne
  simp only [forceN_eq, hrw, hok, Bool.not_true, cond_false] at hne
  have hf1 : (Nat.beq (cost2 (tbl2 j0) + cost2 (tbl2 j1) + cost2 (tbl2 j2) + cost2 (tbl2 j3) + cost2 (tbl2 j4) + cost2 (tbl2 j5)) 0 ||
      Nat.ble 13 (cost2 (tbl2 j0) + cost2 (tbl2 j1) + cost2 (tbl2 j2) + cost2 (tbl2 j3) + cost2 (tbl2 j4) + cost2 (tbl2 j5)) ||
      Nat.ble 2 (cnt2Eq (tbl2 j0) (tbl2 j1) (tbl2 j2) (tbl2 j3) (tbl2 j4) (tbl2 j5) 128) ||
      Nat.ble 5 ((if isInb2 (tbl2 j0) then 1 else 0) + (if isInb2 (tbl2 j1) then 1 else 0) +
        (if isInb2 (tbl2 j2) then 1 else 0) + (if isInb2 (tbl2 j3) then 1 else 0) +
        (if isInb2 (tbl2 j4) then 1 else 0) + (if isInb2 (tbl2 j5) then 1 else 0))) = false := by
    simp only [Bool.or_eq_false_iff]; exact ⟨⟨⟨nat_beq_false (by omega), nat_ble_false (by omega)⟩, nat_ble_false (by omega)⟩, nat_ble_false (by omega)⟩
  have hf2 : (Nat.beq (cnt2Eq (tbl2 j0) (tbl2 j1) (tbl2 j2) (tbl2 j3) (tbl2 j4) (tbl2 j5) 288) 4 &&
      Nat.beq (tbl2 j4) 0 && Nat.beq (tbl2 j5) 0) = false := by
    by_contra ht
    have htr : _ = true := Bool.eq_true_of_not_eq_false ht
    simp only [Bool.and_eq_true, Nat.beq_eq] at htr
    exact hns2 ⟨htr.1.1, htr.1.2, htr.2⟩
  rw [hf1, cond_false, hf2, cond_false] at hne
  by_cases hcond : (Nat.blt acc NALL && Nat.beq (hkAt acc) (packKey j0 j1 j2 j3 j4 j5)) = true
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hcond; exact hcond
  · have hcf := Bool.eq_false_iff.mpr hcond
    rw [hcf, cond_false] at hne; exact absurd rfl hne

lemma walk_lookup
    (hchkE : allFrom 0 NALL chkEntry = true)
    (hwA : walkA = ENDA)
    (hwB : walkB = ENDB)
    (hwC : walkC = NALL)
    (j0 j1 j2 j3 j4 j5 : Fin 30)
    (ha01 : j1.1 ≤ j0.1) (ha12 : j2.1 ≤ j1.1) (ha23 : j3.1 ≤ j2.1) (ha34 : j4.1 ≤ j3.1) (ha45 : j5.1 ≤ j4.1)
    (hrw : rw2Mono (rw2E j0.1 + rw2E j1.1 + rw2E j2.1 + rw2E j3.1 + rw2E j4.1 + rw2E j5.1) = true)
    (htot1 : 1 ≤ cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1) + cost2 (tbl2 j2.1) + cost2 (tbl2 j3.1) + cost2 (tbl2 j4.1) + cost2 (tbl2 j5.1))
    (htot12 : cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1) + cost2 (tbl2 j2.1) + cost2 (tbl2 j3.1) + cost2 (tbl2 j4.1) + cost2 (tbl2 j5.1) ≤ 12)
    (hn0 : cnt2Eq (tbl2 j0.1) (tbl2 j1.1) (tbl2 j2.1) (tbl2 j3.1) (tbl2 j4.1) (tbl2 j5.1) 128 ≤ 1)
    (hninb : (if isInb2 (tbl2 j0.1) then 1 else 0) + (if isInb2 (tbl2 j1.1) then 1 else 0) +
      (if isInb2 (tbl2 j2.1) then 1 else 0) + (if isInb2 (tbl2 j3.1) then 1 else 0) +
      (if isInb2 (tbl2 j4.1) then 1 else 0) + (if isInb2 (tbl2 j5.1) then 1 else 0) ≤ 4)
    (hok : okL12 (tbl2 j0.1) (tbl2 j1.1) (tbl2 j2.1) (tbl2 j3.1) (tbl2 j4.1) (tbl2 j5.1) = true)
    (hns2 : ¬(cnt2Eq (tbl2 j0.1) (tbl2 j1.1) (tbl2 j2.1) (tbl2 j3.1) (tbl2 j4.1) (tbl2 j5.1) 288 = 4 ∧ tbl2 j4.1 = 0 ∧ tbl2 j5.1 = 0))
    (hge9_of_nz : j5.1 ≠ 0 → 9 ≤ j0.1 ∧ 9 ≤ j1.1 ∧ 9 ≤ j2.1 ∧ 9 ≤ j3.1 ∧ 9 ≤ j4.1 ∧ 9 ≤ j5.1)
    (hj4_lt24_of : j5.1 ≠ 0 → 24 ≤ j0.1 → j4.1 < 24) :
    ∃ acc < NALL, hkAt acc = packKey j0.1 j1.1 j2.1 j3.1 j4.1 j5.1 ∧ chkEntry acc = true := by
  have hstep_hit : ∀ acc : ℕ, stepCheck j0.1 j1.1 j2.1 j3.1 j4.1 j5.1 acc ≠ WFAIL →
      acc < NALL ∧ hkAt acc = packKey j0.1 j1.1 j2.1 j3.1 j4.1 j5.1 := fun acc hne =>
    stepCheck_hit hne hrw htot1 htot12 hn0 hninb hok hns2
  have hne_endA : ENDA ≠ WFAIL := by decide
  have hne_endB : ENDB ≠ WFAIL := by decide
  have hne_nall : NALL ≠ WFAIL := by decide
  have hacc_ex : ∃ acc < NALL, hkAt acc = packKey j0.1 j1.1 j2.1 j3.1 j4.1 j5.1 := by
    by_cases hj5 : j5.1 = 0
    · have hA : walkA ≠ WFAIL := hwA ▸ hne_endA
      obtain ⟨a0, _, h0⟩ := (walkFrom_ne_fail hA).2 j0.1 (by omega) (by have := j0.2; omega)
      simp only [forceN_eq] at h0
      obtain ⟨a1, _, h1⟩ := (walkFrom_ne_fail h0).2 j1.1 (by omega) (by omega)
      have hsk1 : Nat.ble 13 (cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1)) = false := nat_ble_false (by omega)
      rw [hsk1, cond_false] at h1
      obtain ⟨a2, _, h2⟩ := (walkFrom_ne_fail h1).2 j2.1 (by omega) (by omega)
      have hsk2 : Nat.ble 13 (cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1) + cost2 (tbl2 j2.1)) = false := nat_ble_false (by omega)
      rw [hsk2, cond_false] at h2
      obtain ⟨a3, _, h3⟩ := (walkFrom_ne_fail h2).2 j3.1 (by omega) (by omega)
      have hsk3 : Nat.ble 13 (cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1) + cost2 (tbl2 j2.1) + cost2 (tbl2 j3.1)) = false := nat_ble_false (by omega)
      rw [hsk3, cond_false] at h3
      obtain ⟨a4, _, h4⟩ := (walkFrom_ne_fail h3).2 j4.1 (by omega) (by omega)
      rw [← hj5] at h4
      exact ⟨a4, hstep_hit a4 h4⟩
    · obtain ⟨hj09, hj19, hj29, hj39, hj49, hj59⟩ := hge9_of_nz hj5
      by_cases hj0_24 : 24 ≤ j0.1
      · have hj4_lt24 := hj4_lt24_of hj5 hj0_24
        have hB : walkB ≠ WFAIL := hwB ▸ hne_endB
        obtain ⟨a0, _, h0⟩ := (walkFrom_ne_fail hB).2 j0.1 hj0_24 (by have := j0.2; omega)
        obtain ⟨a1, _, h1⟩ := (walkFrom_ne_fail h0).2 j1.1 hj19 (by omega)
        obtain ⟨a2, _, h2⟩ := (walkFrom_ne_fail h1).2 j2.1 hj29 (by omega)
        obtain ⟨a3, _, h3⟩ := (walkFrom_ne_fail h2).2 j3.1 hj39 (by omega)
        obtain ⟨a4, _, h4⟩ := (walkFrom_ne_fail h3).2 j4.1 hj49 (by omega)
        have hsk4 : Nat.ble 24 j4.1 = false := nat_ble_false (by omega)
        rw [hsk4, cond_false] at h4
        obtain ⟨a5, _, h5⟩ := (walkFrom_ne_fail h4).2 j5.1 hj59 (by omega)
        exact ⟨a5, hstep_hit a5 h5⟩
      · have hC : walkC ≠ WFAIL := hwC ▸ hne_nall
        obtain ⟨a0, _, h0⟩ := (walkFrom_ne_fail hC).2 j0.1 hj09 (by omega)
        obtain ⟨a1, _, h1⟩ := (walkFrom_ne_fail h0).2 j1.1 hj19 (by omega)
        obtain ⟨a2, _, h2⟩ := (walkFrom_ne_fail h1).2 j2.1 hj29 (by omega)
        obtain ⟨a3, _, h3⟩ := (walkFrom_ne_fail h2).2 j3.1 hj39 (by omega)
        obtain ⟨a4, _, h4⟩ := (walkFrom_ne_fail h3).2 j4.1 hj49 (by omega)
        obtain ⟨a5, _, h5⟩ := (walkFrom_ne_fail h4).2 j5.1 hj59 (by omega)
        exact ⟨a5, hstep_hit a5 h5⟩
  obtain ⟨acc, hacc_lt, hacc_key⟩ := hacc_ex
  exact ⟨acc, hacc_lt, hacc_key, allFrom_true hchkE acc (by omega) hacc_lt⟩

set_option maxHeartbeats 1600000 in
lemma h1_r1_h2_aux
    (hlookup : ∀ (j0 j1 j2 j3 j4 j5 : Fin 30),
      j1.1 ≤ j0.1 → j2.1 ≤ j1.1 → j3.1 ≤ j2.1 → j4.1 ≤ j3.1 → j5.1 ≤ j4.1 →
      rw2Mono (rw2E j0.1 + rw2E j1.1 + rw2E j2.1 + rw2E j3.1 + rw2E j4.1 + rw2E j5.1) = true →
      1 ≤ cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1) + cost2 (tbl2 j2.1) + cost2 (tbl2 j3.1) + cost2 (tbl2 j4.1) + cost2 (tbl2 j5.1) →
      cost2 (tbl2 j0.1) + cost2 (tbl2 j1.1) + cost2 (tbl2 j2.1) + cost2 (tbl2 j3.1) + cost2 (tbl2 j4.1) + cost2 (tbl2 j5.1) ≤ 12 →
      cnt2Eq (tbl2 j0.1) (tbl2 j1.1) (tbl2 j2.1) (tbl2 j3.1) (tbl2 j4.1) (tbl2 j5.1) 128 ≤ 1 →
      (if isInb2 (tbl2 j0.1) then 1 else 0) + (if isInb2 (tbl2 j1.1) then 1 else 0) +
        (if isInb2 (tbl2 j2.1) then 1 else 0) + (if isInb2 (tbl2 j3.1) then 1 else 0) +
        (if isInb2 (tbl2 j4.1) then 1 else 0) + (if isInb2 (tbl2 j5.1) then 1 else 0) ≤ 4 →
      okL12 (tbl2 j0.1) (tbl2 j1.1) (tbl2 j2.1) (tbl2 j3.1) (tbl2 j4.1) (tbl2 j5.1) = true →
      ¬(cnt2Eq (tbl2 j0.1) (tbl2 j1.1) (tbl2 j2.1) (tbl2 j3.1) (tbl2 j4.1) (tbl2 j5.1) 288 = 4 ∧ tbl2 j4.1 = 0 ∧ tbl2 j5.1 = 0) →
      (j5.1 ≠ 0 → 9 ≤ j0.1 ∧ 9 ≤ j1.1 ∧ 9 ≤ j2.1 ∧ 9 ≤ j3.1 ∧ 9 ≤ j4.1 ∧ 9 ≤ j5.1) →
      (j5.1 ≠ 0 → 24 ≤ j0.1 → j4.1 < 24) →
      ∃ acc < NALL, hkAt acc = packKey j0.1 j1.1 j2.1 j3.1 j4.1 j5.1 ∧ chkEntry acc = true)
    (L T : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hL313 : (L.filter fun b => 3 ≤ b.card).card = 13)
    (hW12 : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (hT : T = (L.filter fun b => 3 ≤ b.card).erase b₁)
    (hd4 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 4)
    (c3 : ↑T → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hcol2 : ∀ c : Fin 6, (univ.filter fun A : ↑T => c3 A = c).card = 2)
    (hS6 : ∀ c : Fin 6, ((univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).card = 6)
    (hno_iso : ∀ t ∈ T, ∃ w ∈ t, 2 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => w ∈ b).card)
    (hmeet : ∀ c : Fin 6, (b₁ ∩ (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1).Nonempty) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let S (c : Fin 6) : Finset (Fin 13) := (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  have hb₁3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hT12 : T.card = 12 := by rw [hT, card_erase_of_mem hb₁3, hL313]
  have hsum_def : ∑ v : Fin 13, (4 - d3 v) = 12 := by
    have h := sum_deficit_n4_one L b₁ hb₁L hb₁4 hb3 hd4
    rw [← hT] at h; change ∑ v : Fin 13, (4 - d3 v) = 48 - 3 * T.card at h
    rw [hT12] at h; exact h
  have hcol_card_eq : ∀ x : Fin 13,
      (univ.filter fun c : Fin 6 => x ∈ S c).card = (T.filter fun B => x ∈ B).card := by
    intro x
    have h1 : (univ.filter fun A : ↑T => x ∈ A.1).card = (T.filter fun B => x ∈ B).card :=
      Finset.card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun B hB => ⟨⟨B, (mem_filter.mp hB).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hB).2⟩, rfl⟩)
    rw [← h1]; symm
    refine Finset.card_bij (fun A _ => c3 A) ?_ ?_ ?_
    · intro A hA
      exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_univ _, rfl⟩, (mem_filter.mp hA).2⟩⟩
    · intro A hA B hB hcAB
      by_contra hAB
      exact hc3 A B hAB ⟨x, mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩⟩ hcAB
    · intro c hc
      obtain ⟨A, hAf, hxA⟩ := mem_biUnion.mp (mem_filter.mp hc).2
      exact ⟨A, mem_filter.mpr ⟨mem_univ _, hxA⟩, (mem_filter.mp hAf).2⟩
  have hT_deg_out : ∀ x : Fin 13, x ∉ b₁ → (T.filter fun B => x ∈ B).card = d3 x := by
    intro x hxb
    rw [show T = L3.erase b₁ from hT]; congr 1; ext B; simp only [mem_filter, mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun hb => hxb (hb ▸ h.2), h.1⟩, h.2⟩⟩
  have hT_deg_in : ∀ x : Fin 13, x ∈ b₁ → (T.filter fun B => x ∈ B).card = d3 x - 1 := by
    intro x hxb
    have heq : T.filter (fun B => x ∈ B) = (L3.filter fun B => x ∈ B).erase b₁ := by
      rw [show T = L3.erase b₁ from hT]; ext B; simp only [mem_filter, mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hb₁3, hxb⟩)]
  have hd3_pos_in : ∀ x : Fin 13, x ∈ b₁ → 1 ≤ d3 x := fun x hxb =>
    card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb₁3, hxb⟩⟩
  -- Active vertex set P2 = {v | d3 v ≤ 2}
  let P2 : Finset (Fin 13) := univ.filter fun v : Fin 13 => d3 v ≤ 2
  have hP2_card_le6 : P2.card ≤ 6 := by
    have hge : 2 * P2.card ≤ ∑ v ∈ P2, (4 - d3 v) := by
      calc 2 * P2.card = ∑ _v ∈ P2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ P2, (4 - d3 v) := sum_le_sum fun v hv => by have := (mem_filter.mp hv).2; omega
    have hle := (sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ P2)).trans (le_of_eq hsum_def)
    omega
  have hP2_all2_of_card6 : P2.card = 6 → ∀ v ∈ P2, d3 v = 2 := by
    intro h6 v hv
    by_contra hne
    have hdv : d3 v ≤ 2 := (mem_filter.mp hv).2
    have hge3 : 3 ≤ 4 - d3 v := by omega
    have hsum : 13 ≤ ∑ w ∈ P2, (4 - d3 w) := by
      rw [← add_sum_erase P2 (fun w => 4 - d3 w) hv]
      have hrest : 2 * (P2.erase v).card ≤ ∑ w ∈ P2.erase v, (4 - d3 w) := by
        calc 2 * (P2.erase v).card = ∑ _w ∈ P2.erase v, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ P2.erase v, (4 - d3 w) := sum_le_sum fun w hw => by
              have := (mem_filter.mp (mem_erase.mp hw).2).2; omega
      rw [card_erase_of_mem hv, h6] at hrest; omega
    have hle := (sum_le_sum_of_subset (f := fun w => 4 - d3 w) (subset_univ P2)).trans (le_of_eq hsum_def)
    omega
  -- Sort the 6 colors by w_raw:
  let w_raw (c : Fin 6) : ℕ :=
    ∑ v ∈ P2, if v ∈ S c then (if d3 v = 1 then 8 else if d3 v = 2 then 1 else 0) else 0
  obtain ⟨eC, heC_mono⟩ := exists_monotone_perm 6 w_raw
  let cols0 : Fin 6 → Fin 6 := fun j => eC j
  have hcols0_inj : Function.Injective cols0 := eC.injective
  have hcols0_surj : ∀ c : Fin 6, ∃ j : Fin 6, cols0 j = c := fun c => ⟨eC.symm c, eC.apply_symm_apply c⟩
  -- Code each vertex in P2:
  let u2 (v : Fin 13) : ℕ := ∑ j : Fin 6, if v ∈ S (cols0 j) then 2 ^ j.1 else 0
  let code2 (v : Fin 13) : ℕ := 128 * (d3 v + 1) + (if v ∈ b₁ then 64 else 0) + u2 v
  have hu2_eq : ∀ v : Fin 13, u2 v = ∑ j : Fin 6, if decide (v ∈ S (cols0 j)) = true then 2 ^ j.1 else 0 :=
    fun v => sum_congr rfl fun j _ => by by_cases h : v ∈ S (cols0 j) <;> simp [h]
  have hu2_lt : ∀ v : Fin 13, u2 v < 64 := fun v => by
    rw [hu2_eq v]; exact bit_sum6_lt (fun j => decide (v ∈ S (cols0 j)))
  have hu2_bit : ∀ v : Fin 13, ∀ j : Fin 6, (u2 v).testBit j.1 = decide (v ∈ S (cols0 j)) := fun v j => by
    rw [hu2_eq v]; exact bit_sum6_testBit (fun t : Fin 6 => decide (v ∈ S (cols0 t))) j
  have hu2_pop : ∀ v : Fin 13, pop6 (u2 v) = (T.filter fun B => v ∈ B).card := fun v => by
    have h := pop6_eq_card6 ⟨u2 v, hu2_lt v⟩
    rw [h, ← hcol_card_eq v]
    refine Finset.card_bij (fun j _ => cols0 j)
      (fun j hj => by
        have hb := (mem_filter.mp hj).2
        rw [hu2_bit v j] at hb
        exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hb⟩)
      (fun _ _ _ _ h => hcols0_inj h)
      (fun c hc => by
        obtain ⟨j, rfl⟩ := hcols0_surj c
        exact ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [hu2_bit v j]; exact decide_eq_true (mem_filter.mp hc).2⟩, rfl⟩)
  -- Pad P2 to Fin 6 → Option (Fin 13) and sort descending by code:
  let eP := Fintype.equivFinOfCardEq (Fintype.card_coe P2)
  let vs_init : Fin 6 → Option (Fin 13) := fun i =>
    if hi : i.1 < P2.card then some (eP.symm ⟨i.1, hi⟩).1 else none
  let cs_init : Fin 6 → ℕ := fun i => match vs_init i with | none => 0 | some v => code2 v
  obtain ⟨eV, heV_anti⟩ := exists_antitone_perm 6 cs_init
  let vs : Fin 6 → Option (Fin 13) := fun i => vs_init (eV i)
  let cs : Fin 6 → ℕ := fun i => cs_init (eV i)
  have hvs_inj : ∀ i j : Fin 6, ∀ x : Fin 13, vs i = some x → vs j = some x → i = j := by
    intro i j x hi hj
    dsimp only [vs, vs_init] at hi hj
    split_ifs at hi with h1; split_ifs at hj with h2
    injection hi with hx1; injection hj with hx2
    have heq : (⟨(eV i).1, h1⟩ : Fin P2.card) = ⟨(eV j).1, h2⟩ :=
      eP.symm.injective (Subtype.ext (hx1.trans hx2.symm))
    exact eV.injective (Fin.ext (Fin.mk.inj heq))
  have hvs_mem : ∀ i : Fin 6, ∀ v : Fin 13, vs i = some v → v ∈ P2 := by
    intro i v hv; dsimp only [vs, vs_init] at hv; split_ifs at hv with h1
    injection hv with hv'; subst hv'; exact (eP.symm ⟨(eV i).1, h1⟩).2
  have hvs_cov_P2 : ∀ v ∈ P2, ∃ i : Fin 6, vs i = some v := by
    intro v hv
    let k := eP ⟨v, hv⟩
    refine ⟨eV.symm ⟨k.1, lt_of_lt_of_le k.2 hP2_card_le6⟩, ?_⟩
    dsimp only [vs, vs_init]; rw [Equiv.apply_symm_apply, dif_pos k.2]
    congr 1; exact congrArg Subtype.val (eP.symm_apply_apply ⟨v, hv⟩)
  have hvs_cov : ∀ v : Fin 13, d3 v ≤ 2 → ∃ i : Fin 6, vs i = some v :=
    fun v hv => hvs_cov_P2 v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hcs_eq : ∀ i : Fin 6, cs i = match vs i with | none => 0 | some v => code2 v := fun _ => rfl
  have hcs_ok : ∀ i : Fin 6, match vs i with
      | none => cs i = 0
      | some v => 128 ≤ cs i ∧ cs i / 128 - 1 = d3 v ∧ d3 v ≤ 2 ∧
          (cs i / 64 % 2 = 1 ↔ v ∈ b₁) ∧
          ∀ j : Fin 6, v ∈ S (cols0 j) → (cs i % 64).testBit j.1 = true := by
    intro i
    cases hvi : vs i with
    | none => rw [hcs_eq, hvi]
    | some v =>
      have hvP := hvs_mem i v hvi
      have hdv : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hcv : cs i = code2 v := by rw [hcs_eq, hvi]
      have hu := hu2_lt v
      have hdiv128 : code2 v / 128 = d3 v + 1 := by dsimp only [code2]; split_ifs <;> omega
      have hdiv64 : code2 v / 64 % 2 = if v ∈ b₁ then 1 else 0 := by dsimp only [code2]; split_ifs <;> omega
      have hmod64 : code2 v % 64 = u2 v := by dsimp only [code2]; split_ifs <;> omega
      rw [hcv]
      refine ⟨by dsimp only [code2]; omega, by omega, hdv,
        by rw [hdiv64]; split_ifs with hb <;> simp [hb], fun j hj => ?_⟩
      rw [hmod64, hu2_bit v j, decide_eq_true hj]
  -- Every cs i is in tbl2:
  have hjs_ex : ∀ i : Fin 6, ∃ j : Fin 30, tbl2 j.1 = cs i := by
    intro i
    cases hvi : vs i with
    | none =>
      have h0 : cs i = 0 := by rw [hcs_eq, hvi]
      exact ⟨0, by rw [h0]; decide⟩
    | some v =>
      have hvP := hvs_mem i v hvi
      have hdv : d3 v ≤ 2 := (mem_filter.mp hvP).2
      have hcv : cs i = code2 v := by rw [hcs_eq, hvi]
      have hu := hu2_lt v
      have hlt512 : cs i < 512 := by rw [hcv]; dsimp only [code2]; split_ifs <;> omega
      refine tbl2_complete ⟨cs i, hlt512⟩ ?_
      have hdiv128 : cs i / 128 = d3 v + 1 := by rw [hcv]; dsimp only [code2]; split_ifs <;> omega
      have hdiv64 : cs i / 64 % 2 = if v ∈ b₁ then 1 else 0 := by rw [hcv]; dsimp only [code2]; split_ifs <;> omega
      have hmod64 : cs i % 64 = u2 v := by rw [hcv]; dsimp only [code2]; split_ifs <;> omega
      have hpop := hu2_pop v
      by_cases hvb : v ∈ b₁
      · have hpos := hd3_pos_in v hvb
        rw [hT_deg_in v hvb] at hpop
        interval_cases hdv' : d3 v
        · have hu0 : u2 v = 0 := by
            have hcard0 : (univ.filter fun j : Fin 6 => (u2 v).testBit j.1).card = 0 := by
              rw [← pop6_eq_card6 ⟨u2 v, hu⟩]; omega
            rw [card_eq_zero] at hcard0
            exact sum_eq_zero fun j _ => if_neg fun h => by
              have : j ∈ univ.filter (fun j : Fin 6 => (u2 v).testBit j.1) :=
                mem_filter.mpr ⟨mem_univ _, by rw [hu2_bit v j, decide_eq_true h]⟩
              rw [hcard0] at this; exact notMem_empty _ this
          right; right; left; change cs i = 320; rw [hcv]; dsimp only [code2]; rw [hdv', if_pos hvb, hu0]
        · right; right; right; right; right
          exact ⟨by omega, by rw [hdiv64, if_pos hvb], by rw [hmod64]; omega⟩
      · rw [hT_deg_out v hvb] at hpop
        interval_cases hdv' : d3 v
        · have hu0 : u2 v = 0 := by
            have hcard0 : (univ.filter fun j : Fin 6 => (u2 v).testBit j.1).card = 0 := by
              rw [← pop6_eq_card6 ⟨u2 v, hu⟩]; omega
            rw [card_eq_zero] at hcard0
            exact sum_eq_zero fun j _ => if_neg fun h => by
              have : j ∈ univ.filter (fun j : Fin 6 => (u2 v).testBit j.1) :=
                mem_filter.mpr ⟨mem_univ _, by rw [hu2_bit v j, decide_eq_true h]⟩
              rw [hcard0] at this; exact notMem_empty _ this
          right; left; change cs i = 128; rw [hcv]; dsimp only [code2]; rw [hdv', if_neg hvb, hu0]
        · right; right; right; left
          exact ⟨by omega, by rw [hdiv64, if_neg hvb], by rw [hmod64]; omega⟩
        · right; right; right; right; left
          exact ⟨by omega, by rw [hdiv64, if_neg hvb], by rw [hmod64]; omega⟩
  let js : Fin 6 → Fin 30 := fun i => (hjs_ex i).choose
  have hjs_tbl : ∀ i : Fin 6, tbl2 (js i).1 = cs i := fun i => (hjs_ex i).choose_spec
  have hjs_anti : ∀ a b : Fin 6, a ≤ b → (js b).1 ≤ (js a).1 := fun a b hab => by
    rw [← tbl2_mono, hjs_tbl b, hjs_tbl a]; exact heV_anti a b hab
  -- Helper: sum over Fin 6 of any function vanishing on none equals sum over P2
  have hsum_P2 : ∀ (f : Fin 13 → ℕ),
      ∑ i : Fin 6, (match vs i with | none => 0 | some v => f v) = ∑ v ∈ P2, f v := by
    intro f
    have hsplit : ∑ i : Fin 6, (match vs i with | none => 0 | some v => f v) =
        ∑ i ∈ univ.filter (fun i : Fin 6 => (vs i).isSome), (match vs i with | none => 0 | some v => f v) := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 6 => (vs i).isSome)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin 6 => ¬(vs i).isSome),
          (match vs i with | none => 0 | some v => f v) = 0 :=
        sum_eq_zero fun i hi => by
          have hns := (mem_filter.mp hi).2
          cases hvi : vs i with
          | none => rfl
          | some v => rw [hvi] at hns; simp at hns
      omega
    rw [hsplit]
    refine Finset.sum_bij (fun i _ => (vs i).getD 0)
      (fun i hi => by
        cases hvi : vs i with
        | none => exfalso; have := (mem_filter.mp hi).2; rw [hvi] at this; simp at this
        | some v => exact hvs_mem i v hvi)
      (fun a ha b hb hab => by
        cases hva : vs a with
        | none => exfalso; have := (mem_filter.mp ha).2; rw [hva] at this; simp at this
        | some va =>
          cases hvb : vs b with
          | none => exfalso; have := (mem_filter.mp hb).2; rw [hvb] at this; simp at this
          | some vb => rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab; exact hvs_inj a b va hva hvb)
      (fun v hv => by
        obtain ⟨i, hi⟩ := hvs_cov_P2 v hv
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; rfl⟩, by simp [hi]⟩)
      (fun i hi => by
        cases hvi : vs i with
        | none => exfalso; have := (mem_filter.mp hi).2; rw [hvi] at this; simp at this
        | some v => simp [hvi])
  -- Check tot = ∑ v ∈ P2, (4 - d3 v) ≤ 12:
  have hcost_i : ∀ i : Fin 6, cost2 (cs i) = match vs i with | none => 0 | some v => 4 - d3 v := by
    intro i
    cases hvi : vs i with
    | none =>
      have h0 : cs i = 0 := by rw [hcs_eq, hvi]
      simp [cost2, h0]
    | some v =>
      have hc := hcs_ok i; rw [hvi] at hc
      have hge := hc.1; have hdiv := hc.2.1; have hdle := hc.2.2.1
      change cost2 (cs i) = 4 - d3 v
      dsimp only [cost2]; rw [if_neg (by omega), ← hdiv]; omega
  have htot_eq : cost2 (cs 0) + cost2 (cs 1) + cost2 (cs 2) + cost2 (cs 3) + cost2 (cs 4) + cost2 (cs 5) =
      ∑ v ∈ P2, (4 - d3 v) := by
    have h6 : cost2 (cs 0) + cost2 (cs 1) + cost2 (cs 2) + cost2 (cs 3) + cost2 (cs 4) + cost2 (cs 5) =
        ∑ i : Fin 6, cost2 (cs i) := by rw [Fin.sum_univ_six]
    rw [h6, sum_congr rfl fun i _ => hcost_i i, hsum_P2]
  have htot_le12 : cost2 (cs 0) + cost2 (cs 1) + cost2 (cs 2) + cost2 (cs 3) + cost2 (cs 4) + cost2 (cs 5) ≤ 12 := by
    rw [htot_eq]; exact (sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ P2)).trans (le_of_eq hsum_def)
  -- Close tot = 0 immediately via good2P_all_zero:
  by_cases htot0 : cost2 (cs 0) + cost2 (cs 1) + cost2 (cs 2) + cost2 (cs 3) + cost2 (cs 4) + cost2 (cs 5) = 0
  · have hall0 : ∀ i : Fin 6, cs i = 0 := fun i => by
      have hc0 : cost2 (cs i) = 0 := by
        fin_cases i
        · change cost2 (cs 0) = 0; omega
        · change cost2 (cs 1) = 0; omega
        · change cost2 (cs 2) = 0; omega
        · change cost2 (cs 3) = 0; omega
        · change cost2 (cs 4) = 0; omega
        · change cost2 (cs 5) = 0; omega
      cases hvi : vs i with
      | none => rw [hcs_eq, hvi]
      | some v => have hc := hcs_ok i; rw [hvi] at hc; have hdle := hc.2.2.1; rw [hcost_i i, hvi] at hc0; change 4 - d3 v = 0 at hc0; omega
    exact good2P_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 hmeet
      cols0 hcols0_inj vs hvs_inj hvs_cov cs (fun _ => 0) (fun _ => 0) hcs_ok
      (fun _ => by decide) (fun _ _ _ _ h => by simp at h) 6 0 (Or.inl rfl)
      (by rw [hall0 0, hall0 1, hall0 2, hall0 3, hall0 4, hall0 5]; exact good2P_all_zero)
  -- Prove rw2Mono W = true:
  have hrw_mono : rw2Mono (rw2E (js 0).1 + rw2E (js 1).1 + rw2E (js 2).1 + rw2E (js 3).1 + rw2E (js 4).1 + rw2E (js 5).1) = true := by
    have hfield : ∀ col : Fin 6,
        (rw2E (js 0).1 + rw2E (js 1).1 + rw2E (js 2).1 + rw2E (js 3).1 + rw2E (js 4).1 + rw2E (js 5).1) / 64 ^ col.1 % 64 =
        w_raw (cols0 col) := by
      intro col
      have hsum6 : rw2E (js 0).1 + rw2E (js 1).1 + rw2E (js 2).1 + rw2E (js 3).1 + rw2E (js 4).1 + rw2E (js 5).1 =
          ∑ i : Fin 6, rw2E (js i).1 := (Fin.sum_univ_six (fun i : Fin 6 => rw2E (js i).1)).symm
      rw [hsum6]
      have hnc : ∀ q : ℕ, ∑ i : Fin 6, (rw2E (js i).1 / 64 ^ q % 64) < 64 := by
        intro q
        by_cases hq : q < 6
        · have hle : ∀ i : Fin 6, rw2E (js i).1 / 64 ^ q % 64 ≤ 8 := fun i => by
            have hs := rw2E_spec (js i) ⟨q, hq⟩; dsimp only at hs; rw [hs]; split_ifs <;> omega
          have := sum_le_sum fun i (_ : i ∈ univ) => hle i
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this; omega
        · have h0 : ∀ i : Fin 6, rw2E (js i).1 / 64 ^ q % 64 = 0 := fun i => by
            have hlt : rw2E (js i).1 < 64 ^ 6 := by dsimp only [rw2E]; omega
            have hge : 64 ^ 6 ≤ 64 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hge), Nat.zero_mod]
          rw [sum_eq_zero fun i _ => h0 i]; omega
      rw [base_sum_no_carry 64 (by omega) (fun i => rw2E (js i).1) hnc col.1]
      have hterm : ∀ i : Fin 6, rw2E (js i).1 / 64 ^ col.1 % 64 =
          match vs i with
          | none => 0
          | some v => if v ∈ S (cols0 col) then (if d3 v = 1 then 8 else if d3 v = 2 then 1 else 0) else 0 := by
        intro i
        rw [rw2E_spec (js i) col, hjs_tbl i]
        cases hvi : vs i with
        | none =>
          have h0 : cs i = 0 := by rw [hcs_eq, hvi]
          simp [h0]
        | some v =>
          have hcv : cs i = code2 v := by rw [hcs_eq, hvi]
          have hu := hu2_lt v
          have hdiv128 : cs i / 128 = d3 v + 1 := by rw [hcv]; dsimp only [code2]; split_ifs <;> omega
          have hmod64 : cs i % 64 = u2 v := by rw [hcv]; dsimp only [code2]; split_ifs <;> omega
          rw [hdiv128, hmod64, hu2_bit v col]
          by_cases hvS : v ∈ S (cols0 col)
          · simp only [hvS, decide_true, ↓reduceIte]
            by_cases h1 : d3 v = 1
            · rw [if_pos (by omega), if_pos h1]
            · rw [if_neg (by omega), if_neg h1]
              by_cases h2 : d3 v = 2
              · rw [if_pos (by omega), if_pos h2]
              · rw [if_neg (by omega), if_neg h2]
          · simp [hvS]
      rw [sum_congr rfl fun i _ => hterm i, hsum_P2]
    have h01 := heC_mono 0 1 (by decide)
    have h12 := heC_mono 1 2 (by decide)
    have h23 := heC_mono 2 3 (by decide)
    have h34 := heC_mono 3 4 (by decide)
    have h45 := heC_mono 4 5 (by decide)
    have hf0 := hfield 0; have hf1 := hfield 1; have hf2 := hfield 2
    have hf3 := hfield 3; have hf4 := hfield 4; have hf5 := hfield 5
    dsimp only [rw2Mono, cols0] at hf0 hf1 hf2 hf3 hf4 hf5 ⊢
    simp only [Fin.val_zero, Fin.val_one, pow_zero, Nat.div_one, pow_one] at hf0 hf1
    change _ / 4096 % 64 = _ at hf2
    change _ / 262144 % 64 = _ at hf3
    change _ / 16777216 % 64 = _ at hf4
    change _ / 1073741824 % 64 = _ at hf5
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩
  -- Basic helper lemmas for bit membership / slot extraction:
  have hbit_iff : ∀ (i : Fin 6) (v : Fin 13), vs i = some v → ∀ col : Fin 6,
      (cs i % 64).testBit col.1 = true ↔ v ∈ S (cols0 col) := fun i v hvi col => by
    have hcv : cs i = code2 v := by rw [hcs_eq, hvi]
    have hmod : cs i % 64 = u2 v := by rw [hcv]; dsimp only [code2]; have := hu2_lt v; split_ifs <;> omega
    rw [hmod, hu2_bit v col, decide_eq_true_iff]
  have hbit_none : ∀ (i : Fin 6), vs i = none → ∀ col : ℕ, (cs i % 64).testBit col = false := fun i hvi col => by
    have h0 : cs i = 0 := by rw [hcs_eq, hvi]
    simp [h0]
  have hinb_iff : ∀ (i : Fin 6), isInb2 (cs i) = true ↔ ∃ v : Fin 13, vs i = some v ∧ v ∈ b₁ := fun i => by
    cases hvi : vs i with
    | none =>
      have h0 : cs i = 0 := by rw [hcs_eq, hvi]
      simp [isInb2, h0]
    | some v =>
      have hc := hcs_ok i; rw [hvi] at hc
      simp only [isInb2, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Option.some.injEq, exists_eq_left']
      exact ⟨fun h => hc.2.2.2.1.mp h.2, fun hb => ⟨hc.1, hc.2.2.2.1.mpr hb⟩⟩
  -- Prove n0 ≤ 1 and ninb ≤ 4:
  have hn0_le1 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 128 ≤ 1 := by
    have hcnt : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 128 =
        (univ.filter fun i : Fin 6 => cs i = 128).card := by
      rw [card_filter, Fin.sum_univ_six]; rfl
    rw [hcnt]
    have hsub : (univ.filter fun i : Fin 6 => cs i = 128).card ≤ (univ \ L3.biUnion id).card := by
      refine Finset.card_le_card_of_injOn (fun i => (vs i).getD 0) ?_ ?_
      · intro i hi
        have h128 : cs i = 128 := (mem_filter.mp hi).2
        cases hvi : vs i with
        | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; omega
        | some v =>
          have hc := hcs_ok i; rw [hvi, h128] at hc
          have hd0 : d3 v = 0 := by have := hc.2.1; omega
          change (vs i).getD 0 ∈ univ \ L3.biUnion id
          rw [hvi]; simp only [Option.getD_some, mem_sdiff, mem_univ, true_and, mem_biUnion, id_eq]
          rintro ⟨B, hBL3, hvB⟩
          have hpos : 1 ≤ d3 v := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBL3, hvB⟩⟩
          omega
      · intro a ha b hb hab
        have ha1 : cs a = 128 := (mem_filter.mp ha).2; have hb1 : cs b = 128 := (mem_filter.mp hb).2
        cases hva : vs a with
        | none => have h0 := hcs_eq a; rw [hva] at h0; dsimp only at h0; omega
        | some va =>
          cases hvb : vs b with
          | none => have h0 := hcs_eq b; rw [hvb] at h0; dsimp only at h0; omega
          | some vb => dsimp only at hab; rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab; exact hvs_inj a b va hva hvb
    have hsd : (univ \ L3.biUnion id).card ≤ 1 := by
      have hW12' : 12 ≤ (L3.biUnion id).card := hW12
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
    exact hsub.trans hsd
  have hninb_le4 : (if isInb2 (cs 0) then 1 else 0) + (if isInb2 (cs 1) then 1 else 0) +
      (if isInb2 (cs 2) then 1 else 0) + (if isInb2 (cs 3) then 1 else 0) +
      (if isInb2 (cs 4) then 1 else 0) + (if isInb2 (cs 5) then 1 else 0) ≤ 4 := by
    have hcnt : (if isInb2 (cs 0) then 1 else 0) + (if isInb2 (cs 1) then 1 else 0) +
        (if isInb2 (cs 2) then 1 else 0) + (if isInb2 (cs 3) then 1 else 0) +
        (if isInb2 (cs 4) then 1 else 0) + (if isInb2 (cs 5) then 1 else 0) =
        (univ.filter fun i : Fin 6 => isInb2 (cs i) = true).card := by
      rw [card_filter, Fin.sum_univ_six]
    rw [hcnt, ← hb₁4]
    refine Finset.card_le_card_of_injOn (fun i => (vs i).getD 0) ?_ ?_
    · intro i hi
      obtain ⟨v, hvi, hvb⟩ := (hinb_iff i).mp (mem_filter.mp hi).2
      dsimp only; rw [hvi]; exact hvb
    · intro a ha b hb hab
      obtain ⟨va, hva, _⟩ := (hinb_iff a).mp (mem_filter.mp ha).2
      obtain ⟨vb, hvb, _⟩ := (hinb_iff b).mp (mem_filter.mp hb).2
      dsimp only at hab; rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
      exact hvs_inj a b va hva hvb
  -- Relate colCnt2, colInb2, pairCnt2 to Finset cards and prove okL12 = true:
  have hcolCnt_eq : ∀ col : Fin 6,
      colCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col.1 = (P2 ∩ S (cols0 col)).card := by
    intro col
    have h1 : colCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col.1 =
        ∑ i : Fin 6, if (cs i % 64).testBit col.1 then 1 else 0 :=
      (Fin.sum_univ_six (fun i : Fin 6 => if (cs i % 64).testBit col.1 = true then 1 else 0)).symm
    rw [h1]
    have h2 : ∀ i : Fin 6, (if (cs i % 64).testBit col.1 then 1 else 0) =
        match vs i with | none => 0 | some v => if v ∈ S (cols0 col) then 1 else 0 := fun i => by
      cases hvi : vs i with
      | none => simp [hbit_none i hvi col.1]
      | some v => simp [hbit_iff i v hvi col]
    rw [sum_congr rfl fun i _ => h2 i, hsum_P2, ← card_filter, filter_mem_eq_inter]
  have hcolInb_eq : ∀ col : Fin 6,
      colInb2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col.1 = (P2 ∩ (b₁ ∩ S (cols0 col))).card := by
    intro col
    have h1 : colInb2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col.1 =
        ∑ i : Fin 6, if isInb2 (cs i) && (cs i % 64).testBit col.1 then 1 else 0 :=
      (Fin.sum_univ_six (fun i : Fin 6 => if (isInb2 (cs i) && (cs i % 64).testBit col.1) = true then 1 else 0)).symm
    rw [h1]
    have h2 : ∀ i : Fin 6, (if isInb2 (cs i) && (cs i % 64).testBit col.1 then 1 else 0) =
        match vs i with | none => 0 | some v => if v ∈ b₁ ∩ S (cols0 col) then 1 else 0 := fun i => by
      cases hvi : vs i with
      | none => simp [hbit_none i hvi col.1]
      | some v =>
        by_cases hvb : v ∈ b₁ <;> by_cases hvS : v ∈ S (cols0 col)
        · have hi := (hinb_iff i).mpr ⟨v, hvi, hvb⟩
          have hb := (hbit_iff i v hvi col).mpr hvS
          simp [hi, hb, hvb, hvS]
        · have hb : (cs i % 64).testBit col.1 = false := Bool.eq_false_iff.mpr fun h => hvS ((hbit_iff i v hvi col).mp h)
          simp [hb, hvS]
        · have hi : isInb2 (cs i) = false := Bool.eq_false_iff.mpr fun h => by
            obtain ⟨w, hwi, hwb⟩ := (hinb_iff i).mp h
            exact hvb (Option.some.inj (hvi.symm.trans hwi) ▸ hwb)
          simp [hi, hvb]
        · have hb : (cs i % 64).testBit col.1 = false := Bool.eq_false_iff.mpr fun h => hvS ((hbit_iff i v hvi col).mp h)
          simp [hb, hvS]
    rw [sum_congr rfl fun i _ => h2 i, hsum_P2, ← card_filter, filter_mem_eq_inter]
  have hokL12 : okL12 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) = true := by
    unfold okL12
    rw [Bool.and_eq_true]
    constructor
    · refine allLt_intro fun col hcol => ?_
      let c : Fin 6 := ⟨col, hcol⟩
      have htot_c : colCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col = (P2 ∩ S (cols0 c)).card := hcolCnt_eq c
      have hinb_c : colInb2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col = (P2 ∩ (b₁ ∩ S (cols0 c))).card := hcolInb_eq c
      have hb_le2 : (b₁ ∩ S (cols0 c)).card ≤ 2 := by
        have h1 := card_b1_inter_color_class_le L hlin b₁ hb₁L
          ((univ.filter fun A : ↑T => c3 A = cols0 c).image Subtype.val)
          (fun A hA => by obtain ⟨X, _, rfl⟩ := mem_image.mp hA; exact (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact X.2)).2).1)
          (fun hmem => by obtain ⟨X, _, hX⟩ := mem_image.mp hmem; exact (mem_erase.mp (by rw [← hT]; exact X.2)).1 hX)
        have hbi : ((univ.filter fun A : ↑T => c3 A = cols0 c).image Subtype.val).biUnion id = S (cols0 c) := by
          ext v; simp only [S, mem_biUnion, mem_image, id_eq]
          exact ⟨fun ⟨_, ⟨A, hAf, rfl⟩, hv⟩ => ⟨A, hAf, hv⟩, fun ⟨A, hAf, hv⟩ => ⟨A.1, ⟨A, hAf, rfl⟩, hv⟩⟩
        rw [hbi, card_image_of_injective _ Subtype.val_injective, hcol2 (cols0 c)] at h1; exact h1
      have hinb_le2 : (P2 ∩ (b₁ ∩ S (cols0 c))).card ≤ 2 := (card_le_card inter_subset_right).trans hb_le2
      have htot_le6 : (P2 ∩ S (cols0 c)).card ≤ 6 := (card_le_card inter_subset_right).trans (le_of_eq (hS6 (cols0 c)))
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.ble_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      by_cases h0 : colInb2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col = 0
      · right
        obtain ⟨xb, hxb⟩ := hmeet (cols0 c)
        have hxb_notP : xb ∉ P2 := fun hP => by
          have hpos : 1 ≤ (P2 ∩ (b₁ ∩ S (cols0 c))).card := card_pos.mpr ⟨xb, mem_inter.mpr ⟨hP, hxb⟩⟩
          omega
        have hsub : P2 ∩ S (cols0 c) ⊆ (S (cols0 c)).erase xb := fun v hv =>
          mem_erase.mpr ⟨fun heq => hxb_notP (heq ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
        have hle5 : (P2 ∩ S (cols0 c)).card ≤ 5 := by
          have := (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_inter.mp hxb).2, hS6 (cols0 c)])
          exact this
        omega
      · left; exact nat_beq_false h0
    · refine allLt_intro fun c1 hc1 => allLt_intro fun c2 hc2 => ?_
      let col1 : Fin 6 := ⟨c1, hc1⟩
      let col2 : Fin 6 := ⟨c2, by omega⟩
      have hne : col2 ≠ col1 := fun h => by have := congrArg Fin.val h; dsimp only [col1, col2] at this; omega
      have hpc_eq : pairCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col2.1 col1.1 =
          (P2 ∩ (S (cols0 col2) ∩ S (cols0 col1))).card := by
        have h1 : pairCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col2.1 col1.1 =
            ∑ i : Fin 6, if Nat.beq (Nat.land (cs i % 64) (2 ^ col2.1 + 2 ^ col1.1)) (2 ^ col2.1 + 2 ^ col1.1) then 1 else 0 :=
          (Fin.sum_univ_six (fun i : Fin 6 => if Nat.beq (Nat.land (cs i % 64) (2 ^ col2.1 + 2 ^ col1.1)) (2 ^ col2.1 + 2 ^ col1.1) = true then 1 else 0)).symm
        rw [h1]
        have h2 : ∀ i : Fin 6,
            (if Nat.beq (Nat.land (cs i % 64) (2 ^ col2.1 + 2 ^ col1.1)) (2 ^ col2.1 + 2 ^ col1.1) then 1 else 0) =
            match vs i with | none => 0 | some v => if v ∈ S (cols0 col2) ∩ S (cols0 col1) then 1 else 0 := fun i => by
          cases hvi : vs i with
          | none =>
            have h0 : cs i = 0 := by rw [hcs_eq, hvi]
            have hpos : 0 < 2 ^ col2.1 + 2 ^ col1.1 := Nat.add_pos_left (Nat.two_pow_pos col2.1) _
            have hne0 : Nat.beq 0 (2 ^ col2.1 + 2 ^ col1.1) = false := nat_beq_false (Nat.ne_of_lt hpos)
            simp [h0, hne0]
          | some v =>
            have hiff := land_pair_eq_iff ⟨cs i % 64, Nat.mod_lt _ (by decide : 0 < 64)⟩ col2 col1 hne
            dsimp only at hiff
            rw [hbit_iff i v hvi col2, hbit_iff i v hvi col1] at hiff
            by_cases hm : v ∈ S (cols0 col2) ∩ S (cols0 col1)
            · have htr : Nat.land (cs i % 64) (2 ^ col2.1 + 2 ^ col1.1) = 2 ^ col2.1 + 2 ^ col1.1 :=
                hiff.mpr (mem_inter.mp hm)
              dsimp only; rw [if_pos (Nat.beq_eq.mpr htr), if_pos hm]
            · have hfa : Nat.land (cs i % 64) (2 ^ col2.1 + 2 ^ col1.1) ≠ 2 ^ col2.1 + 2 ^ col1.1 :=
                fun h => hm (mem_inter.mpr (hiff.mp h))
              have hbeq : Nat.beq (Nat.land (cs i % 64) (2 ^ col2.1 + 2 ^ col1.1)) (2 ^ col2.1 + 2 ^ col1.1) = false :=
                nat_beq_false hfa
              dsimp only; rw [if_neg (by rw [hbeq]; decide), if_neg hm]
        rw [sum_congr rfl fun i _ => h2 i, hsum_P2, ← card_filter, filter_mem_eq_inter]
      have hinter_le4 : (S (cols0 col2) ∩ S (cols0 col1)).card ≤ 4 := by
        have hTL : T ⊆ L := fun A hA => (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact hA)).2).1
        have h1 := card_inter_color_classes_le L hlin T hTL
          ((univ.filter fun A : ↑T => c3 A = cols0 col2).image Subtype.val)
          ((univ.filter fun A : ↑T => c3 A = cols0 col1).image Subtype.val)
          (fun A hA => by obtain ⟨X, _, rfl⟩ := mem_image.mp hA; exact X.2)
          (fun A hA => by obtain ⟨X, _, rfl⟩ := mem_image.mp hA; exact X.2)
          (by
            rw [Finset.disjoint_left]; intro A hA1 hA2
            obtain ⟨X1, hX1f, rfl⟩ := mem_image.mp hA1
            obtain ⟨X2, hX2f, hXeq⟩ := mem_image.mp hA2
            have hX : X1 = X2 := Subtype.ext hXeq.symm
            subst hX
            exact hcols0_inj.ne hne ((mem_filter.mp hX1f).2.symm.trans (mem_filter.mp hX2f).2))
        have hbi : ∀ k : Fin 6, ((univ.filter fun A : ↑T => c3 A = cols0 k).image Subtype.val).biUnion id = S (cols0 k) := fun k => by
          ext v; simp only [S, mem_biUnion, mem_image, id_eq]
          exact ⟨fun ⟨_, ⟨A, hAf, rfl⟩, hv⟩ => ⟨A, hAf, hv⟩, fun ⟨A, hAf, hv⟩ => ⟨A.1, ⟨A, hAf, rfl⟩, hv⟩⟩
        rw [hbi col2, hbi col1, card_image_of_injective _ Subtype.val_injective,
            card_image_of_injective _ Subtype.val_injective, hcol2 (cols0 col2), hcol2 (cols0 col1)] at h1
        exact h1
      have hle4 : (P2 ∩ (S (cols0 col2) ∩ S (cols0 col1))).card ≤ 4 :=
        (card_le_card inter_subset_right).trans hinter_le4
      simp only [Nat.ble_eq]; change pairCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col2.1 col1.1 ≤ 4; omega
  -- Dispatch Special #2: 4 × (d_3 = 1, inb = 0, u = 32), c4 = c5 = 0 -> close_4_d1_u32_n6!
  by_cases hs2 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 288 = 4 ∧ cs 4 = 0 ∧ cs 5 = 0
  · obtain ⟨hcnt4, hc4_0, hc5_0⟩ := hs2
    have hall288 : cs 0 = 288 ∧ cs 1 = 288 ∧ cs 2 = 288 ∧ cs 3 = 288 := by
      dsimp only [cnt2Eq] at hcnt4
      simp only [hc4_0, hc5_0, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hcnt4
      split_ifs at hcnt4 with h0 h1 h2 h3 <;> first | exact ⟨h0, h1, h2, h3⟩ | omega
    have hsome4 : ∀ i : Fin 4, ∃ v : Fin 13, vs ⟨i.1, by omega⟩ = some v := fun i => by
      cases hvi : vs ⟨i.1, by omega⟩ with
      | none =>
        have h0 := hcs_eq ⟨i.1, by omega⟩; rw [hvi] at h0; dsimp only at h0
        fin_cases i
        · change cs 0 = 0 at h0; omega
        · change cs 1 = 0 at h0; omega
        · change cs 2 = 0 at h0; omega
        · change cs 3 = 0 at h0; omega
      | some v => exact ⟨v, rfl⟩
    let vv : Fin 4 → Fin 13 := fun i => (hsome4 i).choose
    have hvv_eq : ∀ i : Fin 4, vs ⟨i.1, by omega⟩ = some (vv i) := fun i => (hsome4 i).choose_spec
    have hvv_inj : Function.Injective vv := fun a b hab =>
      Fin.ext (Fin.mk.inj (hvs_inj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (vv a) (hvv_eq a) (hab ▸ hvv_eq b)))
    have hvv_info : ∀ i : Fin 4, vv i ∉ b₁ ∧ d3 (vv i) = 1 ∧ vv i ∈ S (cols0 5) ∧
        ∀ c : Fin 6, c ≠ cols0 5 → vv i ∉ S c := fun i => by
      have hc288 : cs ⟨i.1, by omega⟩ = 288 := by fin_cases i <;> simp [hall288]
      have hok := hcs_ok ⟨i.1, by omega⟩; rw [hvv_eq i, hc288] at hok
      have hnb : vv i ∉ b₁ := fun hb => by have := hok.2.2.2.1.mpr hb; omega
      have hd1 : d3 (vv i) = 1 := by have := hok.2.1; omega
      have hv5 : vv i ∈ S (cols0 5) := (hbit_iff ⟨i.1, by omega⟩ (vv i) (hvv_eq i) 5).mp (by rw [hc288]; decide)
      have hnotc : ∀ c : Fin 6, c ≠ cols0 5 → vv i ∉ S c := fun c hne hvc => by
        have hcol1 : (univ.filter fun c' : Fin 6 => vv i ∈ S c').card = 1 := by
          rw [hcol_card_eq (vv i), hT_deg_out (vv i) hnb, hd1]
        have hsub : ({c, cols0 5} : Finset (Fin 6)) ⊆ univ.filter fun c' : Fin 6 => vv i ∈ S c' := fun x hx => by
          simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
        have := card_le_card hsub; rw [card_pair hne] at this; omega
      exact ⟨hnb, hd1, hv5, hnotc⟩
    let U : Finset (Fin 13) := univ.image vv
    have hU4 : U.card = 4 := by rw [card_image_of_injective _ hvv_inj, card_univ, Fintype.card_fin]
    have hU_sum12 : ∑ v ∈ U, (4 - d3 v) = 12 := by
      rw [sum_image (fun a _ b _ h => hvv_inj h)]
      have h3 : ∀ i : Fin 4, 4 - d3 (vv i) = 3 := fun i => by have := (hvv_info i).2.1; omega
      simp_rw [h3, sum_const, card_univ, Fintype.card_fin]; decide
    have hrest4 : ∀ v : Fin 13, v ∉ U → 4 ≤ d3 v := fun v hvU => by
      have hle := sum_le_sum_of_subset (f := fun x => 4 - d3 x) (subset_univ (insert v U))
      rw [sum_insert hvU, hU_sum12] at hle; have := hd4 v; omega
    -- Split U across the 2 disjoint triples t1, t2 of cols0 5 (each gets 2 points since neither is isolated!):
    obtain ⟨t1, t2, ht12, hC5⟩ := card_eq_two.mp (hcol2 (cols0 5))
    have ht1c : c3 t1 = cols0 5 := (mem_filter.mp (show t1 ∈ univ.filter (fun A : ↑T => c3 A = cols0 5) by rw [hC5]; exact mem_insert_self t1 {t2})).2
    have ht2c : c3 t2 = cols0 5 := (mem_filter.mp (show t2 ∈ univ.filter (fun A : ↑T => c3 A = cols0 5) by rw [hC5]; exact mem_insert_of_mem (mem_singleton_self t2))).2
    have hdisj12 : Disjoint t1.1 t2.1 := by
      rw [Finset.disjoint_iff_inter_eq_empty]; by_contra hne
      exact hc3 t1 t2 ht12 (nonempty_iff_ne_empty.mpr hne) (ht1c.trans ht2c.symm)
    have hle2 : ∀ t : ↑T, (t.1 ∩ U).card ≤ 2 := fun t => by
      have ht3 : t.1.card = 3 := by
        obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t.1 hL hne; omega
      by_contra hgt
      have heq : t.1 ∩ U = t.1 := eq_of_subset_of_card_le inter_subset_left (by omega)
      obtain ⟨w, hwt, hw2⟩ := hno_iso t.1 t.2
      have hwU : w ∈ U := (mem_inter.mp (heq.symm ▸ hwt)).2
      obtain ⟨i, _, rfl⟩ := mem_image.mp hwU; change 2 ≤ d3 (vv i) at hw2; have := (hvv_info i).2.1; omega
    have hUsub : U ⊆ (t1.1 ∩ U) ∪ (t2.1 ∩ U) := fun v hv => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hv
      obtain ⟨A, hAf, hvA⟩ := mem_biUnion.mp (hvv_info i).2.2.1
      rw [hC5] at hAf
      rcases mem_insert.mp hAf with rfl | h'
      · exact mem_union_left _ (mem_inter.mpr ⟨hvA, hv⟩)
      · rw [mem_singleton.mp h'] at hvA; exact mem_union_right _ (mem_inter.mpr ⟨hvA, hv⟩)
    have hcard_un := (card_le_card hUsub).trans (card_union_le _ _)
    have ht1_2 : (t1.1 ∩ U).card = 2 := by have := hle2 t1; have := hle2 t2; omega
    have ht2_2 : (t2.1 ∩ U).card = 2 := by have := hle2 t1; have := hle2 t2; omega
    obtain ⟨w1, w2, hw12, h1eq⟩ := card_eq_two.mp ht1_2
    obtain ⟨w3, w4, hw34, h2eq⟩ := card_eq_two.mp ht2_2
    have hw1m : w1 ∈ t1.1 ∧ w1 ∈ U := mem_inter.mp (h1eq ▸ mem_insert_self w1 {w2})
    have hw2m : w2 ∈ t1.1 ∧ w2 ∈ U := mem_inter.mp (h1eq ▸ mem_insert_of_mem (mem_singleton_self w2))
    have hw3m : w3 ∈ t2.1 ∧ w3 ∈ U := mem_inter.mp (h2eq ▸ mem_insert_self w3 {w4})
    have hw4m : w4 ∈ t2.1 ∧ w4 ∈ U := mem_inter.mp (h2eq ▸ mem_insert_of_mem (mem_singleton_self w4))
    have hw13 : w1 ≠ w3 := fun h => disjoint_left.mp hdisj12 hw1m.1 (h ▸ hw3m.1)
    have hw14 : w1 ≠ w4 := fun h => disjoint_left.mp hdisj12 hw1m.1 (h ▸ hw4m.1)
    have hw23 : w2 ≠ w3 := fun h => disjoint_left.mp hdisj12 hw2m.1 (h ▸ hw3m.1)
    have hw24 : w2 ≠ w4 := fun h => disjoint_left.mp hdisj12 hw2m.1 (h ▸ hw4m.1)
    have hUeq : ({w1, w2, w3, w4} : Finset (Fin 13)) = U := by
      refine eq_of_subset_of_card_le (fun x hx => by
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl; exact hw1m.2; exact hw2m.2; exact hw3m.2; exact hw4m.2) ?_
      rw [card_insert_of_notMem (by simp [hw12, hw13, hw14]), card_insert_of_notMem (by simp [hw23, hw24]),
          card_pair hw34, hU4]
    -- Find q ∈ t1 \ U -> d3 q = 4 -> q lies in another triple B ∈ T -> c_hit = c3 B ≠ cols0 5!
    have ht13 : t1.1.card = 3 := by
      obtain ⟨hne, hL3⟩ := mem_erase.mp (by rw [← hT]; exact t1.2); obtain ⟨hL, hge⟩ := mem_filter.mp hL3; have := hb3 t1.1 hL hne; omega
    have hq_pos : 0 < (t1.1 \ U).card := by have := card_sdiff_add_card_inter t1.1 U; omega
    obtain ⟨q, hq⟩ := card_pos.mp hq_pos
    obtain ⟨hqt1, hqU⟩ := mem_sdiff.mp hq
    have hqd4 := hrest4 q hqU
    have hqT3 : 3 ≤ (T.filter fun B => q ∈ B).card := by
      by_cases hqb : q ∈ b₁
      · rw [hT_deg_in q hqb]; omega
      · rw [hT_deg_out q hqb]; omega
    have hB_pos : 0 < ((T.filter fun B => q ∈ B).erase t1.1).card := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨t1.2, hqt1⟩)]; omega
    obtain ⟨B, hB⟩ := card_pos.mp hB_pos
    obtain ⟨hBne, hBf⟩ := mem_erase.mp hB; obtain ⟨hBT, hqB⟩ := mem_filter.mp hBf
    let B' : ↑T := ⟨B, hBT⟩
    have hc_hit_ne : c3 B' ≠ cols0 5 := ht1c ▸ hc3 B' t1 (fun h => hBne (Subtype.mk.inj h)) ⟨q, mem_inter.mpr ⟨hqB, hqt1⟩⟩
    have hhit_t1 : ∀ x ∈ t1.1, 1 ≤ ((S (c3 B')).filter fun u => ∃ A ∈ L3, x ∈ A ∧ u ∈ A).card := fun x hxt =>
      card_pos.mpr ⟨q, mem_filter.mpr ⟨mem_biUnion.mpr ⟨B', mem_filter.mpr ⟨mem_univ _, rfl⟩, hqB⟩,
        t1.1, (mem_erase.mp (by rw [← hT]; exact t1.2)).2, hxt, hqt1⟩⟩
    exact close_4_d1_u32_n6 L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6
      (cols0 5) (c3 B') hc_hit_ne w1 w2 w3 w4 hw12 hw13 hw14 hw23 hw24 hw34
      (fun v hv => by rw [hUeq] at hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact (hvv_info i).1)
      (fun v hv => by rw [hUeq] at hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact (hvv_info i).2.1)
      (fun v hv => hrest4 v (hUeq ▸ hv))
      ⟨t1.1, (mem_erase.mp (by rw [← hT]; exact t1.2)).2, hw1m.1, hw2m.1⟩
      ⟨t2.1, (mem_erase.mp (by rw [← hT]; exact t2.2)).2, hw3m.1, hw4m.1⟩
      (fun v hv => by rw [hUeq] at hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact (hvv_info i).2.2.2)
      (by convert hhit_t1 w1 hw1m.1 using 2; ext u; simp only [S, L3, mem_filter])
      (by convert hhit_t1 w2 hw2m.1 using 2; ext u; simp only [S, L3, mem_filter])
  -- Otherwise, extract acc < NALL with hkAt acc = packKey (js 0) ... (js 5) and chkEntry acc = true via hlookup!
  have hge9_of_nz : (js 5).1 ≠ 0 → 9 ≤ (js 0).1 ∧ 9 ≤ (js 1).1 ∧ 9 ≤ (js 2).1 ∧ 9 ≤ (js 3).1 ∧ 9 ≤ (js 4).1 ∧ 9 ≤ (js 5).1 := by
    intro hj5
    have hall_ge9 : ∀ i : Fin 6, 9 ≤ (js i).1 := by
      have hP6 : P2.card = 6 := by
        have hall_some : ∀ i : Fin 6, (vs i).isSome := fun i => by
          cases hvi : vs i with
          | none =>
            have h0 : cs i = 0 := by rw [hcs_eq, hvi]
            have hji0 : (js i).1 = 0 := by
              have := hjs_tbl i; rw [h0] at this
              have hle : (js i).1 ≤ 0 := (tbl2_mono (js i) 0).mp (by rw [this]; decide)
              omega
            have := hjs_anti i 5 (Fin.le_last i); omega
          | some _ => rfl
        have hsum1 := hsum_P2 (fun _ => 1)
        dsimp only at hsum1
        have h1 : ∑ i : Fin 6, (match vs i with | none => 0 | some _ => 1) = 6 := by
          have heq : ∀ i : Fin 6, (match vs i with | none => 0 | some _ => 1) = 1 := fun i => by
            cases hvi : vs i with
            | none => have := hall_some i; rw [hvi] at this; simp at this
            | some _ => rfl
          simp_rw [heq, sum_const, card_univ, Fintype.card_fin]; decide
        rw [h1, sum_const, smul_eq_mul, mul_one] at hsum1; exact hsum1.symm
      intro i
      cases hvi : vs i with
      | none =>
        have h0 : cs i = 0 := by rw [hcs_eq, hvi]
        have hji0 : (js i).1 = 0 := by
          have := hjs_tbl i; rw [h0] at this
          have hle : (js i).1 ≤ 0 := (tbl2_mono (js i) 0).mp (by rw [this]; decide)
          omega
        have := hjs_anti i 5 (Fin.le_last i); omega
      | some v =>
        have hd2 := hP2_all2_of_card6 hP6 v (hvs_mem i v hvi)
        have hc := hcs_ok i; rw [hvi] at hc
        have hdiv := hc.2.1
        exact (tbl2_d2_ge9 (js i)).mp (by rw [hjs_tbl i]; omega)
    exact ⟨hall_ge9 0, hall_ge9 1, hall_ge9 2, hall_ge9 3, hall_ge9 4, hall_ge9 5⟩
  have hj4_lt24_of : (js 5).1 ≠ 0 → 24 ≤ (js 0).1 → (js 4).1 < 24 := by
    intro _ _
    by_contra hge
    have h5 : ∀ i : Fin 5, isInb2 (cs ⟨i.1, by omega⟩) = true := fun i => by
      rw [← hjs_tbl ⟨i.1, by omega⟩, tbl2_inb_iff]
      right; have := hjs_anti ⟨i.1, by omega⟩ 4 (by show i.1 ≤ 4; omega); omega
    have h0 : isInb2 (cs 0) = true := h5 0
    have h1 : isInb2 (cs 1) = true := h5 1
    have h2 : isInb2 (cs 2) = true := h5 2
    have h3 : isInb2 (cs 3) = true := h5 3
    have h4 : isInb2 (cs 4) = true := h5 4
    simp only [h0, h1, h2, h3, h4, ↓reduceIte] at hninb_le4; omega
  obtain ⟨acc, hacc_lt, hacc_key, hent⟩ := hlookup (js 0) (js 1) (js 2) (js 3) (js 4) (js 5)
    (hjs_anti 0 1 (by decide)) (hjs_anti 1 2 (by decide)) (hjs_anti 2 3 (by decide))
    (hjs_anti 3 4 (by decide)) (hjs_anti 4 5 (by decide))
    hrw_mono
    (by rw [hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5]; omega)
    (by rw [hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5]; exact htot_le12)
    (by rw [hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5]; exact hn0_le1)
    (by rw [hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5]; exact hninb_le4)
    (by rw [hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5]; exact hokL12)
    (by rw [hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5]; exact hs2)
    hge9_of_nz hj4_lt24_of
  unfold chkEntry at hent
  simp only [forceB_eq, hacc_key] at hent
  -- Unpack j0..j5 from packKey:
  have hpk0 : packKey (js 0).1 (js 1).1 (js 2).1 (js 3).1 (js 4).1 (js 5).1 / 33554432 % 32 = (js 0).1 := by
    dsimp only [packKey]; have := (js 0).2; have := (js 1).2; have := (js 2).2; have := (js 3).2; have := (js 4).2; have := (js 5).2; omega
  have hpk1 : packKey (js 0).1 (js 1).1 (js 2).1 (js 3).1 (js 4).1 (js 5).1 / 1048576 % 32 = (js 1).1 := by
    dsimp only [packKey]; have := (js 0).2; have := (js 1).2; have := (js 2).2; have := (js 3).2; have := (js 4).2; have := (js 5).2; omega
  have hpk2 : packKey (js 0).1 (js 1).1 (js 2).1 (js 3).1 (js 4).1 (js 5).1 / 32768 % 32 = (js 2).1 := by
    dsimp only [packKey]; have := (js 0).2; have := (js 1).2; have := (js 2).2; have := (js 3).2; have := (js 4).2; have := (js 5).2; omega
  have hpk3 : packKey (js 0).1 (js 1).1 (js 2).1 (js 3).1 (js 4).1 (js 5).1 / 1024 % 32 = (js 3).1 := by
    dsimp only [packKey]; have := (js 0).2; have := (js 1).2; have := (js 2).2; have := (js 3).2; have := (js 4).2; have := (js 5).2; omega
  have hpk4 : packKey (js 0).1 (js 1).1 (js 2).1 (js 3).1 (js 4).1 (js 5).1 / 32 % 32 = (js 4).1 := by
    dsimp only [packKey]; have := (js 0).2; have := (js 1).2; have := (js 2).2; have := (js 3).2; have := (js 4).2; have := (js 5).2; omega
  have hpk5 : packKey (js 0).1 (js 1).1 (js 2).1 (js 3).1 (js 4).1 (js 5).1 % 32 = (js 5).1 := by
    dsimp only [packKey]; have := (js 0).2; have := (js 1).2; have := (js 2).2; have := (js 3).2; have := (js 4).2; have := (js 5).2; omega
  rw [hpk0, hpk1, hpk2, hpk3, hpk4, hpk5,
      hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4, hjs_tbl 5] at hent
  -- Helper: getAt6 on Fin 6!
  have hgetAt6 : ∀ i : Fin 6, getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i.1 = cs i := fun i => by
    fin_cases i <;> rfl
  -- Helper: permute slots of vs by an Equiv σ : Fin 6 ≃ Fin 6 that preserves cs!
  have hclose_perm : ∀ (σ : Fin 6 ≃ Fin 6) (bon : Fin 6 → ℕ) (w : ℕ),
      (∀ i : Fin 6, cs (σ i) = cs i) →
      (∀ i : Fin 6, bon i < 64) →
      (∀ i : Fin 6, ∀ v : Fin 13, vs (σ i) = some v → ∀ j : Fin 6, (bon i).testBit j.1 = true →
        v ∉ b₁ ∧ 1 ≤ ((S (cols0 j)).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card) →
      chk2Wit (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5)
        (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) (bon 5) w = true →
      False := by
    intro σ bon w hσ_cs hbon_lt hbon_ok hw
    refine chk2Wit_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 hmeet
      cols0 hcols0_inj (fun i => vs (σ i))
      (fun i j x hi hj => σ.injective (hvs_inj (σ i) (σ j) x hi hj))
      (fun v hv => by obtain ⟨i, hi⟩ := hvs_cov v hv; exact ⟨σ.symm i, by rw [Equiv.apply_symm_apply]; exact hi⟩)
      cs bon
      (fun i => by have h := hcs_ok (σ i); rw [hσ_cs i] at h; exact h)
      hbon_lt
      (fun i v hvi j hbit => by
        obtain ⟨h1, h2⟩ := hbon_ok i v hvi j hbit
        refine ⟨h1, ?_⟩
        convert h2 using 2; ext u; simp only [S, L3, mem_filter])
      w hw
  -- Helper: hasGH_sound!
  have hGH_sound : ∀ i : Fin 6, hasGH (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i.1 = true →
      ∃ v : Fin 13, vs i = some v ∧ v ∉ b₁ ∧
        ∃ col : Fin 6, (cs i % 64).testBit col.1 = false ∧
          1 ≤ ((S (cols0 col)).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card := by
    intro i hgh
    unfold hasGH at hgh; dsimp only at hgh; rw [hgetAt6 i] at hgh
    by_cases hbad : (Nat.ble (cs i) 128 || isInb2 (cs i)) = true
    · rw [if_pos hbad] at hgh; simp at hgh
    · rw [if_neg hbad] at hgh
      simp only [Bool.or_eq_true, Nat.ble_eq, not_or] at hbad
      have hgt128 : 128 < cs i := by omega
      have hnotInb : isInb2 (cs i) = false := Bool.eq_false_iff.mpr hbad.2
      by_cases hd1_if : Nat.beq (cs i / 128) 2 = true
      · rw [if_pos hd1_if] at hgh
        cases hvi : vs i with
        | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; omega
        | some v =>
          have hok := hcs_ok i; rw [hvi] at hok
          have hvb : v ∉ b₁ := fun hb => by have := (hinb_iff i).mpr ⟨v, hvi, hb⟩; rw [hnotInb] at this; simp at this
          have hdv1 : d3 v = 1 := by have h2 := Nat.eq_of_beq_eq_true hd1_if; have := hok.2.1; omega
          have hT1 : (T.filter fun B => v ∈ B).card = 1 := by rw [hT_deg_out v hvb, hdv1]
          obtain ⟨B0, hB0⟩ := card_eq_one.mp hT1
          have hB0m : B0 ∈ T ∧ v ∈ B0 := mem_filter.mp (hB0 ▸ mem_singleton_self B0)
          let t0 : ↑T := ⟨B0, hB0m.1⟩
          obtain ⟨c_v, hcv_eq⟩ := hcols0_surj (c3 t0)
          have hv_Scv : v ∈ S (cols0 c_v) := mem_biUnion.mpr ⟨t0, mem_filter.mpr ⟨mem_univ _, hcv_eq.symm⟩, hB0m.2⟩
          have hcsi_eq : cs i = 256 + 2 ^ c_v.1 := by
            have hcv : cs i = code2 v := by rw [hcs_eq, hvi]
            have hu_eq : u2 v = 2 ^ c_v.1 := by
              have honly : ∀ j : Fin 6, v ∈ S (cols0 j) ↔ j = c_v := fun j => by
                constructor
                · intro hj
                  have hcol1 : (univ.filter fun c : Fin 6 => v ∈ S c).card = 1 := by rw [hcol_card_eq v, hT1]
                  by_contra hne
                  have hsub : ({cols0 j, cols0 c_v} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => v ∈ S c := fun c hc => by
                    simp only [mem_insert, mem_singleton] at hc
                    rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
                  have := card_le_card hsub; rw [card_pair (hcols0_inj.ne hne)] at this; omega
                · rintro rfl; exact hv_Scv
              dsimp only [u2]; simp_rw [honly]; simp
            rw [hcv]; dsimp only [code2]; rw [hdv1, if_neg hvb, hu_eq]
          rcases hit_exists_of_d3_1 L T hlin b₁ hb₁L hb₁4 hb3 hT c3 hc3 hno_iso v hvb hdv1 t0 hB0m.2 with
            ⟨c, hc_ne, hhit⟩ | ⟨y, hyt, hyv, hyb, hyd1, x, hxt, hxb, hxd2⟩
          · obtain ⟨col, rfl⟩ := hcols0_surj c
            have hcol_ne : col ≠ c_v := fun h => hc_ne (h ▸ hcv_eq)
            refine ⟨v, rfl, hvb, col, ?_, by convert hhit using 2; ext u; simp only [S, L3, mem_filter]⟩
            rw [hcsi_eq]
            have hmod : (256 + 2 ^ c_v.1) % 64 = 2 ^ c_v.1 := by
              have hlt : 2 ^ c_v.1 < 64 := Nat.pow_lt_pow_right (by omega) c_v.2
              omega
            rw [hmod, Nat.testBit_two_pow]; exact decide_eq_false (fun h => hcol_ne (Fin.ext h).symm)
          · exfalso
            change d3 y = 1 at hyd1
            change d3 x = 2 at hxd2
            obtain ⟨iy, hiy⟩ := hvs_cov y (by omega)
            obtain ⟨ix, hix⟩ := hvs_cov x (by omega)
            have hiy_ne : iy ≠ i := fun h => hyv (Option.some.inj (hiy.symm.trans (h ▸ hvi)))
            have hcs_iy : cs iy = cs i := by
              have hcvy : cs iy = code2 y := by rw [hcs_eq, hiy]
              have hyS : y ∈ S (cols0 c_v) := mem_biUnion.mpr ⟨t0, mem_filter.mpr ⟨mem_univ _, hcv_eq.symm⟩, hyt⟩
              have hy_only : ∀ j : Fin 6, y ∈ S (cols0 j) ↔ j = c_v := fun j => by
                constructor
                · intro hj
                  have hcol1 : (univ.filter fun c : Fin 6 => y ∈ S c).card = 1 := by
                    rw [hcol_card_eq y, hT_deg_out y hyb, hyd1]
                  by_contra hne
                  have hsub : ({cols0 j, cols0 c_v} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => y ∈ S c := fun c hc => by
                    simp only [mem_insert, mem_singleton] at hc
                    rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
                  have := card_le_card hsub; rw [card_pair (hcols0_inj.ne hne)] at this; omega
                · rintro rfl; exact hyS
              have huy : u2 y = 2 ^ c_v.1 := by dsimp only [u2]; simp_rw [hy_only]; simp
              rw [hcvy]; dsimp only [code2]; rw [hyd1, if_neg hyb, huy, hcsi_eq]
            have hcs_ix : cs ix = 448 + cs i % 64 := by
              have hcvx : cs ix = code2 x := by rw [hcs_eq, hix]
              have hxS : x ∈ S (cols0 c_v) := mem_biUnion.mpr ⟨t0, mem_filter.mpr ⟨mem_univ _, hcv_eq.symm⟩, hxt⟩
              have hx_only : ∀ j : Fin 6, x ∈ S (cols0 j) ↔ j = c_v := fun j => by
                constructor
                · intro hj
                  have hcol1 : (univ.filter fun c : Fin 6 => x ∈ S c).card = 1 := by
                    rw [hcol_card_eq x, hT_deg_in x hxb, hxd2]
                  by_contra hne
                  have hsub : ({cols0 j, cols0 c_v} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => x ∈ S c := fun c hc => by
                    simp only [mem_insert, mem_singleton] at hc
                    rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
                  have := card_le_card hsub; rw [card_pair (hcols0_inj.ne hne)] at this; omega
                · rintro rfl; exact hxS
              have hux : u2 x = 2 ^ c_v.1 := by dsimp only [u2]; simp_rw [hx_only]; simp
              have hmod : cs i % 64 = 2 ^ c_v.1 := by
                rw [hcsi_eq]; have hlt : 2 ^ c_v.1 < 64 := Nat.pow_lt_pow_right (by omega) c_v.2; omega
              rw [hcvx]; dsimp only [code2]; rw [hxd2, if_pos hxb, hux, hmod]
            have hcnt_ci : 2 ≤ cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (cs i) := by
              have h1 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (cs i) =
                  (univ.filter fun k : Fin 6 => cs k = cs i).card := by rw [card_filter, Fin.sum_univ_six]; rfl
              rw [h1]
              have hsub : ({i, iy} : Finset (Fin 6)) ⊆ univ.filter fun k : Fin 6 => cs k = cs i := fun k hk => by
                simp only [mem_insert, mem_singleton] at hk
                rcases hk with rfl | rfl; exact mem_filter.mpr ⟨mem_univ _, rfl⟩; exact mem_filter.mpr ⟨mem_univ _, hcs_iy⟩
              exact (by rw [card_pair hiy_ne.symm] : 2 ≤ ({i, iy} : Finset (Fin 6)).card).trans (card_le_card hsub)
            have hcnt_x : 1 ≤ cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (448 + cs i % 64) := by
              have h1 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (448 + cs i % 64) =
                  (univ.filter fun k : Fin 6 => cs k = 448 + cs i % 64).card := by rw [card_filter, Fin.sum_univ_six]; rfl
              rw [h1]; exact card_pos.mpr ⟨ix, mem_filter.mpr ⟨mem_univ _, hcs_ix⟩⟩
            have hble1 : Nat.ble 2 (cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (cs i)) = true := Nat.ble_eq.mpr hcnt_ci
            have hble2 : Nat.ble 1 (cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (448 + cs i % 64)) = true := Nat.ble_eq.mpr hcnt_x
            rw [hble1, hble2] at hgh; simp at hgh
      · rw [if_neg hd1_if] at hgh
        cases hvi : vs i with
        | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; omega
        | some v =>
          have hok := hcs_ok i; rw [hvi] at hok
          have hvb : v ∉ b₁ := fun hb => by have := (hinb_iff i).mpr ⟨v, hvi, hb⟩; rw [hnotInb] at this; simp at this
          have hne2 : cs i / 128 ≠ 2 := fun h => hd1_if (Nat.beq_eq.mpr h)
          have hdv_ne0 : d3 v ≠ 0 := fun h0 => by
            have hpop := hu2_pop v; rw [hT_deg_out v hvb, h0] at hpop
            have hcard0 : (univ.filter fun j : Fin 6 => (u2 v).testBit j.1).card = 0 := by
              rw [← pop6_eq_card6 ⟨u2 v, hu2_lt v⟩]; exact hpop
            rw [card_eq_zero] at hcard0
            have hu0 : u2 v = 0 := sum_eq_zero fun j _ => if_neg fun h => by
              have : j ∈ univ.filter (fun j : Fin 6 => (u2 v).testBit j.1) :=
                mem_filter.mpr ⟨mem_univ _, by rw [hu2_bit v j, decide_eq_true h]⟩
              rw [hcard0] at this; exact notMem_empty _ this
            have hcv : cs i = code2 v := by rw [hcs_eq, hvi]
            rw [hcv] at hgt128; dsimp only [code2] at hgt128; rw [h0, if_neg hvb, hu0] at hgt128; omega
          have hdv2 : d3 v = 2 := by have := hok.2.1; have := hok.2.2.1; omega
          obtain ⟨col, hcol_lt, hcol_ok⟩ := anyLt_true hgh
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcol_ok
          obtain ⟨hbit_col, hno_dt1⟩ := hcol_ok
          let c1 : Fin 6 := ⟨col, hcol_lt⟩
          have hv_Sc1 : v ∈ S (cols0 c1) := (hbit_iff i v hvi c1).mp hbit_col
          obtain ⟨t1, ht1f, hvt1⟩ := mem_biUnion.mp hv_Sc1
          have ht1c : c3 t1 = cols0 c1 := (mem_filter.mp ht1f).2
          have hT2 : (T.filter fun B => v ∈ B).card = 2 := by rw [hT_deg_out v hvb, hdv2]
          have hpos2 : 0 < ((T.filter fun B => v ∈ B).erase t1.1).card := by
            rw [card_erase_of_mem (mem_filter.mpr ⟨t1.2, hvt1⟩), hT2]; decide
          obtain ⟨B2, hB2⟩ := card_pos.mp hpos2
          obtain ⟨hB2ne, hB2f⟩ := mem_erase.mp hB2; obtain ⟨hB2T, hvB2⟩ := mem_filter.mp hB2f
          let t2 : ↑T := ⟨B2, hB2T⟩
          have ht12ne : t1 ≠ t2 := fun h => hB2ne (Subtype.mk.inj h).symm
          have hno_dt1_t1 : ∀ w ∈ t1.1, 2 ≤ (T.filter fun B => w ∈ B).card := by
            intro w hwt1
            have hw_ge1 : 1 ≤ (T.filter fun B => w ∈ B).card := card_pos.mpr ⟨t1.1, mem_filter.mpr ⟨t1.2, hwt1⟩⟩
            by_contra hlt2
            have hwT1 : (T.filter fun B => w ∈ B).card = 1 := by omega
            have hwS : w ∈ S (cols0 c1) := mem_biUnion.mpr ⟨t1, ht1f, hwt1⟩
            have hw_only : ∀ j : Fin 6, w ∈ S (cols0 j) ↔ j = c1 := fun j => by
              constructor
              · intro hj
                have hcol1 : (univ.filter fun c : Fin 6 => w ∈ S c).card = 1 := by rw [hcol_card_eq w, hwT1]
                by_contra hne
                have hsub : ({cols0 j, cols0 c1} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => w ∈ S c := fun c hc => by
                  simp only [mem_insert, mem_singleton] at hc
                  rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
                have := card_le_card hsub; rw [card_pair (hcols0_inj.ne hne)] at this; omega
              · rintro rfl; exact hwS
            have huw : u2 w = 2 ^ col := by dsimp only [u2]; simp_rw [hw_only]; simp [c1]
            have hdt0 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (256 + 2 ^ col) + cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (448 + 2 ^ col) = 0 := by by_contra hne; have : hasDT1InCol (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) col = true := Nat.ble_eq.mpr (by omega); rw [this] at hno_dt1; simp at hno_dt1
            by_cases hwb : w ∈ b₁
            · have hwd2 : d3 w = 2 := by have := hT_deg_in w hwb; have := hd3_pos_in w hwb; omega
              obtain ⟨iw, hiw⟩ := hvs_cov w (by omega)
              have hcw : cs iw = 448 + 2 ^ col := by
                have h1 : cs iw = code2 w := by rw [hcs_eq, hiw]
                rw [h1]; dsimp only [code2]; rw [hwd2, if_pos hwb, huw]
              have hge1 : 1 ≤ cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (448 + 2 ^ col) := by
                have h1 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (448 + 2 ^ col) =
                    (univ.filter fun k : Fin 6 => cs k = 448 + 2 ^ col).card := by rw [card_filter, Fin.sum_univ_six]; rfl
                rw [h1]; exact card_pos.mpr ⟨iw, mem_filter.mpr ⟨mem_univ _, hcw⟩⟩
              omega
            · have hwd1 : d3 w = 1 := by have := hT_deg_out w hwb; omega
              obtain ⟨iw, hiw⟩ := hvs_cov w (by omega)
              have hcw : cs iw = 256 + 2 ^ col := by
                have h1 : cs iw = code2 w := by rw [hcs_eq, hiw]
                rw [h1]; dsimp only [code2]; rw [hwd1, if_neg hwb, huw]
              have hge1 : 1 ≤ cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (256 + 2 ^ col) := by
                have h1 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) (256 + 2 ^ col) =
                    (univ.filter fun k : Fin 6 => cs k = 256 + 2 ^ col).card := by rw [card_filter, Fin.sum_univ_six]; rfl
                rw [h1]; exact card_pos.mpr ⟨iw, mem_filter.mpr ⟨mem_univ _, hcw⟩⟩
              omega
          obtain ⟨c, hc_t1, hc_t2, hhit⟩ := hit_exists_of_d3_2 L T hlin b₁ hb3 hT c3 hc3 hcol2 v t1 t2 hvt1 hvB2 ht12ne hno_dt1_t1
          obtain ⟨col', rfl⟩ := hcols0_surj c
          have hv_notc : v ∉ S (cols0 col') := fun hvc => by
            have hcol2' : (univ.filter fun c' : Fin 6 => v ∈ S c').card = 2 := by rw [hcol_card_eq v, hT2]
            have hc12 : c3 t1 ≠ c3 t2 := hc3 t1 t2 ht12ne ⟨v, mem_inter.mpr ⟨hvt1, hvB2⟩⟩
            have hsub : ({cols0 col', c3 t1, c3 t2} : Finset (Fin 6)) ⊆ univ.filter fun c' : Fin 6 => v ∈ S c' := fun c' hc' => by
              simp only [mem_insert, mem_singleton] at hc'
              rcases hc' with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, hvc⟩
              · exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨t1, mem_filter.mpr ⟨mem_univ _, rfl⟩, hvt1⟩⟩
              · exact mem_filter.mpr ⟨mem_univ _, mem_biUnion.mpr ⟨t2, mem_filter.mpr ⟨mem_univ _, rfl⟩, hvB2⟩⟩
            have := card_le_card hsub; rw [card_insert_of_notMem (by simp [hc_t1, hc_t2]), card_pair hc12] at this; omega
          refine ⟨v, rfl, hvb, col', ?_, by convert hhit using 2; ext u; simp only [S, L3, mem_filter]⟩
          exact Bool.eq_false_iff.mpr fun hb => hv_notc ((hbit_iff i v hvi col').mp hb)
  -- Helper: two-element permutation mapping (k1, k2) -> (i0, i1) fixing all slots with different cs!
  have hex_pair_swap : ∀ (k1 k2 i0 i1 : Fin 6), k1 ≠ k2 → i0 ≠ i1 →
      cs k1 = cs i0 → cs k2 = cs i1 → cs i0 = cs i1 →
      ∃ σ : Fin 6 ≃ Fin 6, σ i0 = k1 ∧ σ i1 = k2 ∧ ∀ i : Fin 6, cs (σ i) = cs i := by
    intro k1 k2 i0 i1 hk12 hi01 hk1i hk2i hi01_cs
    let τ1 : Fin 6 ≃ Fin 6 := Equiv.swap i0 k1
    let k2' : Fin 6 := τ1.symm k2
    let τ2 : Fin 6 ≃ Fin 6 := Equiv.swap i1 k2'
    let σ : Fin 6 ≃ Fin 6 := τ2.trans τ1
    have hτ1_cs : ∀ i : Fin 6, cs (τ1 i) = cs i := fun i => by
      dsimp only [τ1]
      by_cases h1 : i = i0; · subst h1; rw [Equiv.swap_apply_left]; exact hk1i
      · by_cases h2 : i = k1; · subst h2; rw [Equiv.swap_apply_right]; exact hk1i.symm
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hk2'_ne_i0 : k2' ≠ i0 := fun h => hk12 (by
      have := congrArg τ1 h; dsimp only [k2'] at this; rw [Equiv.apply_symm_apply] at this
      dsimp only [τ1] at this; rw [Equiv.swap_apply_left] at this; exact this.symm)
    have hcs_k2' : cs k2' = cs i1 := by
      have h1 := hτ1_cs k2'; dsimp only [k2'] at h1; rw [Equiv.apply_symm_apply] at h1; rw [← h1, hk2i]
    have hτ2_cs : ∀ i : Fin 6, cs (τ2 i) = cs i := fun i => by
      dsimp only [τ2]
      by_cases h1 : i = i1; · subst h1; rw [Equiv.swap_apply_left]; exact hcs_k2'
      · by_cases h2 : i = k2'; · subst h2; rw [Equiv.swap_apply_right]; exact hcs_k2'.symm
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    refine ⟨σ, ?_, ?_, fun i => by dsimp only [σ, Equiv.trans_apply]; rw [hτ1_cs, hτ2_cs]⟩
    · dsimp only [σ, Equiv.trans_apply, τ2]
      rw [Equiv.swap_apply_of_ne_of_ne hi01 hk2'_ne_i0.symm]
      dsimp only [τ1]; exact Equiv.swap_apply_left i0 k1
    · dsimp only [σ, Equiv.trans_apply, τ2]
      rw [Equiv.swap_apply_left]; dsimp only [k2']; exact Equiv.apply_symm_apply τ1 k2
  -- Now dispatch the 6 btypes in hent!
  let md := hmAt acc
  let btype := md % 8
  let i0n := md / 8 % 8
  let i1n := md / 64 % 8
  let off := md / 512
  change (if btype = 0 then _ else if btype = 1 then _ else if btype = 2 then _
    else if btype = 3 then _ else if btype = 4 then _ else if btype = 5 then _ else false) = true at hent
  split_ifs at hent with hb0 hb1 hb2 hb3_ hb4 hb5
  · -- btype = 0: zero bonus!
    exact hclose_perm (Equiv.refl _) (fun _ => 0) (hwAt off) (fun _ => rfl)
      (fun _ => by decide) (fun _ _ _ _ h => by simp at h) hent
  · -- btype = 1: 3 ≤ cnt2Eq 288, hit_of_3_d1_same_col!
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hent
    obtain ⟨⟨hcnt3, hgeti0⟩, hall5⟩ := hent
    have hi0_lt6 : i0n < 6 := by
      by_contra hge
      have hcs5 : cs 5 = 288 := by
        dsimp only [getAt6] at hgeti0
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hgeti0
        exact hgeti0
      -- Actually i0n ≥ 6 is impossible if we know all 6 slots are ≤ 288 -> cs 5 = 288 -> 6 × 3 = 18 > 12!
      have hge5 : ∀ k : Fin 6, 288 ≤ cs k := fun k => by
        have hle : cs 5 ≤ cs k := heV_anti k 5 (Fin.le_last k); omega
      have htot_ge : 13 ≤ ∑ k : Fin 6, cost2 (cs k) := by
        have hcost_ge : ∀ k : Fin 6, 2 ≤ cost2 (cs k) := fun k => by
          have hk := hge5 k
          cases hvk : vs k with
          | none => have h0 := hcs_eq k; rw [hvk] at h0; dsimp only at h0; omega
          | some v => have hc := hcs_ok k; rw [hvk] at hc; have := hc.2.2.1; rw [hcost_i k, hvk]; change 2 ≤ 4 - d3 v; omega
        have hc5 : cost2 (cs 5) = 3 := by rw [hcs5]; decide
        have hsum : ∑ k : Fin 6, cost2 (cs k) = cost2 (cs 5) + ∑ k ∈ univ.erase 5, cost2 (cs k) :=
          (add_sum_erase univ (fun k => cost2 (cs k)) (mem_univ 5)).symm
        have hrest : 10 ≤ ∑ k ∈ univ.erase 5, cost2 (cs k) := by
          calc 10 = ∑ _k ∈ univ.erase (5 : Fin 6), 2 := by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
            _ ≤ ∑ k ∈ univ.erase 5, cost2 (cs k) := sum_le_sum fun k _ => hcost_ge k
        omega
      rw [Fin.sum_univ_six] at htot_ge; omega
    let i0 : Fin 6 := ⟨i0n, hi0_lt6⟩
    have hcsi0 : cs i0 = 288 := by rw [← hgetAt6 i0]; exact hgeti0
    let idx288 : Finset (Fin 6) := univ.filter fun k : Fin 6 => cs k = 288
    have hidx_card : 3 ≤ idx288.card := by rw [card_filter, Fin.sum_univ_six]; exact hcnt3
    let U : Finset (Fin 13) := idx288.image fun k => (vs k).getD 0
    have h288_some : ∀ k ∈ idx288, ∃ v : Fin 13, vs k = some v ∧ v ∉ b₁ ∧ d3 v = 1 ∧ v ∈ S (cols0 5) := fun k hk => by
      have h288 : cs k = 288 := (mem_filter.mp hk).2
      cases hvk : vs k with
      | none => have h0 := hcs_eq k; rw [hvk] at h0; dsimp only at h0; omega
      | some v =>
        have hc := hcs_ok k; rw [hvk, h288] at hc
        have hnb : v ∉ b₁ := fun hb => by have := hc.2.2.2.1.mpr hb; omega
        have hd1 : d3 v = 1 := by have := hc.2.1; omega
        exact ⟨v, rfl, hnb, hd1, (hbit_iff k v hvk 5).mp (by rw [h288]; decide)⟩
    have hU_card : U.card = idx288.card := by
      refine card_image_of_injOn fun a ha b hb hab => ?_
      obtain ⟨va, hva, _⟩ := h288_some a ha; obtain ⟨vb, hvb, _⟩ := h288_some b hb
      rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
      exact hvs_inj a b va hva hvb
    have hU_sum : 9 ≤ ∑ v ∈ U, (4 - d3 v) := by
      calc 9 ≤ 3 * U.card := by omega
        _ = ∑ _v ∈ U, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ v ∈ U, (4 - d3 v) := sum_congr rfl fun v hv => by
            obtain ⟨k, hk, rfl⟩ := mem_image.mp hv
            obtain ⟨w, hwk, _, hd1, _⟩ := h288_some k hk; rw [hwk]; simp only [Option.getD_some]; omega
    have huniq_b : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ → d3 x = 2 → d3 y = 2 → x = y := by
      intro x y hxb hyb hxd hyd
      by_contra hne
      have hxU : x ∉ U := fun h => by
        obtain ⟨k, hk, heq⟩ := mem_image.mp h
        obtain ⟨w, hwk, hwnb, _, _⟩ := h288_some k hk
        rw [hwk] at heq; simp only [Option.getD_some] at heq; exact hwnb (heq ▸ hxb)
      have hyU : y ∉ U := fun h => by
        obtain ⟨k, hk, heq⟩ := mem_image.mp h
        obtain ⟨w, hwk, hwnb, _, _⟩ := h288_some k hk
        rw [hwk] at heq; simp only [Option.getD_some] at heq; exact hwnb (heq ▸ hyb)
      have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (insert x (insert y U)))
      rw [sum_insert (by simp [hne, hxU]), sum_insert hyU] at hle; omega
    obtain ⟨vh, hvhU, ch, hch_ne, hhit_h⟩ := hit_of_3_d1_same_col L T hlin b₁ hb₁L hb₁4 hb3 hT c3 hc3 hcol2 hno_iso
      huniq_b (cols0 5) U (by omega)
      (fun v hv => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, _, _, hS5⟩ := h288_some k hk; rw [hwk]; exact hS5)
      (fun v hv => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, hnb, _, _⟩ := h288_some k hk; rw [hwk]; exact hnb)
      (fun v hv => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, _, hd1, _⟩ := h288_some k hk; rw [hwk]; exact hd1)
    obtain ⟨kh, hkh_idx, hvh_eq⟩ := mem_image.mp hvhU
    obtain ⟨wh, hwh_vs, hwh_nb, _, _⟩ := h288_some kh hkh_idx
    rw [hwh_vs] at hvh_eq; simp only [Option.getD_some] at hvh_eq; subst hvh_eq
    obtain ⟨col, rfl⟩ := hcols0_surj ch
    have hcol5 : col.1 < 5 := by have hne : col ≠ 5 := fun h => hch_ne (congrArg cols0 h); omega
    have hw_ok := allLt_true hall5 col.1 hcol5
    let σ : Fin 6 ≃ Fin 6 := Equiv.swap i0 kh
    have hσ_cs : ∀ i : Fin 6, cs (σ i) = cs i := fun i => by
      dsimp only [σ]
      have hcskh : cs kh = 288 := (mem_filter.mp hkh_idx).2
      by_cases h1 : i = i0; · subst h1; rw [Equiv.swap_apply_left]; omega
      · by_cases h2 : i = kh; · subst h2; rw [Equiv.swap_apply_right]; omega
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    let bon : Fin 6 → ℕ := fun k => setAt6 i0n (2 ^ col.1) k.1
    exact hclose_perm σ bon (hwAt (off + col.1)) hσ_cs
      (fun k => by
        dsimp only [bon, setAt6]; split_ifs
        · exact Nat.pow_lt_pow_right (by omega) col.2
        · omega)
      (fun k v hvk j hbit => by
        dsimp only [bon, setAt6] at hbit; split_ifs at hbit with hki
        · have hk_eq : k = i0 := Fin.ext hki
          subst hk_eq
          have hv_eq : v = wh := by
            dsimp only [σ] at hvk; rw [Equiv.swap_apply_left] at hvk
            exact Option.some.inj (hvk.symm.trans hwh_vs)
          subst hv_eq
          have hj_eq : col = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj_eq
          refine ⟨hwh_nb, ?_⟩
          convert hhit_h using 2; ext u; simp only [S, L3, mem_filter]
        · simp at hbit)
      hw_ok
  · -- btype = 2: 3 ≤ cnt2Eq 288, tot = 12, hit_2x2_of_3_d1_tot12!
    simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Nat.blt_eq] at hent
    obtain ⟨⟨⟨⟨⟨hcnt3, htot12⟩, hi01⟩, hgeti0⟩, hgeti1⟩, hall_cb⟩ := hent
    change i0n < i1n at hi01
    have hi1_lt6 : i1n < 6 := by
      by_contra hge
      have hcs5 : cs 5 = 288 := by
        dsimp only [getAt6] at hgeti1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hgeti1
        exact hgeti1
      have hge5 : ∀ k : Fin 6, 288 ≤ cs k := fun k => by
        have hle : cs 5 ≤ cs k := heV_anti k 5 (Fin.le_last k); omega
      have hcost_ge : ∀ k : Fin 6, 2 ≤ cost2 (cs k) := fun k => by
        have hk := hge5 k
        cases hvk : vs k with
        | none => have h0 := hcs_eq k; rw [hvk] at h0; dsimp only at h0; omega
        | some v => have hc := hcs_ok k; rw [hvk] at hc; have := hc.2.2.1; rw [hcost_i k, hvk]; change 2 ≤ 4 - d3 v; omega
      have hc5 : cost2 (cs 5) = 3 := by rw [hcs5]; decide
      have hsum : ∑ k : Fin 6, cost2 (cs k) = cost2 (cs 5) + ∑ k ∈ univ.erase 5, cost2 (cs k) :=
        (add_sum_erase univ (fun k => cost2 (cs k)) (mem_univ 5)).symm
      have hrest : 10 ≤ ∑ k ∈ univ.erase 5, cost2 (cs k) := by
        calc 10 = ∑ _k ∈ univ.erase (5 : Fin 6), 2 := by rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul]
          _ ≤ ∑ k ∈ univ.erase 5, cost2 (cs k) := sum_le_sum fun k _ => hcost_ge k
      rw [Fin.sum_univ_six] at hsum; omega
    let i0 : Fin 6 := ⟨i0n, by omega⟩
    let i1 : Fin 6 := ⟨i1n, hi1_lt6⟩
    have hi01_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hcsi0 : cs i0 = 288 := by rw [← hgetAt6 i0]; exact hgeti0
    have hcsi1 : cs i1 = 288 := by rw [← hgetAt6 i1]; exact hgeti1
    let idx288 : Finset (Fin 6) := univ.filter fun k : Fin 6 => cs k = 288
    have hidx_card_ge3 : 3 ≤ idx288.card := by rw [card_filter, Fin.sum_univ_six]; exact hcnt3
    -- Show idx288.card = 3 (if ≥ 4, since tot = 12 and each 288 has cost 3, we would be in Special #2!)
    have hidx_card : idx288.card = 3 := by
      by_contra hne3
      have hge4 : 4 ≤ idx288.card := by omega
      have hsum_idx : 3 * idx288.card = ∑ k ∈ idx288, cost2 (cs k) := by
        calc 3 * idx288.card = ∑ _k ∈ idx288, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = ∑ k ∈ idx288, cost2 (cs k) := sum_congr rfl fun k hk => by rw [(mem_filter.mp hk).2]; decide
      have hle_tot := sum_le_sum_of_subset (f := fun k : Fin 6 => cost2 (cs k)) (subset_univ idx288)
      rw [Fin.sum_univ_six] at hle_tot
      have h4 : idx288.card = 4 := by omega
      have hrest0 : ∀ k : Fin 6, k ∉ idx288 → cost2 (cs k) = 0 := by
        have hsp := sum_add_sum_compl idx288 (fun k : Fin 6 => cost2 (cs k))
        rw [Fin.sum_univ_six] at hsp
        have hcomp0 : ∑ k ∈ idx288ᶜ, cost2 (cs k) = 0 := by omega
        intro k hk; exact (sum_eq_zero_iff.mp hcomp0) k (mem_compl.mpr hk)
      have h0_of : ∀ k : Fin 6, k ∉ idx288 → cs k = 0 := fun k hk => by
        have hc0 := hrest0 k hk
        cases hvk : vs k with
        | none => rw [hcs_eq, hvk]
        | some v => have hok := hcs_ok k; rw [hvk] at hok; have := hok.2.2.1; rw [hcost_i k, hvk] at hc0; change 4 - d3 v = 0 at hc0; omega
      -- Since cs is antitone and 2 slots are 0 while 4 slots are 288, cs 4 = 0 and cs 5 = 0!
      have hc45 : cs 4 = 0 ∧ cs 5 = 0 := by
        have hcompl2 : idx288ᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, h4]
        obtain ⟨a, b, hab, hce⟩ := card_eq_two.mp hcompl2
        have ha0 := h0_of a (mem_compl.mp (hce ▸ mem_insert_self a {b}))
        have hb0 := h0_of b (mem_compl.mp (hce ▸ mem_insert_of_mem (mem_singleton_self b)))
        have h40 : cs 4 = 0 := by
          by_contra hne
          have h4m : (4 : Fin 6) ∈ idx288 := by by_contra hm; exact hne (h0_of 4 hm)
          have hge4' : ∀ k : Fin 6, k.1 ≤ 4 → cs k = 288 := fun k hk => by
            have hle : cs 4 ≤ cs k := heV_anti k 4 hk
            rw [(mem_filter.mp h4m).2] at hle
            by_contra hnk; have := h0_of k (by simp [idx288, hnk]); omega
          have ha5 : a = 5 := by by_contra hne'; have := hge4' a (by omega); omega
          have hb5 : b = 5 := by by_contra hne'; have := hge4' b (by omega); omega
          exact hab (ha5.trans hb5.symm)
        have h50 : cs 5 = 0 := by have hle : cs 5 ≤ cs 4 := heV_anti 4 5 (by decide); omega
        exact ⟨h40, h50⟩
      have hcnt4 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 288 = 4 := by
        have h1 : cnt2Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 288 = idx288.card := by
          rw [card_filter, Fin.sum_univ_six]; rfl
        rw [h1, h4]
      exact hs2 ⟨hcnt4, hc45.1, hc45.2⟩
    let U : Finset (Fin 13) := idx288.image fun k => (vs k).getD 0
    have h288_some : ∀ k ∈ idx288, ∃ v : Fin 13, vs k = some v ∧ v ∉ b₁ ∧ d3 v = 1 ∧ v ∈ S (cols0 5) := fun k hk => by
      have h288 : cs k = 288 := (mem_filter.mp hk).2
      cases hvk : vs k with
      | none => have h0 := hcs_eq k; rw [hvk] at h0; dsimp only at h0; omega
      | some v =>
        have hc := hcs_ok k; rw [hvk, h288] at hc
        have hnb : v ∉ b₁ := fun hb => by have := hc.2.2.2.1.mpr hb; omega
        have hd1 : d3 v = 1 := by have := hc.2.1; omega
        exact ⟨v, rfl, hnb, hd1, (hbit_iff k v hvk 5).mp (by rw [h288]; decide)⟩
    have hU3 : U.card = 3 := by
      rw [← hidx_card]
      refine card_image_of_injOn fun a ha b hb hab => ?_
      obtain ⟨va, hva, _⟩ := h288_some a ha; obtain ⟨vb, hvb, _⟩ := h288_some b hb
      rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
      exact hvs_inj a b va hva hvb
    -- Every w ∈ S (cols0 5) \ U has d3 w = 4!
    have hrest4 : ∀ w ∈ S (cols0 5), w ∉ U → d3 w = 4 := by
      intro w hwS hwU
      by_cases hwP : w ∈ P2
      · exfalso
        obtain ⟨kw, hkw⟩ := hvs_cov_P2 w hwP
        have hkw_not : kw ∉ idx288 := fun h => hwU (mem_image.mpr ⟨kw, h, by rw [hkw]; rfl⟩)
        have hsum_idx : ∑ k ∈ idx288, cost2 (cs k) = 9 := by
          have h3 : ∀ k ∈ idx288, cost2 (cs k) = 3 := fun k hk => by rw [(mem_filter.mp hk).2]; decide
          rw [sum_congr rfl h3, sum_const, hidx_card]; decide
        have hsp := sum_add_sum_compl idx288 (fun k : Fin 6 => cost2 (cs k))
        rw [Fin.sum_univ_six, hsum_idx] at hsp
        have hcompl3 : ∑ k ∈ idx288ᶜ, cost2 (cs k) = 3 := by omega
        have hkw_le3 : cost2 (cs kw) ≤ 3 := by
          have := single_le_sum (f := fun k : Fin 6 => cost2 (cs k)) (fun _ _ => Nat.zero_le _) (mem_compl.mpr hkw_not)
          omega
        have hkw_ge2 : 2 ≤ cost2 (cs kw) := by rw [hcost_i kw, hkw]; change 2 ≤ 4 - d3 w; have := (mem_filter.mp hwP).2; omega
        -- Cannot have cost2 (cs kw) = 2 (since the remaining sum on idx288ᶜ.erase kw would be 1, impossible since every nonzero cost2 is ≥ 2!)
        have hkw_eq3 : cost2 (cs kw) = 3 := by
          by_contra hne
          have hkw2 : cost2 (cs kw) = 2 := by omega
          have her1 : ∑ k ∈ idx288ᶜ.erase kw, cost2 (cs k) = 1 := by
            have := add_sum_erase idx288ᶜ (fun k : Fin 6 => cost2 (cs k)) (mem_compl.mpr hkw_not)
            omega
          have hex : ∃ k ∈ idx288ᶜ.erase kw, 0 < cost2 (cs k) := by
            by_contra hall0; push Not at hall0
            have h0 : ∑ k ∈ idx288ᶜ.erase kw, cost2 (cs k) = 0 := sum_eq_zero fun k hk => by have := hall0 k hk; omega
            omega
          obtain ⟨k1, hk1, hk1pos⟩ := hex
          have hk1_ge2 : 2 ≤ cost2 (cs k1) := by
            cases hv1 : vs k1 with
            | none => rw [hcost_i k1, hv1] at hk1pos; change 0 < 0 at hk1pos; omega
            | some v1 => rw [hcost_i k1, hv1]; change 2 ≤ 4 - d3 v1; have := (mem_filter.mp (hvs_mem k1 v1 hv1)).2; omega
          have := single_le_sum (f := fun k : Fin 6 => cost2 (cs k)) (fun _ _ => Nat.zero_le _) hk1
          omega
        -- So d3 w = 1! If w ∈ b₁, then w ∉ S (cols0 5) (since d_T w = 0); if w ∉ b₁, then cs kw = 288 -> kw ∈ idx288!
        have hdw1 : d3 w = 1 := by rw [hcost_i kw, hkw] at hkw_eq3; change 4 - d3 w = 3 at hkw_eq3; have := (mem_filter.mp hwP).2; omega
        by_cases hwb : w ∈ b₁
        · have hcol0 : (univ.filter fun c : Fin 6 => w ∈ S c).card = 0 := by rw [hcol_card_eq w, hT_deg_in w hwb, hdw1]
          have hpos : 1 ≤ (univ.filter fun c : Fin 6 => w ∈ S c).card := card_pos.mpr ⟨cols0 5, mem_filter.mpr ⟨mem_univ _, hwS⟩⟩
          omega
        · have hw_only : ∀ j : Fin 6, w ∈ S (cols0 j) ↔ j = 5 := fun j => by
            constructor
            · intro hj
              have hcol1 : (univ.filter fun c : Fin 6 => w ∈ S c).card = 1 := by rw [hcol_card_eq w, hT_deg_out w hwb, hdw1]
              by_contra hne
              have hsub : ({cols0 j, cols0 5} : Finset (Fin 6)) ⊆ univ.filter fun c : Fin 6 => w ∈ S c := fun c hc => by
                simp only [mem_insert, mem_singleton] at hc
                rcases hc with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
              have := card_le_card hsub; rw [card_pair (hcols0_inj.ne hne)] at this; omega
            · rintro rfl; exact hwS
          have huw : u2 w = 32 := by dsimp only [u2]; simp_rw [hw_only]; simp
          have h288 : cs kw = 288 := by
            have h1 : cs kw = code2 w := by rw [hcs_eq, hkw]
            rw [h1]; dsimp only [code2]; rw [hdw1, if_neg hwb, huw]
          exact hkw_not (mem_filter.mpr ⟨mem_univ _, h288⟩)
      · have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (insert w P2))
        rw [sum_insert hwP, ← htot_eq, htot12] at hle; have h4w : d3 w ≤ 4 := hd4 w; omega
    obtain ⟨u1, hu1U, u2v, hu2U, hu12, c1, c2, hc12, hc1_ne, hc2_ne, hhit2x2⟩ :=
      hit_2x2_of_3_d1_tot12 L T b₁ hb3 hT c3 hc3 hcol2 hno_iso (cols0 5) U hU3
        (fun v hv => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, _, _, hS5⟩ := h288_some k hk; rw [hwk]; exact hS5)
        (fun v hv => by obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, _, hd1, _⟩ := h288_some k hk; rw [hwk]; exact hd1)
        hrest4
    obtain ⟨k1, hk1_idx, hu1_eq⟩ := mem_image.mp hu1U
    obtain ⟨k2, hk2_idx, hu2_eq⟩ := mem_image.mp hu2U
    obtain ⟨w1, hw1_vs, hw1_nb, _, _⟩ := h288_some k1 hk1_idx
    obtain ⟨w2, hw2_vs, hw2_nb, _, _⟩ := h288_some k2 hk2_idx
    rw [hw1_vs] at hu1_eq; simp only [Option.getD_some] at hu1_eq; subst hu1_eq
    rw [hw2_vs] at hu2_eq; simp only [Option.getD_some] at hu2_eq; subst hu2_eq
    have hk12 : k1 ≠ k2 := fun h => hu12 (Option.some.inj (hw1_vs.symm.trans (h ▸ hw2_vs)))
    obtain ⟨col1, rfl⟩ := hcols0_surj c1
    obtain ⟨col2, rfl⟩ := hcols0_surj c2
    have hcol1_5 : col1.1 < 5 := by have : col1 ≠ 5 := fun h => hc1_ne (congrArg cols0 h); omega
    have hcol2_5 : col2.1 < 5 := by have : col2 ≠ 5 := fun h => hc2_ne (congrArg cols0 h); omega
    have hcol12_ne : col1 ≠ col2 := fun h => hc12 (congrArg cols0 h)
    -- Order (ca, cb) with ca < cb < 5:
    have hex_ab : ∃ ca cb : Fin 6, ca.1 < cb.1 ∧ cb.1 < 5 ∧
        ∀ u ∈ ({w1, w2} : Finset (Fin 13)), ∀ j ∈ ({ca, cb} : Finset (Fin 6)),
          1 ≤ ((S (cols0 j)).filter fun w => ∃ B ∈ L3, u ∈ B ∧ w ∈ B).card := by
      by_cases hlt : col1.1 < col2.1
      · refine ⟨col1, col2, hlt, hcol2_5, fun u hu j hj => ?_⟩
        convert hhit2x2 u hu (cols0 j) (by simp only [mem_insert, mem_singleton] at hj ⊢; rcases hj with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl) using 2; ext x; simp only [S, L3, mem_filter]
      · refine ⟨col2, col1, by omega, hcol1_5, fun u hu j hj => ?_⟩
        convert hhit2x2 u hu (cols0 j) (by simp only [mem_insert, mem_singleton] at hj ⊢; rcases hj with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl) using 2; ext x; simp only [S, L3, mem_filter]
    obtain ⟨ca, cb, hcab, hcb5, hhit_ab⟩ := hex_ab
    have hw_ok := allLt_true (allLt_true hall_cb cb.1 hcb5) ca.1 hcab
    obtain ⟨σ, hσ0, hσ1, hσ_cs⟩ := hex_pair_swap k1 k2 i0 i1 hk12 hi01_ne
      ((mem_filter.mp hk1_idx).2.trans hcsi0.symm) ((mem_filter.mp hk2_idx).2.trans hcsi1.symm) (hcsi0.trans hcsi1.symm)
    let bm := 2 ^ ca.1 + 2 ^ cb.1
    let bon : Fin 6 → ℕ := fun k => set2At6 i0n bm i1n bm k.1
    exact hclose_perm σ bon (hwAt (off + 5 * ca.1 + cb.1)) hσ_cs
      (fun k => by
        have hbm_lt : bm < 64 := by
          have h1 : 2 ^ ca.1 < 2 ^ 5 := Nat.pow_lt_pow_right (by omega) (by omega)
          have h2 : 2 ^ cb.1 ≤ 2 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        dsimp only [bon, set2At6]; split_ifs <;> omega)
      (fun k v hvk j hbit => by
        dsimp only [bon, set2At6] at hbit
        by_cases h0 : k.1 = i0n
        · have h1 : k.1 ≠ i1n := by omega
          rw [if_pos h0, if_neg h1, add_zero] at hbit
          have hk : k = i0 := Fin.ext h0; subst hk; rw [hσ0] at hvk
          have hv : v = w1 := Option.some.inj (hvk.symm.trans hw1_vs); rw [hv]
          rw [testBit_two_pow_sum ca cb j hcab] at hbit
          have hj : j ∈ ({ca, cb} : Finset (Fin 6)) := by
            rcases hbit with hja | hjb
            · exact mem_insert.mpr (Or.inl (Fin.ext hja))
            · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext hjb))
          exact ⟨hw1_nb, hhit_ab w1 (mem_insert_self _ _) j hj⟩
        · by_cases h1 : k.1 = i1n
          · rw [if_neg h0, if_pos h1, zero_add] at hbit
            have hk : k = i1 := Fin.ext h1; subst hk; rw [hσ1] at hvk
            have hv : v = w2 := Option.some.inj (hvk.symm.trans hw2_vs); rw [hv]
            rw [testBit_two_pow_sum ca cb j hcab] at hbit
            have hj : j ∈ ({ca, cb} : Finset (Fin 6)) := by
              rcases hbit with hja | hjb
              · exact mem_insert.mpr (Or.inl (Fin.ext hja))
              · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext hjb))
            exact ⟨hw2_nb, hhit_ab w2 (mem_insert_of_mem (mem_singleton_self _)) j hj⟩
          · rw [if_neg h0, if_neg h1] at hbit; simp at hbit)
      hw_ok
  · -- btype = 3: hasGH i0!
    simp only [Bool.and_eq_true] at hent
    obtain ⟨hgh, hall6⟩ := hent
    have hi0_lt6 : i0n < 6 := by
      by_contra hge
      have hget : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i0n = cs 5 := by
        dsimp only [getAt6]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      -- Wait: if i0n ≥ 6 then getAt6 returns cs 5, which is valid for slot 5 EXCEPT setAt6 i0n ... 5 = 0 if i0n ≠ 5!
      -- Actually md / 8 % 8 is ALWAYS < 6 in our table; prove it or wait: if i0n ≥ 6 then setAt6 i0n _ k = 0 for all k < 6,
      -- so bon = 0 and chk2Wit passes with zero bonus! Even better!
      have hbon0 : ∀ k : Fin 6, setAt6 i0n (2 ^ 0) k.1 = 0 := fun k => by dsimp only [setAt6]; rw [if_neg (by omega)]
      -- Wait: we only need ∃ col < 6 with ¬ui.testBit col; since hgh = true, cs 5 has pop6 ≤ 2 < 6!
      exfalso
      have hgh5 : hasGH (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 5 = true := by
        unfold hasGH at hgh ⊢; dsimp only at hgh ⊢; rw [hget] at hgh; exact hgh
      obtain ⟨_, _, _, col, hbitf, _⟩ := hGH_sound 5 hgh5
      have hcol_ok := allLt_true hall6 col.1 col.2
      rw [hget, hbitf] at hcol_ok; simp only [skipIf, cond_false] at hcol_ok
      exact hclose_perm (Equiv.refl _) (fun k => setAt6 i0n (2 ^ col.1) k.1) (hwAt (off + col.1))
        (fun _ => rfl)
        (fun k => by dsimp only [setAt6]; rw [if_neg (by omega)]; decide)
        (fun k _ _ _ hb => by dsimp only [setAt6] at hb; rw [if_neg (by omega)] at hb; simp at hb)
        hcol_ok
    let i0 : Fin 6 := ⟨i0n, hi0_lt6⟩
    obtain ⟨v0, hv0, hv0_nb, col, hbitf, hhit⟩ := hGH_sound i0 hgh
    have hget : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i0n = cs i0 := hgetAt6 i0
    have hcol_ok := allLt_true hall6 col.1 col.2
    rw [hget, hbitf] at hcol_ok; simp only [skipIf, cond_false] at hcol_ok
    let bon : Fin 6 → ℕ := fun k => setAt6 i0n (2 ^ col.1) k.1
    exact hclose_perm (Equiv.refl _) bon (hwAt (off + col.1)) (fun _ => rfl)
      (fun k => by
        dsimp only [bon, setAt6]
        split_ifs
        · exact Nat.pow_lt_pow_right (by omega) col.2
        · omega)
      (fun k v hvk j hbit => by
        dsimp only [bon, setAt6] at hbit; split_ifs at hbit with hki
        · have hk : k = i0 := Fin.ext hki; subst hk
          have hv : v = v0 := Option.some.inj (hvk.symm.trans hv0); rw [hv]
          have hj : col = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; exact ⟨hv0_nb, hhit⟩
        · simp at hbit)
      hcol_ok
  · -- btype = 4: i0 < i1, hasGH i0, hasGH i1!
    simp only [Bool.and_eq_true, Nat.blt_eq] at hent
    obtain ⟨⟨⟨hi01, hgh0⟩, hgh1⟩, hall6⟩ := hent
    change i0n < i1n at hi01
    have hlt6_case : i1n < 6 → False := fun hi1_lt6 => by
      let i0 : Fin 6 := ⟨i0n, by omega⟩
      let i1 : Fin 6 := ⟨i1n, hi1_lt6⟩
      obtain ⟨v0, hv0, hv0_nb, ca, hbita, hhita⟩ := hGH_sound i0 hgh0
      obtain ⟨v1, hv1, hv1_nb, cb, hbitb, hhitb⟩ := hGH_sound i1 hgh1
      have hg0 : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i0n = cs i0 := hgetAt6 i0
      have hg1 : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i1n = cs i1 := hgetAt6 i1
      have hca := allLt_true hall6 ca.1 ca.2
      rw [hg0, hbita] at hca; simp only [skipIf, cond_false] at hca
      have hcb := allLt_true hca cb.1 cb.2
      rw [hg1, hbitb] at hcb; simp only [cond_false] at hcb
      let bon : Fin 6 → ℕ := fun k => set2At6 i0n (2 ^ ca.1) i1n (2 ^ cb.1) k.1
      exact hclose_perm (Equiv.refl _) bon (hwAt (off + 6 * ca.1 + cb.1)) (fun _ => rfl)
        (fun k => by
          dsimp only [bon, set2At6]
          by_cases h0 : k.1 = i0n
          · have h1 : k.1 ≠ i1n := by omega
            rw [if_pos h0, if_neg h1, add_zero]; exact Nat.pow_lt_pow_right (by omega) ca.2
          · by_cases h1 : k.1 = i1n
            · rw [if_neg h0, if_pos h1, zero_add]; exact Nat.pow_lt_pow_right (by omega) cb.2
            · rw [if_neg h0, if_neg h1]; decide)
        (fun k v hvk j hbit => by
          dsimp only [bon, set2At6] at hbit
          by_cases h0 : k.1 = i0n
          · have h1 : k.1 ≠ i1n := by omega
            rw [if_pos h0, if_neg h1, add_zero] at hbit
            have hk : k = i0 := Fin.ext h0; subst hk
            have hv : v = v0 := Option.some.inj (hvk.symm.trans hv0); rw [hv]
            have hj : ca = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
            subst hj; exact ⟨hv0_nb, hhita⟩
          · by_cases h1 : k.1 = i1n
            · rw [if_neg h0, if_pos h1, zero_add] at hbit
              have hk : k = i1 := Fin.ext h1; subst hk
              have hv : v = v1 := Option.some.inj (hvk.symm.trans hv1); rw [hv]
              have hj : cb = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
              subst hj; exact ⟨hv1_nb, hhitb⟩
            · rw [if_neg h0, if_neg h1] at hbit; simp at hbit)
        hcb
    by_cases hi1_lt6 : i1n < 6
    · exact hlt6_case hi1_lt6
    · -- Dead branch (i1n ≥ 6): getAt6 i1n = cs 5 and set2At6 gives 0 for i1n!
      have hg1 : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i1n = cs 5 := by
        dsimp only [getAt6]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      have hgh1' : hasGH (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 5 = true := by
        unfold hasGH at hgh1 ⊢; dsimp only at hgh1 ⊢; rw [hg1] at hgh1; exact hgh1
      obtain ⟨_, _, _, cb, hbitb, _⟩ := hGH_sound 5 hgh1'
      by_cases hi0_lt6 : i0n < 6
      · let i0 : Fin 6 := ⟨i0n, hi0_lt6⟩
        obtain ⟨v0, hv0, hv0_nb, ca, hbita, hhita⟩ := hGH_sound i0 hgh0
        have hg0 : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i0n = cs i0 := hgetAt6 i0
        have hca := allLt_true hall6 ca.1 ca.2
        rw [hg0, hbita] at hca; simp only [skipIf, cond_false] at hca
        have hcb := allLt_true hca cb.1 cb.2
        rw [hg1, hbitb] at hcb; simp only [cond_false] at hcb
        let bon : Fin 6 → ℕ := fun k => set2At6 i0n (2 ^ ca.1) i1n (2 ^ cb.1) k.1
        exact hclose_perm (Equiv.refl _) bon (hwAt (off + 6 * ca.1 + cb.1)) (fun _ => rfl)
          (fun k => by
            dsimp only [bon, set2At6]
            have h1 : k.1 ≠ i1n := by omega
            rw [if_neg h1, add_zero]
            split_ifs
            · exact Nat.pow_lt_pow_right (by omega) ca.2
            · decide)
          (fun k v hvk j hbit => by
            dsimp only [bon, set2At6] at hbit
            have h1 : k.1 ≠ i1n := by omega
            rw [if_neg h1, add_zero] at hbit
            split_ifs at hbit with h0
            · have hk : k = i0 := Fin.ext h0; subst hk
              have hv : v = v0 := Option.some.inj (hvk.symm.trans hv0); rw [hv]
              have hj : ca = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
              subst hj; exact ⟨hv0_nb, hhita⟩
            · simp at hbit)
          hcb
      · have hg0 : getAt6 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) i0n = cs 5 := by
          dsimp only [getAt6]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        have hca := allLt_true hall6 cb.1 cb.2
        rw [hg0, hbitb] at hca; simp only [skipIf, cond_false] at hca
        have hcb := allLt_true hca cb.1 cb.2
        rw [hg1, hbitb] at hcb; simp only [cond_false] at hcb
        exact hclose_perm (Equiv.refl _) (fun k => set2At6 i0n (2 ^ cb.1) i1n (2 ^ cb.1) k.1)
          (hwAt (off + 6 * cb.1 + cb.1)) (fun _ => rfl)
          (fun k => by dsimp only [set2At6]; rw [if_neg (by omega), if_neg (by omega)]; decide)
          (fun k _ _ _ hb => by dsimp only [set2At6] at hb; rw [if_neg (by omega), if_neg (by omega)] at hb; simp at hb)
          hcb
  · -- btype = 5: hasGH2x2_48 -> hit_2x2_of_4_shared!
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hent
    obtain ⟨⟨⟨⟨hgh48, hi01⟩, hgeti0⟩, hgeti1⟩, hall_cb⟩ := hent
    change i0n < i1n at hi01
    unfold hasGH2x2_48 at hgh48; dsimp only at hgh48
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at hgh48
    obtain ⟨hn48, hq_or⟩ := hgh48
    let idx432 : Finset (Fin 6) := univ.filter fun k : Fin 6 => cs k = 432
    have hidx4 : idx432.card = 4 := by rw [card_filter, Fin.sum_univ_six]; exact hn48
    have h432_some : ∀ k ∈ idx432, ∃ v : Fin 13, vs k = some v ∧ v ∉ b₁ ∧ d3 v = 2 ∧
        v ∈ S (cols0 4) ∧ v ∈ S (cols0 5) := fun k hk => by
      have h432 : cs k = 432 := (mem_filter.mp hk).2
      cases hvk : vs k with
      | none => have h0 := hcs_eq k; rw [hvk] at h0; dsimp only at h0; omega
      | some v =>
        have hc := hcs_ok k; rw [hvk, h432] at hc
        have hnb : v ∉ b₁ := fun hb => by have := hc.2.2.2.1.mpr hb; omega
        have hd2 : d3 v = 2 := by have := hc.2.1; omega
        exact ⟨v, rfl, hnb, hd2,
          (hbit_iff k v hvk 4).mp (by rw [h432]; decide),
          (hbit_iff k v hvk 5).mp (by rw [h432]; decide)⟩
    let U : Finset (Fin 13) := idx432.image fun k => (vs k).getD 0
    have hU4 : U.card = 4 := by
      rw [← hidx4]
      refine card_image_of_injOn fun a ha b hb hab => ?_
      obtain ⟨va, hva, _⟩ := h432_some a ha; obtain ⟨vb, hvb, _⟩ := h432_some b hb
      rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
      exact hvs_inj a b va hva hvb
    -- Find q ∈ (S c_a \ P2) with 3 ≤ d_T(q) in whichever of cols0 4, cols0 5 satisfies slack + 1 ≤ 6 - colCnt2!
    have hex_hit2x2 : ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ ∃ c1 c2 : Fin 6, c1 ≠ c2 ∧
        c1 ≠ cols0 4 ∧ c1 ≠ cols0 5 ∧ c2 ≠ cols0 4 ∧ c2 ≠ cols0 5 ∧
        ∀ u ∈ ({u1, u2} : Finset (Fin 13)), ∀ c ∈ ({c1, c2} : Finset (Fin 6)),
          1 ≤ ((S c).filter fun w => ∃ B ∈ L3, u ∈ B ∧ w ∈ B).card := by
      have hfrom_col : ∀ (ca cb : Fin 6), ca ≠ cb →
          (∀ v ∈ U, v ∈ S (cols0 ca)) → (∀ v ∈ U, v ∈ S (cols0 cb)) →
          (12 - ∑ v ∈ P2, (4 - d3 v)) + 1 ≤ 6 - (P2 ∩ S (cols0 ca)).card →
          ∃ u1 ∈ U, ∃ u2 ∈ U, u1 ≠ u2 ∧ ∃ c1 c2 : Fin 6, c1 ≠ c2 ∧
            c1 ≠ cols0 ca ∧ c1 ≠ cols0 cb ∧ c2 ≠ cols0 ca ∧ c2 ≠ cols0 cb ∧
            ∀ u ∈ ({u1, u2} : Finset (Fin 13)), ∀ c ∈ ({c1, c2} : Finset (Fin 6)),
              1 ≤ ((S c).filter fun w => ∃ B ∈ L3, u ∈ B ∧ w ∈ B).card := by
        intro ca cb hne_ab hUa hUb hgap
        have hsd_card : (S (cols0 ca) \ P2).card = 6 - (P2 ∩ S (cols0 ca)).card := by
          have := card_sdiff_add_card_inter (S (cols0 ca)) P2
          rw [inter_comm, hS6 (cols0 ca)] at this; omega
        have hex_q : ∃ q ∈ S (cols0 ca) \ P2, 3 ≤ (T.filter fun B => q ∈ B).card := by
          by_contra hall; push Not at hall
          have hall_def1 : ∀ q ∈ S (cols0 ca) \ P2, 1 ≤ 4 - d3 q := fun q hq => by
            have hqnotP : q ∉ P2 := (mem_sdiff.mp hq).2
            have hq3 : 3 ≤ d3 q := by by_contra hlt; exact hqnotP (mem_filter.mpr ⟨mem_univ _, by omega⟩)
            have hqT2 : (T.filter fun B => q ∈ B).card ≤ 2 := by have := hall q hq; omega
            by_cases hqb : q ∈ b₁
            · have := hT_deg_in q hqb; omega
            · have := hT_deg_out q hqb; omega
          have hsum_sd : (S (cols0 ca) \ P2).card ≤ ∑ q ∈ S (cols0 ca) \ P2, (4 - d3 q) := by
            calc (S (cols0 ca) \ P2).card = ∑ _q ∈ S (cols0 ca) \ P2, 1 := by rw [sum_const, smul_eq_mul, mul_one]
              _ ≤ ∑ q ∈ S (cols0 ca) \ P2, (4 - d3 q) := sum_le_sum hall_def1
          have hdisj : Disjoint P2 (S (cols0 ca) \ P2) := disjoint_sdiff_self_right
          have hun := sum_union hdisj (f := fun v => 4 - d3 v)
          have hle := (sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (P2 ∪ (S (cols0 ca) \ P2)))).trans (le_of_eq hsum_def)
          omega
        obtain ⟨q, hq, hq3⟩ := hex_q
        obtain ⟨hqS, hqnotP⟩ := mem_sdiff.mp hq
        have hqnotU : q ∉ U := fun hqU => by
          obtain ⟨k, hk, heq⟩ := mem_image.mp hqU
          obtain ⟨w, hwk, _⟩ := h432_some k hk
          rw [hwk] at heq; simp only [Option.getD_some] at heq
          exact hqnotP (heq ▸ hvs_mem k w hwk)
        obtain ⟨u1, hu1, u2v, hu2, hne, c1, c2, hc12, h1a, h1b, h2a, h2b, hhit⟩ :=
          hit_2x2_of_4_shared L T hlin b₁ hT c3 hc3 hcol2 (cols0 ca) (cols0 cb) (hcols0_inj.ne hne_ab)
            U hU4 hUa hUb q hqS hqnotU hq3
        refine ⟨u1, hu1, u2v, hu2, hne, c1, c2, hc12, h1a, h1b, h2a, h2b, fun u hu c hc => ?_⟩
        convert hhit u hu c hc using 2; ext x; simp only [S, L3, mem_filter]
      have hU4_in : ∀ v ∈ U, v ∈ S (cols0 4) := fun v hv => by
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, _, _, hS4, _⟩ := h432_some k hk; rw [hwk]; exact hS4
      have hU5_in : ∀ v ∈ U, v ∈ S (cols0 5) := fun v hv => by
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hv; obtain ⟨w, hwk, _, _, _, hS5⟩ := h432_some k hk; rw [hwk]; exact hS5
      have hc4 : colCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 4 = (P2 ∩ S (cols0 4)).card := hcolCnt_eq 4
      have hc5 : colCnt2 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (cs 5) 5 = (P2 ∩ S (cols0 5)).card := hcolCnt_eq 5
      rw [htot_eq, hc4, hc5] at hq_or
      rcases hq_or with hq4 | hq5
      · exact hfrom_col 4 5 (by decide) hU4_in hU5_in hq4
      · obtain ⟨u1, hu1, u2v, hu2, hne, c1, c2, hc12, h15, h14, h25, h24, hhit⟩ :=
          hfrom_col 5 4 (by decide) hU5_in hU4_in hq5
        exact ⟨u1, hu1, u2v, hu2, hne, c1, c2, hc12, h14, h15, h24, h25, hhit⟩
    obtain ⟨u1, hu1U, u2v, hu2U, hu12, c1, c2, hc12, h14, h15, h24, h25, hhit2x2⟩ := hex_hit2x2
    obtain ⟨col1, rfl⟩ := hcols0_surj c1
    obtain ⟨col2, rfl⟩ := hcols0_surj c2
    have hcol1_4 : col1.1 < 4 := by
      have hne4 : col1 ≠ 4 := fun h => h14 (congrArg cols0 h)
      have hne5 : col1 ≠ 5 := fun h => h15 (congrArg cols0 h); omega
    have hcol2_4 : col2.1 < 4 := by
      have hne4 : col2 ≠ 4 := fun h => h24 (congrArg cols0 h)
      have hne5 : col2 ≠ 5 := fun h => h25 (congrArg cols0 h); omega
    have hcol12_ne : col1 ≠ col2 := fun h => hc12 (congrArg cols0 h)
    have hex_ab : ∃ ca cb : Fin 6, ca.1 < cb.1 ∧ cb.1 < 4 ∧
        ∀ u ∈ ({u1, u2v} : Finset (Fin 13)), ∀ j ∈ ({ca, cb} : Finset (Fin 6)),
          1 ≤ ((S (cols0 j)).filter fun w => ∃ B ∈ L3, u ∈ B ∧ w ∈ B).card := by
      by_cases hlt : col1.1 < col2.1
      · refine ⟨col1, col2, hlt, hcol2_4, fun u hu j hj => ?_⟩
        exact hhit2x2 u hu (cols0 j) (by simp only [mem_insert, mem_singleton] at hj ⊢; rcases hj with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
      · refine ⟨col2, col1, by omega, hcol1_4, fun u hu j hj => ?_⟩
        exact hhit2x2 u hu (cols0 j) (by simp only [mem_insert, mem_singleton] at hj ⊢; rcases hj with rfl | rfl; exact Or.inr rfl; exact Or.inl rfl)
    obtain ⟨ca, cb, hcab, hcb4, hhit_ab⟩ := hex_ab
    have hw_ok := allLt_true (allLt_true hall_cb cb.1 hcb4) ca.1 hcab
    obtain ⟨k1, hk1_idx, hu1_eq⟩ := mem_image.mp hu1U
    obtain ⟨k2, hk2_idx, hu2_eq⟩ := mem_image.mp hu2U
    obtain ⟨w1, hw1_vs, hw1_nb, _, _, _⟩ := h432_some k1 hk1_idx
    obtain ⟨w2, hw2_vs, hw2_nb, _, _, _⟩ := h432_some k2 hk2_idx
    rw [hw1_vs] at hu1_eq; simp only [Option.getD_some] at hu1_eq; subst hu1_eq
    rw [hw2_vs] at hu2_eq; simp only [Option.getD_some] at hu2_eq; subst hu2_eq
    have hk12 : k1 ≠ k2 := fun h => hu12 (Option.some.inj (hw1_vs.symm.trans (h ▸ hw2_vs)))
    let bm := 2 ^ ca.1 + 2 ^ cb.1
    have hbm_lt : bm < 64 := by
      have h1 : 2 ^ ca.1 < 2 ^ 4 := Nat.pow_lt_pow_right (by omega) (by omega)
      have h2 : 2 ^ cb.1 ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    by_cases hi1_lt6 : i1n < 6
    · let i0 : Fin 6 := ⟨i0n, by omega⟩
      let i1 : Fin 6 := ⟨i1n, hi1_lt6⟩
      have hi01_ne : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
      have hcsi0 : cs i0 = 432 := by rw [← hgetAt6 i0]; exact hgeti0
      have hcsi1 : cs i1 = 432 := by rw [← hgetAt6 i1]; exact hgeti1
      obtain ⟨σ, hσ0, hσ1, hσ_cs⟩ := hex_pair_swap k1 k2 i0 i1 hk12 hi01_ne
        ((mem_filter.mp hk1_idx).2.trans hcsi0.symm) ((mem_filter.mp hk2_idx).2.trans hcsi1.symm) (hcsi0.trans hcsi1.symm)
      let bon : Fin 6 → ℕ := fun k => set2At6 i0n bm i1n bm k.1
      exact hclose_perm σ bon (hwAt (off + 4 * ca.1 + cb.1)) hσ_cs
        (fun k => by
          dsimp only [bon, set2At6]
          by_cases h0 : k.1 = i0n
          · have h1 : k.1 ≠ i1n := by omega
            rw [if_pos h0, if_neg h1, add_zero]; exact hbm_lt
          · by_cases h1 : k.1 = i1n
            · rw [if_neg h0, if_pos h1, zero_add]; exact hbm_lt
            · rw [if_neg h0, if_neg h1]; decide)
        (fun k v hvk j hbit => by
          dsimp only [bon, set2At6] at hbit
          by_cases h0 : k.1 = i0n
          · have h1 : k.1 ≠ i1n := by omega
            rw [if_pos h0, if_neg h1, add_zero] at hbit
            have hk : k = i0 := Fin.ext h0; subst hk; rw [hσ0] at hvk
            have hv : v = w1 := Option.some.inj (hvk.symm.trans hw1_vs); rw [hv]
            rw [testBit_two_pow_sum ca cb j hcab] at hbit
            have hj : j ∈ ({ca, cb} : Finset (Fin 6)) := by
              rcases hbit with hja | hjb
              · exact mem_insert.mpr (Or.inl (Fin.ext hja))
              · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext hjb))
            exact ⟨hw1_nb, hhit_ab w1 (mem_insert_self _ _) j hj⟩
          · by_cases h1 : k.1 = i1n
            · rw [if_neg h0, if_pos h1, zero_add] at hbit
              have hk : k = i1 := Fin.ext h1; subst hk; rw [hσ1] at hvk
              have hv : v = w2 := Option.some.inj (hvk.symm.trans hw2_vs); rw [hv]
              rw [testBit_two_pow_sum ca cb j hcab] at hbit
              have hj : j ∈ ({ca, cb} : Finset (Fin 6)) := by
                rcases hbit with hja | hjb
                · exact mem_insert.mpr (Or.inl (Fin.ext hja))
                · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext hjb))
              exact ⟨hw2_nb, hhit_ab w2 (mem_insert_of_mem (mem_singleton_self _)) j hj⟩
            · rw [if_neg h0, if_neg h1] at hbit; simp at hbit)
        hw_ok
    · -- Dead branch (i1n ≥ 6):
      by_cases hi0_lt6 : i0n < 6
      · let i0 : Fin 6 := ⟨i0n, hi0_lt6⟩
        have hcsi0 : cs i0 = 432 := by rw [← hgetAt6 i0]; exact hgeti0
        let σ : Fin 6 ≃ Fin 6 := Equiv.swap i0 k1
        have hσ_cs : ∀ i : Fin 6, cs (σ i) = cs i := fun i => by
          dsimp only [σ]
          by_cases h1 : i = i0; · subst h1; rw [Equiv.swap_apply_left]; exact (mem_filter.mp hk1_idx).2.trans hcsi0.symm
          · by_cases h2 : i = k1; · subst h2; rw [Equiv.swap_apply_right]; exact hcsi0.trans (mem_filter.mp hk1_idx).2.symm
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        let bon : Fin 6 → ℕ := fun k => set2At6 i0n bm i1n bm k.1
        exact hclose_perm σ bon (hwAt (off + 4 * ca.1 + cb.1)) hσ_cs
          (fun k => by
            dsimp only [bon, set2At6]
            have h1 : k.1 ≠ i1n := by omega
            rw [if_neg h1, add_zero]
            split_ifs
            · exact hbm_lt
            · decide)
          (fun k v hvk j hbit => by
            dsimp only [bon, set2At6] at hbit
            have h1 : k.1 ≠ i1n := by omega
            rw [if_neg h1, add_zero] at hbit
            split_ifs at hbit with h0
            · have hk : k = i0 := Fin.ext h0; subst hk; dsimp only [σ] at hvk; rw [Equiv.swap_apply_left] at hvk
              have hv : v = w1 := Option.some.inj (hvk.symm.trans hw1_vs); rw [hv]
              rw [testBit_two_pow_sum ca cb j hcab] at hbit
              have hj : j ∈ ({ca, cb} : Finset (Fin 6)) := by
                rcases hbit with hja | hjb
                · exact mem_insert.mpr (Or.inl (Fin.ext hja))
                · exact mem_insert_of_mem (mem_singleton.mpr (Fin.ext hjb))
              exact ⟨hw1_nb, hhit_ab w1 (mem_insert_self _ _) j hj⟩
            · simp at hbit)
          hw_ok
      · exact hclose_perm (Equiv.refl _) (fun k => set2At6 i0n bm i1n bm k.1)
          (hwAt (off + 4 * ca.1 + cb.1)) (fun _ => rfl)
          (fun k => by dsimp only [set2At6]; rw [if_neg (by omega), if_neg (by omega)]; decide)
          (fun k _ _ _ hb => by dsimp only [set2At6] at hb; rw [if_neg (by omega), if_neg (by omega)] at hb; simp at hb)
          hw_ok

theorem h1_r1_h2_core
    (hchkE : allFrom 0 NALL chkEntry = true)
    (hwA : walkA = ENDA)
    (hwB : walkB = ENDB)
    (hwC : walkC = NALL) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro L L3 hsize hlin hcov hMcore hL313 _hLlo _hLhi hW12 b₁ hb₁L hb₁4 hb3 _hd4ex hd4 c3 hc3 hcol2 hS6 hno_iso hmeet
  exact h1_r1_h2_aux (walk_lookup hchkE hwA hwB hwC) L (L3.erase b₁) hsize hlin hcov hMcore hL313 hW12 b₁ hb₁L hb₁4 hb3 rfl hd4 c3 hc3 hcol2 hS6 hno_iso hmeet

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chkEntries_ok : {_u : Unit // allFrom 0 NALL chkEntry = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def walkA_ok : {_u : Unit // walkA = ENDA} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def walkB_ok : {_u : Unit // walkB = ENDB} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def walkC_ok : {_u : Unit // walkC = NALL} := ⟨(), by decide +kernel⟩

theorem h1_r1_h2_solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 :=
  h1_r1_h2_core chkEntries_ok.2 walkA_ok.2 walkB_ok.2 walkC_ok.2

end E19H1C2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
  exact E19H1C2.h1_r1_h2_solution

