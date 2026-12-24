import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1

/-!
# Proof of `BASE.R1.H2.R1.H3.R1.H3.R1.H1.R1.H1` (Case 1 for `|L_3| = 13`, `|T| = 12`)

Closes Case 1 (`∃ cstar, Disjoint b₁ (S cstar)`, no isolated triple) by sorting the 5 remaining
colors by raw weight `w_raw`, sorting the `≤ 5` active vertices descending by code, checking all
feasible tuples with `chk1All_ok`, and dispatching the 11 exact exceptions to `close_c1_E1`,
`hit_of_3_d1_same_col` + `close_c1_E2`, and `c1_hit_of_in_cstar` + `c1_hit_of_3_in_col4` +
`chk1E3All_ok` / `chk1E3Ten_ok`.
-/

open Finset
open E19H3Bal6Engine
open E19H1Engine

namespace E19H1C1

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
def PMAP5 : ℕ := 0x7d73c77553457963867143046d32c36512416922826102007d76d37556513c72c33452417966927146103862823042007d76d33c72c37556513452417966923862827146103042007d73c76d32c37553456512417963866922827143046102007de75c6da6583ce34c2ca2485d65544d24501c61440c20407de75c3ce34c6da6582ca2485d65541c61444d24500c20407cf78e74d70c6cb68a6496085c75865455044c34824414007de5d675c5546da4d26584503ce1c634c1442ca0c22480407cf5c76cb4c374d54564944178e58668a48270c5046084007de75c6da6585d65544d24503ce34c2ca2481c61440c2040
def CANDS5 : ℕ := 0x1f00000001e75b5cf71a65655338d2c761449130a246143000000010204081000000000000000
def CNT5 : ℕ := 0x25528a1
def BIAS : ℕ := 0x234562345623456234562345623456
def M8 : ℕ := 0x888888888888888888888888888888
def FAIL : ℕ := 1073741824
def NN1 : ℕ := 24
def TK1 : ℕ := 216212210209208204202201200198197196195194193160144136132130129128064000
def RW1 : ℕ := 0x41000001001000040001001000001040000000041000001001000040001001000000001040000040040001000000001040000040000000040000000200000000200000000200000000200000000200000000000000000000000
def pmap5 (p u : ℕ) : ℕ := PMAP5 / 64 ^ (32 * p + u) % 64
def tbl1 (j : ℕ) : ℕ := TK1 / 1000 ^ j % 1000
def rw1E (j : ℕ) : ℕ := RW1 / 2 ^ (30 * j) % 1073741824
def p5fn (p : Fin 10) (t : Fin 5) : Fin 5 :=
  match p with
  | ⟨0, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨3, by decide⟩ | ⟨4, _⟩ => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨1, _⟩ => match t with | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨2, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨1, by decide⟩ | ⟨4, _⟩ => ⟨4, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨3, _⟩ => match t with | ⟨0, _⟩ => ⟨1, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨0, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨4, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨3, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨5, _⟩ => match t with | ⟨0, _⟩ => ⟨0, by decide⟩ | ⟨1, _⟩ => ⟨1, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨4, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨6, _⟩ => match t with | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨2, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨7, _⟩ => match t with | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨3, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩ => ⟨2, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨8, _⟩ => match t with | ⟨0, _⟩ => ⟨4, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨1, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩ => ⟨3, by decide⟩ | _ => ⟨0, by decide⟩
  | ⟨9, _⟩ => match t with | ⟨0, _⟩ => ⟨3, by decide⟩ | ⟨1, _⟩ => ⟨2, by decide⟩ | ⟨2, _⟩ => ⟨4, by decide⟩ | ⟨3, _⟩ => ⟨0, by decide⟩ | ⟨4, _⟩ => ⟨1, by decide⟩ | _ => ⟨0, by decide⟩
  | _ => ⟨0, by decide⟩
lemma p5fn_inj (p : Fin 10) : Function.Injective (p5fn p) := by
  revert p; decide +kernel
lemma pmap5_bit (p : Fin 10) (u : Fin 32) (t : Fin 5) :
    (pmap5 p.1 u.1).testBit t.1 = u.1.testBit (p5fn p t).1 := by
  revert p u t; decide +kernel

lemma pmap5_lt (p : Fin 10) (u : Fin 32) : pmap5 p.1 u.1 < 32 := by
  revert p u; decide +kernel
lemma rw1E_spec (j : Fin 24) (col : Fin 5) :
    rw1E j.1 / 64 ^ col.1 % 64 =
      if (tbl1 j.1 / 32 % 2 = 0) ∧ (tbl1 j.1 % 32).testBit col.1 then
        (if tbl1 j.1 / 64 = 2 then 8 else if tbl1 j.1 / 64 = 3 then 1 else 0)
      else 0 := by
  revert j col; decide +kernel
lemma pop6_eq_card5 (m : Fin 32) :
    pop6 m.1 = (univ.filter fun t : Fin 5 => m.1.testBit t.1).card := by
  revert m; decide +kernel
lemma pop6_fut5 (m : Fin 32) (t : Fin 5) :
    pop6 (m.1 / 2 ^ (t.1 + 1)) = (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ m.1.testBit t'.1).card := by
  revert m t; decide +kernel
-- Case 1 kernel functions
def rem1Of (c sN k : ℕ) : ℕ :=
  if c = 0 then 0 else if c / 32 % 2 = 1 then 2
  else 6 - 2 * (c / 64 - 1) - (if k = sN then 1 else 0)
def isS1Of (c sN k : ℕ) : ℕ :=
  if c = 0 then 0 else if c / 32 % 2 = 1 then 1 else if k = sN then 1 else 0

noncomputable def findC5 (rem isS u bon S : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  Nat.rec FAIL (fun i ih =>
    forceN (CANDS5 / 64 ^ (10 * rem + i) % 64) fun m =>
      bif Nat.beq (Nat.land m u) 0 then
        forceN (S + tabB isS m bon) fun S' =>
          bif Nat.beq (Nat.land (S' + BIAS) M8) 0 then
            forceN (k m S') fun res => bif Nat.beq res FAIL then ih else res
          else ih
      else ih) (CNT5 / 32 ^ rem % 32)

noncomputable def step1 (kk c sN p bon acc S : ℕ) (k : ℕ → ℕ → ℕ) : ℕ :=
  bif Nat.beq c 0 then k acc S
  else forceN (rem1Of c sN kk) fun rem => forceN (isS1Of c sN kk) fun isS =>
    forceN (pmap5 p (c % 32)) fun u => forceN (pmap5 p bon) fun b =>
      findC5 rem isS u b S fun m S' => forceN (acc + m * 32 ^ kk) fun acc' => k acc' S'

noncomputable def solve1P (c0 c1 c2 c3 c4 sN p b0 b1 b2 b3 b4 : ℕ) : ℕ :=
  step1 4 c4 sN p b4 0 0 fun a S => step1 3 c3 sN p b3 a S fun a S =>
  step1 2 c2 sN p b2 a S fun a S => step1 1 c1 sN p b1 a S fun a S =>
  step1 0 c0 sN p b0 a S fun a _ => a

def slot1G (c m sN k p : ℕ) : Bool :=
  Nat.beq (Nat.land m (pmap5 p (c % 32))) 0 && Nat.beq (pop6 m) (rem1Of c sN k) &&
  (Nat.ble 64 c || Nat.beq m 0) && Nat.ble m 31

noncomputable def good1P (c0 c1 c2 c3 c4 sN p b0 b1 b2 b3 b4 m0 m1 m2 m3 m4 : ℕ) : Bool :=
  slot1G c0 m0 sN 0 p && slot1G c1 m1 sN 1 p && slot1G c2 m2 sN 2 p &&
  slot1G c3 m3 sN 3 p && slot1G c4 m4 sN 4 p &&
  forceB (tabB (isS1Of c0 sN 0) m0 (pmap5 p b0) + tabB (isS1Of c1 sN 1) m1 (pmap5 p b1) +
      tabB (isS1Of c2 sN 2) m2 (pmap5 p b2) + tabB (isS1Of c3 sN 3) m3 (pmap5 p b3) +
      tabB (isS1Of c4 sN 4) m4 (pmap5 p b4)) fun S =>
    allLt 25 fun j => Nat.ble (S / 16 ^ j % 16) (j % 5 + 1)

noncomputable def chk1P (c0 c1 c2 c3 c4 sN p b0 b1 b2 b3 b4 : ℕ) : Bool :=
  forceB (solve1P c0 c1 c2 c3 c4 sN p b0 b1 b2 b3 b4) fun R =>
    !(Nat.beq R FAIL) &&
    good1P c0 c1 c2 c3 c4 sN p b0 b1 b2 b3 b4
      (R % 32) (R / 32 % 32) (R / 1024 % 32) (R / 32768 % 32) (R / 1048576 % 32)

noncomputable def chk1NP (np c0 c1 c2 c3 c4 sN b0 b1 b2 b3 b4 : ℕ) : Bool :=
  anyLt np fun p => chk1P c0 c1 c2 c3 c4 sN p b0 b1 b2 b3 b4

def isOut1 (c : ℕ) : Bool := Nat.ble 64 c && Nat.beq (c / 32 % 2) 0
def isD01 (c : ℕ) : Bool := Nat.beq c 64

noncomputable def chk1S (np c0 c1 c2 c3 c4 b0 b1 b2 b3 b4 : ℕ) : Bool :=
  let has0 := isD01 c0 || isD01 c1 || isD01 c2 || isD01 c3 || isD01 c4
  let hasOut := isOut1 c0 || isOut1 c1 || isOut1 c2 || isOut1 c3 || isOut1 c4
  if !hasOut then chk1NP np c0 c1 c2 c3 c4 5 b0 b1 b2 b3 b4
  else if has0 then
    (isD01 c0 && chk1NP np c0 c1 c2 c3 c4 0 b0 b1 b2 b3 b4) ||
    (isD01 c1 && chk1NP np c0 c1 c2 c3 c4 1 b0 b1 b2 b3 b4) ||
    (isD01 c2 && chk1NP np c0 c1 c2 c3 c4 2 b0 b1 b2 b3 b4) ||
    (isD01 c3 && chk1NP np c0 c1 c2 c3 c4 3 b0 b1 b2 b3 b4) ||
    (isD01 c4 && chk1NP np c0 c1 c2 c3 c4 4 b0 b1 b2 b3 b4)
  else
    (isOut1 c0 && chk1NP np c0 c1 c2 c3 c4 0 b0 b1 b2 b3 b4) ||
    (isOut1 c1 && chk1NP np c0 c1 c2 c3 c4 1 b0 b1 b2 b3 b4) ||
    (isOut1 c2 && chk1NP np c0 c1 c2 c3 c4 2 b0 b1 b2 b3 b4) ||
    (isOut1 c3 && chk1NP np c0 c1 c2 c3 c4 3 b0 b1 b2 b3 b4) ||
    (isOut1 c4 && chk1NP np c0 c1 c2 c3 c4 4 b0 b1 b2 b3 b4)
set_option maxHeartbeats 800000 in
/-- Soundness of `good1P`: any passing `good1P` schedule closes Case 1 via `close_of_k6_star_precover`. -/
theorem good1P_sound (L T : Finset (Finset (Fin 13)))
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
    (cstar : Fin 6)
    (hdisj_star : Disjoint b₁ ((univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1))
    (cols0 : Fin 5 → Fin 6) (hcols0_inj : Function.Injective cols0) (hcols0_ne : ∀ j : Fin 5, cols0 j ≠ cstar)
    (vs : Fin 5 → Option (Fin 13))
    (hvs_inj : ∀ i j : Fin 5, ∀ x : Fin 13, vs i = some x → vs j = some x → i = j)
    (hvs_cov : ∀ v : Fin 13, ((v ∉ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ∨
        (v ∈ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1)) → ∃ i : Fin 5, vs i = some v)
    (cs bon ms : Fin 5 → ℕ)
    (hcs_ok : ∀ i : Fin 5, match vs i with
      | none => cs i = 0
      | some v => 64 ≤ cs i ∧ cs i / 64 - 1 = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ∧
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 ∧
          (cs i / 32 % 2 = 1 ↔ v ∈ b₁) ∧
          (v ∈ b₁ → ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1) ∧
          ∀ j : Fin 5, v ∈ ((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1) → (cs i % 32).testBit j.1 = true)
    (hbon_lt : ∀ i : Fin 5, bon i < 32)
    (hbon_ok : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → ∀ j : Fin 5, (bon i).testBit j.1 = true →
      1 ≤ (((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card)
    (sN : ℕ) (p : Fin 10)
    (_hsN_ok : sN = 5 ∨ ∃ i : Fin 5, i.1 = sN ∧ vs i ≠ none)
    (hgood : good1P (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) sN p.1
      (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) (ms 0) (ms 1) (ms 2) (ms 3) (ms 4) = true) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let S (c : Fin 6) : Finset (Fin 13) := (univ.filter fun A : ↑T => c3 A = c).biUnion fun A => A.1
  simp only [good1P, forceB_eq, Bool.and_eq_true] at hgood
  have hslot : ∀ i : Fin 5, slot1G (cs i) (ms i) sN i.1 p.1 = true := fun i => by
    fin_cases i
    · exact hgood.1.1.1.1.1
    · exact hgood.1.1.1.1.2
    · exact hgood.1.1.1.2
    · exact hgood.1.1.2
    · exact hgood.1.2
  have hall := hgood.2
  have hm_lt32 : ∀ i : Fin 5, ms i < 32 := fun i => by
    have h := hslot i; simp only [slot1G, Bool.and_eq_true, Nat.ble_eq] at h; omega
  have hm_pop : ∀ i : Fin 5, pop6 (ms i) = rem1Of (cs i) sN i.1 := fun i => by
    have h := hslot i; simp only [slot1G, Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.1.2
  have hm_disj : ∀ i : Fin 5, Nat.land (ms i) (pmap5 p.1 (cs i % 32)) = 0 := fun i => by
    have h := hslot i; simp only [slot1G, Bool.and_eq_true, Nat.beq_eq] at h; exact h.1.1.1
  have hm_zero_of_none : ∀ i : Fin 5, vs i = none → ms i = 0 := fun i hnone => by
    have hc := hcs_ok i; rw [hnone] at hc
    have h := hslot i; simp only [slot1G, hc, Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    rcases h.1.2 with hge | hz; omega; exact hz
  -- Permuted columns: cols t = cols0 (p5fn p t)
  let cols : Fin 5 → Fin 6 := fun t => cols0 (p5fn p t)
  have hcols_inj : Function.Injective cols := hcols0_inj.comp (p5fn_inj p)
  -- Vertex schedule A t = {v | ∃ i, vs i = some v ∧ (ms i).testBit t.1}
  let A (t : Fin 5) : Finset (Fin 13) :=
    univ.filter fun v : Fin 13 => ∃ i : Fin 5, vs i = some v ∧ (ms i).testBit t.1 = true
  let needV (v : Fin 13) : ℕ :=
    if h : ∃ i : Fin 5, vs i = some v then rem1Of (cs h.choose) sN h.choose.1 else 0
  have hneed_eq : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → needV v = rem1Of (cs i) sN i.1 := by
    intro i v hvi
    have hex : ∃ j : Fin 5, vs j = some v := ⟨i, hvi⟩
    dsimp only [needV]; rw [dif_pos hex]
    have heq : hex.choose = i := hvs_inj hex.choose i v hex.choose_spec hvi
    rw [heq]
  have hneed_le : ∀ v : Fin 13, needV v ≤ (univ.filter fun t : Fin 5 => v ∈ A t).card := by
    intro v; by_cases hex : ∃ i : Fin 5, vs i = some v
    · obtain ⟨i, hvi⟩ := hex
      rw [hneed_eq i v hvi, ← hm_pop i, pop6_eq_card5 ⟨ms i, hm_lt32 i⟩]
      refine card_le_card fun t ht => ?_
      exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, i, hvi, (mem_filter.mp ht).2⟩⟩
    · dsimp only [needV]; rw [dif_neg hex]; exact Nat.zero_le _
  -- Check staircase condition for every t : Fin 5 using tabB_nibble + base_sum_no_carry!
  have hstair : ∀ t : Fin 5, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = univ.image f ∧
      ∀ k : Fin r,
        (k.1 + 1) + min
          (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ f k ∉ S (cols t')).card
          (needV (f k) - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ f k ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f k ∈ e).filter fun e => Disjoint e (S (cols t))).card := by
    intro t
    let score (v : Fin 13) : ℕ :=
      if h : ∃ i : Fin 5, vs i = some v then
        1 + isS1Of (cs h.choose) sN h.choose.1 +
        (if (pmap5 p.1 (bon h.choose)).testBit t.1 then 1 else 0) +
        pop6 (ms h.choose / 2 ^ (t.1 + 1))
      else 1
    have hscore_eq : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v →
        score v = 1 + isS1Of (cs i) sN i.1 +
          (if (pmap5 p.1 (bon i)).testBit t.1 then 1 else 0) + pop6 (ms i / 2 ^ (t.1 + 1)) := by
      intro i v hvi
      have hex : ∃ j : Fin 5, vs j = some v := ⟨i, hvi⟩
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
      · by_cases hb5 : 5 ≤ b
        · -- |A t| ≤ 5 ≤ b!
          have hsub : (A t).filter (fun v => score v ≤ b) ⊆ univ.image fun i : Fin 5 => (vs i).getD 0 := by
            intro v hv; obtain ⟨i, hvi, _⟩ := (mem_filter.mp (mem_filter.mp hv).1).2
            exact mem_image.mpr ⟨i, mem_univ _, by simp [hvi]⟩
          have h5 : (univ.image fun i : Fin 5 => (vs i).getD 0).card ≤ 5 := card_image_le.trans (by simp)
          exact (card_le_card hsub).trans (h5.trans hb5)
        · -- 1 ≤ b ≤ 4: use hall at j = 5 * t.1 + (b - 1)!
          let bf : Fin 5 := ⟨b - 1, by omega⟩
          have hj_lt : 5 * t.1 + bf.1 < 25 := by dsimp [bf]; omega
          have hble := allLt_true hall (5 * t.1 + bf.1) hj_lt
          rw [Nat.ble_eq] at hble
          have hmod5 : (5 * t.1 + bf.1) % 5 + 1 = b := by dsimp [bf]; omega
          rw [hmod5] at hble
          -- Express the 5-term sum via base_sum_no_carry!
          let term : Fin 5 → ℕ := fun i => tabB (isS1Of (cs i) sN i.1) (ms i) (pmap5 p.1 (bon i))
          have hsum_eq : term 0 + term 1 + term 2 + term 3 + term 4 = ∑ i : Fin 5, term i := by
            rw [Fin.sum_univ_five]
          have hisS_lt : ∀ i : Fin 5, isS1Of (cs i) sN i.1 < 2 := fun i => by
            dsimp only [isS1Of]; split_ifs <;> omega
          have hbon_p_lt : ∀ i : Fin 5, pmap5 p.1 (bon i) < 64 := fun i =>
            lt_trans (pmap5_lt p ⟨bon i, hbon_lt i⟩) (by decide)
          have hcarry : ∀ j : ℕ, ∑ i : Fin 5, (term i / 16 ^ j % 16) < 16 := fun j => by
            have hle1 : ∑ i : Fin 5, (term i / 16 ^ j % 16) ≤ ∑ _i : Fin 5, 1 :=
              sum_le_sum fun i _ => tabB_nibble_le1 ⟨isS1Of (cs i) sN i.1, hisS_lt i⟩
                ⟨ms i, lt_trans (hm_lt32 i) (by decide)⟩ ⟨pmap5 p.1 (bon i), hbon_p_lt i⟩ j
            rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle1; omega
          have hnib := base_sum_no_carry 16 (by decide) term hcarry (5 * t.1 + bf.1)
          change (term 0 + term 1 + term 2 + term 3 + term 4) / 16 ^ (5 * t.1 + bf.1) % 16 ≤ b at hble
          rw [hsum_eq, hnib] at hble
          -- Map each v ∈ (A t).filter (score v ≤ b) injectively to i : Fin 5 with term i nibble = 1!
          have hcard_le : ((A t).filter fun v => score v ≤ b).card ≤ ∑ i : Fin 5, (term i / 16 ^ (5 * t.1 + bf.1) % 16) := by
            let I : Finset (Fin 5) := univ.filter fun i =>
              (ms i).testBit t.1 = true ∧ 1 + isS1Of (cs i) sN i.1 +
                (if (pmap5 p.1 (bon i)).testBit t.1 then 1 else 0) + pop6 (ms i / 2 ^ (t.1 + 1)) ≤ bf.1 + 1
            have hI_eq : ∑ i : Fin 5, (term i / 16 ^ (5 * t.1 + bf.1) % 16) = I.card := by
              rw [card_filter]
              refine sum_congr rfl fun i _ => ?_
              exact tabB_nibble ⟨isS1Of (cs i) sN i.1, hisS_lt i⟩
                ⟨ms i, lt_trans (hm_lt32 i) (by decide)⟩ ⟨pmap5 p.1 (bon i), hbon_p_lt i⟩
                ⟨t.1, by omega⟩ bf
            rw [hI_eq]
            refine Finset.card_le_card_of_injOn (fun v => if h : ∃ i : Fin 5, vs i = some v then h.choose else 0) ?_ ?_
            · intro v hv
              obtain ⟨hvA, hsc⟩ := mem_filter.mp hv
              obtain ⟨i, hvi, hbit⟩ := (mem_filter.mp hvA).2
              have hex : ∃ j : Fin 5, vs j = some v := ⟨i, hvi⟩
              dsimp only; rw [dif_pos hex]
              have heq : hex.choose = i := hvs_inj hex.choose i v hex.choose_spec hvi
              rw [heq]; refine mem_filter.mpr ⟨mem_univ _, hbit, ?_⟩
              rw [hscore_eq i v hvi] at hsc; dsimp [bf]; omega
            · intro v1 hv1 v2 hv2 heq
              obtain ⟨i1, hvi1, _⟩ := (mem_filter.mp (mem_filter.mp hv1).1).2
              obtain ⟨i2, hvi2, _⟩ := (mem_filter.mp (mem_filter.mp hv2).1).2
              have hx1 : ∃ j : Fin 5, vs j = some v1 := ⟨i1, hvi1⟩
              have hx2 : ∃ j : Fin 5, vs j = some v2 := ⟨i2, hvi2⟩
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
    -- Prove f k ∉ S (cols t)!
    have hnotS : f k ∉ S (cols t) := by
      intro hin
      have hcs := hcs_ok i; rw [hvi] at hcs
      have htb_u : (cs i % 32).testBit (p5fn p t).1 = true := hcs.2.2.2.2.2 (p5fn p t) hin
      have htb_p : (pmap5 p.1 (cs i % 32)).testBit t.1 = true := by
        rw [pmap5_bit p ⟨cs i % 32, Nat.mod_lt _ (by decide)⟩ t]; exact htb_u
      have h0 := congrArg (fun n => n.testBit t.1) (hm_disj i)
      change (ms i &&& pmap5 p.1 (cs i % 32)).testBit t.1 = Nat.testBit 0 t.1 at h0
      rw [Nat.testBit_and, hbit, htb_p, Nat.zero_testBit] at h0; exact Bool.noConfusion h0
    -- Compute avail lower bound for f k in S (cols t)!
    have hlb := avail_lb_hit_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 (S (cols t)) (f k) hnotS
    rw [hS6 (cols t)] at hlb
    have hbon_ge : (if (pmap5 p.1 (bon i)).testBit t.1 then 1 else 0) ≤
        ((S (cols t)).filter fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), f k ∈ B ∧ u ∈ B).card := by
      split_ifs with hb
      · rw [pmap5_bit p ⟨bon i, hbon_lt i⟩ t] at hb
        exact hbon_ok i (f k) hvi (p5fn p t) hb
      · exact Nat.zero_le _
    -- Compare fut(f k, t) = pop6(ms i / 2^(t+1))!
    have hfut_eq : pop6 (ms i / 2 ^ (t.1 + 1)) =
        (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ f k ∈ A t').card := by
      rw [pop6_fut5 ⟨ms i, hm_lt32 i⟩ t]
      congr 1; ext t'; simp only [mem_filter, mem_univ, true_and, A]
      constructor
      · rintro ⟨hlt, hbt⟩; exact ⟨hlt, i, hvi, hbt⟩
      · rintro ⟨hlt, j, hvj, hbt⟩; rw [hvs_inj j i (f k) hvj hvi] at hbt; exact ⟨hlt, hbt⟩
    have hfut_lt : pop6 (ms i / 2 ^ (t.1 + 1)) + 1 ≤ rem1Of (cs i) sN i.1 := by
      rw [← hm_pop i, pop6_eq_card5 ⟨ms i, hm_lt32 i⟩, pop6_fut5 ⟨ms i, hm_lt32 i⟩ t]
      have hsub : insert t (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ (ms i).testBit t'.1 = true) ⊆
          univ.filter fun t' : Fin 5 => (ms i).testBit t'.1 = true := by
        intro x hx; rcases mem_insert.mp hx with rfl | hx'
        · exact mem_filter.mpr ⟨mem_univ _, hbit⟩
        · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx').2.2⟩
      have hnot : t ∉ univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ (ms i).testBit t'.1 = true := by
        simp
      have := card_le_card hsub; rw [card_insert_of_notMem hnot] at this; omega
    have hcs := hcs_ok i; rw [hvi] at hcs
    obtain ⟨hge64, hd3eq, hd3le2, hinb_iff, hinb_d1, _⟩ := hcs
    have hneed_fk := hneed_eq i (f k) hvi
    have hc_ne0 : cs i ≠ 0 := by omega
    -- Check need + isS = 6 - 2*d3 - inb!
    have hni_eq : rem1Of (cs i) sN i.1 + isS1Of (cs i) sN i.1 =
        6 - 2 * d3 (f k) - (if f k ∈ b₁ then 1 else 0) := by
      dsimp only [rem1Of, isS1Of]
      rw [if_neg hc_ne0, if_neg hc_ne0]
      by_cases hfb : f k ∈ b₁
      · have h1 := hinb_iff.mpr hfb; have hd1 := hinb_d1 hfb
        rw [if_pos h1, if_pos h1, if_pos hfb]; change 2 + 1 = 6 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => f k ∈ b).card - 1; omega
      · have h0 : cs i / 32 % 2 ≠ 1 := fun h => hfb (hinb_iff.mp h)
        rw [if_neg h0, if_neg h0, if_neg hfb]
        change (6 - 2 * (cs i / 64 - 1) - if i.1 = sN then 1 else 0) + (if i.1 = sN then 1 else 0) = _
        change _ = 6 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => f k ∈ b).card - 0
        split_ifs <;> omega
    have hmin_le : min (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ f k ∉ S (cols t')).card
        (needV (f k) - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ f k ∈ A t').card) ≤
        needV (f k) - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ f k ∈ A t').card := Nat.min_le_right _ _
    rw [hneed_fk, ← hfut_eq] at hmin_le ⊢
    change _ ≤ _
    have hni_eq' : rem1Of (cs i) sN i.1 + isS1Of (cs i) sN i.1 =
        6 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => f k ∈ b).card - (if f k ∈ b₁ then 1 else 0) := hni_eq
    split_ifs at hlb hbon_ge hsc hni_eq' <;> omega
  let S_ext (c : Fin 6) : Finset (Fin 13) := if c = cstar then univ else S c
  have hS_ext_eq : ∀ t : Fin 5, S_ext (cols t) = S (cols t) := fun t => by
    dsimp only [S_ext]; rw [if_neg (hcols0_ne (p5fn p t))]
  have hstair_ext : ∀ t : Fin 5, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = univ.image f ∧
      ∀ k : Fin r,
        (k.1 + 1) + min
          (univ.filter fun t' : Fin 5 => t'.1 < t.1 ∧ f k ∉ S_ext (cols t')).card
          (needV (f k) - 1 - (univ.filter fun t' : Fin 5 => t.1 < t'.1 ∧ f k ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f k ∈ e).filter fun e => Disjoint e (S_ext (cols t))).card := by
    intro t
    obtain ⟨r, f, hf1, hf2, hf3⟩ := hstair t
    refine ⟨r, f, hf1, hf2, fun k => ?_⟩
    simpa only [hS_ext_eq] using hf3 k
  obtain ⟨N0, hN0_sub, hN0_match, hN0_disjS, _, hN0_cov⟩ :=
    build_precover_dynamic_future L S_ext cols hcols_inj needV A hneed_le hstair_ext
  -- Extend c3 to L3 → Fin 6 by putting b₁ ↦ cstar!
  let c3' : ↑L3 → Fin 6 := fun B =>
    if h : B.1 = b₁ then cstar else c3 ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨h, B.2⟩⟩
  -- Pick s_out : Fin 13 (vs i if i.1 = sN, else 0)
  let s_out : Fin 13 :=
    if h : ∃ i : Fin 5, i.1 = sN ∧ vs i ≠ none then (vs h.choose).getD 0 else 0
  have hs_out_eq : ∀ i : Fin 5, i.1 = sN → ∀ v : Fin 13, vs i = some v → s_out = v := by
    intro i hi v hvi
    have hex : ∃ j : Fin 5, j.1 = sN ∧ vs j ≠ none := ⟨i, hi, by simp [hvi]⟩
    dsimp only [s_out]; rw [dif_pos hex]
    have hj : hex.choose = i := Fin.ext (hex.choose_spec.1.trans hi.symm)
    rw [hj, hvi]; rfl
  exact close_of_k6_star_precover L hlin b₁ hb₁L hb₁4 hMcore c3'
    (fun A B hAB hint => by
      dsimp only [c3']; split_ifs with hA hB hB
      · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
      · intro heq; obtain ⟨w, hw⟩ := hint
        exact disjoint_left.mp hdisj_star (hA ▸ (mem_inter.mp hw).1)
          (mem_biUnion.mpr ⟨⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩, mem_filter.mpr ⟨mem_univ _, heq.symm⟩, (mem_inter.mp hw).2⟩)
      · intro heq; obtain ⟨w, hw⟩ := hint
        exact disjoint_left.mp hdisj_star (hB ▸ (mem_inter.mp hw).2)
          (mem_biUnion.mpr ⟨⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩, mem_filter.mpr ⟨mem_univ _, heq⟩, (mem_inter.mp hw).1⟩)
      · exact hc3 ⟨A.1, hT.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩
          (fun h => hAB (Subtype.ext (Subtype.mk.inj h))) hint)
    N0 hN0_match
    (fun B e he => by
      dsimp only [c3'] at he; split_ifs at he with hB
      · have hdj := hN0_disjS cstar e he
        dsimp only [S_ext] at hdj; rw [if_pos rfl] at hdj
        have he2 : e.card = 2 := (mem_filter.mp (hN0_sub cstar he)).2
        have hemp : e = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdj ▸ (inter_univ e).symm
        rw [hemp, card_empty] at he2; omega
      · have hdj := hN0_disjS (c3 ⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩) e he
        dsimp only [S_ext] at hdj; split_ifs at hdj with hcs
        · have he2 : e.card = 2 := (mem_filter.mp (hN0_sub _ he)).2
          have hemp : e = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hdj ▸ (inter_univ e).symm
          rw [hemp, card_empty] at he2; omega
        · exact disjoint_left.mpr fun z hzB hze =>
            disjoint_left.mp hdj hze (mem_biUnion.mpr ⟨⟨B.1, hT.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩,
              mem_filter.mpr ⟨mem_univ _, rfl⟩, hzB⟩))
    s_out
    (fun v => by
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN0_cov v
      by_cases hex : ∃ i : Fin 5, vs i = some v
      · obtain ⟨i, hvi⟩ := hex
        rw [hneed_eq i v hvi] at hcv
        have hcs := hcs_ok i; rw [hvi] at hcs
        obtain ⟨hge64, hd3eq, hd3le2, hinb_iff, hinb_d1, _⟩ := hcs
        have hc_ne0 : cs i ≠ 0 := by omega
        dsimp only [rem1Of] at hcv; rw [if_neg hc_ne0] at hcv
        by_cases hvb : v ∈ b₁
        · rw [if_pos (hinb_iff.mpr hvb)] at hcv; rw [if_pos hvb, hinb_d1 hvb] at hdeg; omega
        · have h0 : cs i / 32 % 2 ≠ 1 := fun h => hvb (hinb_iff.mp h)
          rw [if_neg h0] at hcv; rw [if_neg hvb] at hdeg; split_ifs at hcv <;> omega
      · by_cases hvb : v ∈ b₁
        · have hne1 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≠ 1 :=
            fun h1 => hex (hvs_cov v (Or.inr ⟨hvb, h1⟩))
          have hge1 : 1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
            card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb₁L, by omega⟩, hvb⟩⟩
          rw [if_pos hvb] at hdeg; omega
        · have hge3 : 3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
            by_contra hlt; exact hex (hvs_cov v (Or.inl ⟨hvb, by omega⟩))
          rw [if_neg hvb] at hdeg; omega)
    (fun v hv => by
      have hvs : v ≠ s_out := fun h => hv (h ▸ mem_insert_self _ _)
      have hvb : v ∉ b₁ := fun h => hv (mem_insert_of_mem h)
      have hdeg := deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN0_cov v
      by_cases hex : ∃ i : Fin 5, vs i = some v
      · obtain ⟨i, hvi⟩ := hex
        rw [hneed_eq i v hvi] at hcv
        have hcs := hcs_ok i; rw [hvi] at hcs
        obtain ⟨hge64, hd3eq, hd3le2, hinb_iff, _, _⟩ := hcs
        have hc_ne0 : cs i ≠ 0 := by omega
        have h0 : cs i / 32 % 2 ≠ 1 := fun h => hvb (hinb_iff.mp h)
        have hisN : i.1 ≠ sN := fun h => hvs (hs_out_eq i h v hvi).symm
        dsimp only [rem1Of] at hcv; rw [if_neg hc_ne0, if_neg h0, if_neg hisN] at hcv
        rw [if_neg hvb] at hdeg; omega
      · have hge3 : 3 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card := by
          by_contra hlt; exact hex (hvs_cov v (Or.inl ⟨hvb, by omega⟩))
        rw [if_neg hvb] at hdeg; omega)

def cost1 (c : ℕ) : ℕ := if c = 0 then 0 else 5 - c / 64

def rw1Mono (W : ℕ) : Bool :=
  Nat.ble (W % 64) (W / 64 % 64) && Nat.ble (W / 64 % 64) (W / 4096 % 64) &&
  Nat.ble (W / 4096 % 64) (W / 262144 % 64) && Nat.ble (W / 262144 % 64) (W / 16777216 % 64)

def cnt1Eq (c0 c1 c2 c3 c4 v : ℕ) : ℕ :=
  (if c0 = v then 1 else 0) + (if c1 = v then 1 else 0) + (if c2 = v then 1 else 0) +
  (if c3 = v then 1 else 0) + (if c4 = v then 1 else 0)

def isW3_1 (c : ℕ) : ℕ :=
  if c = 0 then 0 else if c / 32 % 2 = 1 then 0 else if pop6 (c % 32) = c / 64 - 1 then 1 else 0

def isTup5 (c0 c1 c2 c3 c4 a0 a1 a2 a3 a4 : ℕ) : Bool :=
  Nat.beq c0 a0 && Nat.beq c1 a1 && Nat.beq c2 a2 && Nat.beq c3 a3 && Nat.beq c4 a4

def isC1Except (c0 c1 c2 c3 c4 : ℕ) : Bool :=
  isTup5 c0 c1 c2 c3 c4 144 144 64 0 0 ||
  isTup5 c0 c1 c2 c3 c4 144 144 144 0 0 ||
  isTup5 c0 c1 c2 c3 c4 160 144 144 144 0 ||
  isTup5 c0 c1 c2 c3 c4 208 208 208 208 208 ||
  isTup5 c0 c1 c2 c3 c4 216 208 208 208 208 ||
  isTup5 c0 c1 c2 c3 c4 216 212 208 208 208 ||
  isTup5 c0 c1 c2 c3 c4 216 212 210 208 208 ||
  isTup5 c0 c1 c2 c3 c4 216 216 208 208 208 ||
  isTup5 c0 c1 c2 c3 c4 216 216 212 208 208 ||
  isTup5 c0 c1 c2 c3 c4 216 216 216 208 200 ||
  isTup5 c0 c1 c2 c3 c4 216 216 216 208 208

noncomputable def chk1Tuple (j0 j1 j2 j3 j4 : ℕ) : Bool :=
  forceB (rw1E j0 + rw1E j1 + rw1E j2 + rw1E j3 + rw1E j4) fun W =>
    skipIf (!(rw1Mono W)) <|
    forceB (tbl1 j0) fun c0 => forceB (tbl1 j1) fun c1 => forceB (tbl1 j2) fun c2 =>
    forceB (tbl1 j3) fun c3 => forceB (tbl1 j4) fun c4 =>
    let tot := cost1 c0 + cost1 c1 + cost1 c2 + cost1 c3 + cost1 c4
    let ninb := cnt1Eq c0 c1 c2 c3 c4 160
    let n0 := cnt1Eq c0 c1 c2 c3 c4 64
    let nw3 := isW3_1 c0 + isW3_1 c1 + isW3_1 c2 + isW3_1 c3 + isW3_1 c4
    skipIf (Nat.beq tot 0 || Nat.ble 13 tot || (Nat.beq ninb 0 && Nat.ble 11 tot) ||
      Nat.ble 2 n0 || Nat.ble 5 ninb || Nat.ble 4 nw3) <|
    chk1S 3 c0 c1 c2 c3 c4 0 0 0 0 0 || isC1Except c0 c1 c2 c3 c4

noncomputable def chk1All : Bool :=
  allLt NN1 fun j0 => forceB (tbl1 j0) fun c0 =>
  allLt (j0 + 1) fun j1 => forceB (tbl1 j1) fun c1 =>
  skipIf (Nat.ble 13 (cost1 c0 + cost1 c1)) <|
  allLt (j1 + 1) fun j2 => forceB (tbl1 j2) fun c2 =>
  skipIf (Nat.ble 13 (cost1 c0 + cost1 c1 + cost1 c2)) <|
  allLt (j2 + 1) fun j3 => forceB (tbl1 j3) fun c3 =>
  skipIf (Nat.ble 13 (cost1 c0 + cost1 c1 + cost1 c2 + cost1 c3)) <|
  allLt (j3 + 1) fun j4 => chk1Tuple j0 j1 j2 j3 j4

noncomputable def chk1E3One (c0 c1 c2 c3 c4 : ℕ) : Bool :=
  allLt 3 fun idx3 =>
  allLt 4 fun h3 => skipIf (!(Nat.beq (Nat.land (2 ^ h3) (c3 % 32)) 0)) <|
  allLt 4 fun h4 => skipIf (!(Nat.beq (Nat.land (2 ^ h4) (c4 % 32)) 0)) <|
  let ci := if idx3 = 0 then c0 else if idx3 = 1 then c1 else c2
  allLt 4 fun hi => skipIf (!(Nat.beq (Nat.land (2 ^ hi) (ci % 32)) 0)) <|
    chk1S 10 c0 c1 c2 c3 c4
      (if idx3 = 0 then 2 ^ hi else 0) (if idx3 = 1 then 2 ^ hi else 0)
      (if idx3 = 2 then 2 ^ hi else 0) (2 ^ h3) (2 ^ h4)

noncomputable def chk1E3All : Bool :=
  chk1E3One 208 208 208 208 208 && chk1E3One 216 208 208 208 208 &&
  chk1E3One 216 212 208 208 208 && chk1E3One 216 216 208 208 208 &&
  chk1E3One 216 212 210 208 208 && chk1E3One 216 216 212 208 208 &&
  chk1E3One 216 216 216 208 208

noncomputable def chk1E3Ten : Bool :=
  allLt 3 fun idx3 =>
  allLt 4 fun h3 => skipIf (!(Nat.beq (Nat.land (2 ^ h3) 16) 0)) <|
  allLt 4 fun hi => skipIf (!(Nat.beq (Nat.land (2 ^ hi) 24) 0)) <|
    chk1S 10 216 216 216 208 200
      (if idx3 = 0 then 2 ^ hi else 0) (if idx3 = 1 then 2 ^ hi else 0)
      (if idx3 = 2 then 2 ^ hi else 0) (2 ^ h3) 0

lemma tbl1_mono (a b : Fin 24) : tbl1 a.1 ≤ tbl1 b.1 ↔ a.1 ≤ b.1 := by
  revert a b; decide +kernel

lemma tbl1_complete (c : Fin 256) :
    (c.1 = 0 ∨ c.1 = 64 ∨ c.1 = 160 ∨
      (c.1 / 64 = 2 ∧ c.1 / 32 % 2 = 0 ∧ pop6 (c.1 % 32) ≤ 1) ∨
      (c.1 / 64 = 3 ∧ c.1 / 32 % 2 = 0 ∧ 1 ≤ pop6 (c.1 % 32) ∧ pop6 (c.1 % 32) ≤ 2)) →
    ∃ j : Fin 24, tbl1 j.1 = c.1 := by
  revert c; decide +kernel

lemma good1P_all_zero : good1P 0 0 0 0 0 5 0 0 0 0 0 0 0 0 0 0 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chk1All_ok : {_u : Unit // chk1All = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chk1E3All_ok : {_u : Unit // chk1E3All = true} := ⟨(), by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def chk1E3Ten_ok : {_u : Unit // chk1E3Ten = true} := ⟨(), by decide +kernel⟩

lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hq : Nat.beq a b; rfl; exact absurd (Nat.eq_of_beq_eq_true hq) h

lemma nat_ble_false {a b : ℕ} (h : b < a) : Nat.ble a b = false := by
  cases hq : Nat.ble a b; rfl; have := Nat.le_of_ble_eq_true hq; omega

lemma bit_sum5_lt (f : Fin 5 → Bool) :
    (∑ j : Fin 5, if f j then 2 ^ j.1 else 0) < 32 := by
  have hle : ∑ j : Fin 5, (if f j then 2 ^ j.1 else 0) ≤ ∑ j : Fin 5, 2 ^ j.1 :=
    sum_le_sum fun j _ => by split_ifs; exact le_rfl; exact Nat.zero_le _
  have h31 : ∑ j : Fin 5, 2 ^ j.1 = 31 := by decide
  omega

lemma bit_sum5_testBit (f : Fin 5 → Bool) (k : Fin 5) :
    (∑ j : Fin 5, if f j then 2 ^ j.1 else 0).testBit k.1 = f k := by
  rw [Fin.sum_univ_five]
  have h : ∀ (b0 b1 b2 b3 b4 : Bool) (k : Fin 5),
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0)).testBit k.1 =
      (match k with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4) := by
    decide +kernel
  have hk := h (f 0) (f 1) (f 2) (f 3) (f 4) k
  fin_cases k <;> exact hk

lemma land_two_pow_eq_zero {k x : ℕ} (hx : x.testBit k = false) :
    Nat.land (2 ^ k) x = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  change ((2 ^ k) &&& x).testBit i = (0 : ℕ).testBit i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hki : k = i
  · subst hki; simp [hx]
  · simp [hki]

lemma chk1S_sound (L T : Finset (Finset (Fin 13)))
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
    (cstar : Fin 6)
    (hdisj_star : Disjoint b₁ ((univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1))
    (cols0 : Fin 5 → Fin 6) (hcols0_inj : Function.Injective cols0) (hcols0_ne : ∀ j : Fin 5, cols0 j ≠ cstar)
    (vs : Fin 5 → Option (Fin 13))
    (hvs_inj : ∀ i j : Fin 5, ∀ x : Fin 13, vs i = some x → vs j = some x → i = j)
    (hvs_cov : ∀ v : Fin 13, ((v ∉ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2) ∨
        (v ∈ b₁ ∧ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1)) → ∃ i : Fin 5, vs i = some v)
    (cs bon : Fin 5 → ℕ)
    (hcs_ok : ∀ i : Fin 5, match vs i with
      | none => cs i = 0
      | some v => 64 ≤ cs i ∧ cs i / 64 - 1 = ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ∧
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 ∧
          (cs i / 32 % 2 = 1 ↔ v ∈ b₁) ∧
          (v ∈ b₁ → ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1) ∧
          ∀ j : Fin 5, v ∈ ((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1) → (cs i % 32).testBit j.1 = true)
    (hbon_lt : ∀ i : Fin 5, bon i < 32)
    (hbon_ok : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → ∀ j : Fin 5, (bon i).testBit j.1 = true →
      1 ≤ (((univ.filter fun A : ↑T => c3 A = cols0 j).biUnion fun A => A.1).filter
        fun u => ∃ B ∈ L.filter (fun b => 3 ≤ b.card), v ∈ B ∧ u ∈ B).card)
    (np : ℕ) (hnp : np ≤ 10)
    (hchk : chk1S np (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) = true) :
    False := by
  have hNP : ∀ sN : ℕ,
      (sN = 5 ∨ ∃ i : Fin 5, i.1 = sN ∧ vs i ≠ none) →
      chk1NP np (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) sN (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) = true →
      False := by
    intro sN hsN hnp_ok
    obtain ⟨p, hp_lt, hp_ok⟩ := anyLt_true hnp_ok
    simp only [chk1P, forceB_eq, Bool.and_eq_true] at hp_ok
    let R := solve1P (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) sN p (bon 0) (bon 1) (bon 2) (bon 3) (bon 4)
    let ms : Fin 5 → ℕ := fun i =>
      if i.1 = 0 then R % 32 else if i.1 = 1 then R / 32 % 32
      else if i.1 = 2 then R / 1024 % 32 else if i.1 = 3 then R / 32768 % 32
      else R / 1048576 % 32
    exact good1P_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 cstar hdisj_star
      cols0 hcols0_inj hcols0_ne vs hvs_inj hvs_cov cs bon ms hcs_ok hbon_lt hbon_ok
      sN ⟨p, by omega⟩ hsN hp_ok.2
  have hvs_ne_of_ge : ∀ i : Fin 5, 64 ≤ cs i → vs i ≠ none := fun i hge hnone => by
    have hc := hcs_ok i; rw [hnone] at hc; omega
  have hne_d0 : ∀ i : Fin 5, isD01 (cs i) = true → vs i ≠ none := fun i h =>
    hvs_ne_of_ge i (by simp only [isD01, Nat.beq_eq] at h; omega)
  have hne_out : ∀ i : Fin 5, isOut1 (cs i) = true → vs i ≠ none := fun i h =>
    hvs_ne_of_ge i (by simp only [isOut1, Bool.and_eq_true, Nat.ble_eq] at h; omega)
  unfold chk1S at hchk
  dsimp only at hchk
  split_ifs at hchk with h1 h2
  · exact hNP 5 (Or.inl rfl) hchk
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ((((⟨hd, hc⟩ | ⟨hd, hc⟩) | ⟨hd, hc⟩) | ⟨hd, hc⟩) | ⟨hd, hc⟩)
    · exact hNP 0 (Or.inr ⟨0, rfl, hne_d0 0 hd⟩) hc
    · exact hNP 1 (Or.inr ⟨1, rfl, hne_d0 1 hd⟩) hc
    · exact hNP 2 (Or.inr ⟨2, rfl, hne_d0 2 hd⟩) hc
    · exact hNP 3 (Or.inr ⟨3, rfl, hne_d0 3 hd⟩) hc
    · exact hNP 4 (Or.inr ⟨4, rfl, hne_d0 4 hd⟩) hc
  · simp only [Bool.or_eq_true, Bool.and_eq_true] at hchk
    rcases hchk with ((((⟨hd, hc⟩ | ⟨hd, hc⟩) | ⟨hd, hc⟩) | ⟨hd, hc⟩) | ⟨hd, hc⟩)
    · exact hNP 0 (Or.inr ⟨0, rfl, hne_out 0 hd⟩) hc
    · exact hNP 1 (Or.inr ⟨1, rfl, hne_out 1 hd⟩) hc
    · exact hNP 2 (Or.inr ⟨2, rfl, hne_out 2 hd⟩) hc
    · exact hNP 3 (Or.inr ⟨3, rfl, hne_out 3 hd⟩) hc
    · exact hNP 4 (Or.inr ⟨4, rfl, hne_out 4 hd⟩) hc

set_option maxHeartbeats 1200000 in
lemma h1_r1_h1_aux (L T : Finset (Finset (Fin 13)))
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
    (cstar : Fin 6)
    (hdisj_star : Disjoint b₁ ((univ.filter fun A : ↑T => c3 A = cstar).biUnion fun A => A.1)) :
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
  -- Count colors containing x ∈ Fin 13:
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
  -- Deficit inside b₁ is at least 2 (since Disjoint b₁ (S cstar) and |b₁ ∩ S c| ≤ 2 for c ≠ cstar):
  have hb1_def2 : 2 ≤ ∑ x ∈ b₁, (4 - d3 x) := by
    have hcard_le2 : ∀ c : Fin 6, (b₁ ∩ S c).card ≤ 2 := by
      intro c
      have h1 := card_b1_inter_color_class_le L hlin b₁ hb₁L
        ((univ.filter fun A : ↑T => c3 A = c).image Subtype.val)
        (fun A hA => by
          obtain ⟨X, _, rfl⟩ := mem_image.mp hA
          exact (mem_filter.mp (mem_erase.mp (by rw [← hT]; exact X.2)).2).1)
        (fun hmem => by
          obtain ⟨X, _, hX⟩ := mem_image.mp hmem
          exact (mem_erase.mp (by rw [← hT]; exact X.2)).1 hX)
      have hbi : ((univ.filter fun A : ↑T => c3 A = c).image Subtype.val).biUnion id = S c := by
        ext v; simp only [S, mem_biUnion, mem_image, id_eq]
        exact ⟨fun ⟨_, ⟨A, hAf, rfl⟩, hv⟩ => ⟨A, hAf, hv⟩, fun ⟨A, hAf, hv⟩ => ⟨A.1, ⟨A, hAf, rfl⟩, hv⟩⟩
      rw [hbi, card_image_of_injective _ Subtype.val_injective, hcol2 c] at h1
      exact h1
    have hsum_le10 : ∑ c : Fin 6, (b₁ ∩ S c).card ≤ 10 := by
      have hsp := add_sum_erase (univ : Finset (Fin 6)) (fun c => (b₁ ∩ S c).card) (mem_univ cstar)
      have h0 : (b₁ ∩ S cstar).card = 0 := by
        rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj_star, card_empty]
      have hrest : ∑ c ∈ univ.erase cstar, (b₁ ∩ S c).card ≤ 10 := by
        calc ∑ c ∈ univ.erase cstar, (b₁ ∩ S c).card
            ≤ ∑ _c ∈ univ.erase cstar, 2 := sum_le_sum fun c _ => hcard_le2 c
          _ = (univ.erase cstar).card * 2 := by rw [sum_const, smul_eq_mul]
          _ = 10 := by rw [card_erase_of_mem (mem_univ cstar), card_univ, Fintype.card_fin]
      omega
    have hswap : ∑ c : Fin 6, (b₁ ∩ S c).card = ∑ x ∈ b₁, (d3 x - 1) := by
      simp_rw [← filter_mem_eq_inter, card_filter]; rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [← card_filter, hcol_card_eq x, hT_deg_in x hx]
    have hsum_add : ∑ x ∈ b₁, (4 - d3 x) + ∑ x ∈ b₁, (d3 x - 1) = 12 := by
      rw [← sum_add_distrib]
      have h3 : ∀ x ∈ b₁, (4 - d3 x) + (d3 x - 1) = 3 := fun x hx => by
        have h4x : d3 x ≤ 4 := hd4 x; have hpx := hd3_pos_in x hx; omega
      rw [sum_congr rfl h3, sum_const, hb₁4]; decide
    omega
  -- Active vertex set P1:
  let P1 : Finset (Fin 13) := univ.filter fun v : Fin 13 => (v ∉ b₁ ∧ d3 v ≤ 2) ∨ (v ∈ b₁ ∧ d3 v = 1)
  have hP1_def_ge2 : ∀ v ∈ P1, 2 ≤ 4 - d3 v := fun v hv => by
    rcases (mem_filter.mp hv).2 with ⟨_, hd⟩ | ⟨_, hd⟩ <;> omega
  have hP1_card_le5 : P1.card ≤ 5 := by
    by_contra hgt; push Not at hgt
    by_cases hne : (b₁ ∩ P1).Nonempty
    · obtain ⟨x, hx⟩ := hne
      obtain ⟨hxb, hxP⟩ := mem_inter.mp hx
      have hxd1 : d3 x = 1 := by rcases (mem_filter.mp hxP).2 with ⟨hnb, _⟩ | ⟨_, h1⟩; exact absurd hxb hnb; exact h1
      have hsum_ge : 13 ≤ ∑ v ∈ P1, (4 - d3 v) := by
        rw [← add_sum_erase P1 (fun v => 4 - d3 v) hxP]
        have hrest : 2 * (P1.erase x).card ≤ ∑ v ∈ P1.erase x, (4 - d3 v) := by
          calc 2 * (P1.erase x).card = ∑ _v ∈ P1.erase x, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ P1.erase x, (4 - d3 v) := sum_le_sum fun v hv => hP1_def_ge2 v (mem_erase.mp hv).2
        rw [card_erase_of_mem hxP] at hrest; omega
      have := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ P1); omega
    · rw [not_nonempty_iff_eq_empty] at hne
      have hdisj : Disjoint P1 b₁ := Finset.disjoint_iff_inter_eq_empty.mpr (by rw [inter_comm]; exact hne)
      have hsum_P1 : 12 ≤ ∑ v ∈ P1, (4 - d3 v) := by
        calc 12 ≤ 2 * P1.card := by omega
          _ = ∑ _v ∈ P1, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ P1, (4 - d3 v) := sum_le_sum hP1_def_ge2
      have hun := sum_union hdisj (f := fun v => 4 - d3 v)
      have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (P1 ∪ b₁))
      omega
  -- Enumerate the 5 colors ≠ cstar and sort by w_raw:
  have h5card : (univ.erase cstar : Finset (Fin 6)).card = 5 := by
    rw [card_erase_of_mem (mem_univ cstar), card_univ, Fintype.card_fin]
  let e5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h5card] : Fintype.card ↑(univ.erase cstar) = 5)
  let cols_init : Fin 5 → Fin 6 := fun j => (e5.symm j).1
  let w_raw (c : Fin 6) : ℕ :=
    ∑ v ∈ P1, if v ∉ b₁ ∧ v ∈ S c then (if d3 v = 1 then 8 else if d3 v = 2 then 1 else 0) else 0
  obtain ⟨eC, heC_mono⟩ := exists_monotone_perm 5 (fun j => w_raw (cols_init j))
  let cols0 : Fin 5 → Fin 6 := fun j => cols_init (eC j)
  have hcols0_inj : Function.Injective cols0 := fun a b hab =>
    eC.injective (e5.symm.injective (Subtype.ext hab))
  have hcols0_ne : ∀ j : Fin 5, cols0 j ≠ cstar := fun j => (mem_erase.mp (e5.symm (eC j)).2).1
  have hcols0_surj : ∀ c : Fin 6, c ≠ cstar → ∃ j : Fin 5, cols0 j = c := fun c hne =>
    ⟨eC.symm (e5 ⟨c, mem_erase.mpr ⟨hne, mem_univ c⟩⟩), by
      dsimp only [cols0, cols_init]; rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩
  -- Code each vertex in P1:
  let u1 (v : Fin 13) : ℕ := ∑ j : Fin 5, if v ∈ S (cols0 j) then 2 ^ j.1 else 0
  let code1 (v : Fin 13) : ℕ := 64 * (d3 v + 1) + (if v ∈ b₁ then 32 else 0) + u1 v
  have hu1_eq : ∀ v : Fin 13, u1 v = ∑ j : Fin 5, if decide (v ∈ S (cols0 j)) = true then 2 ^ j.1 else 0 :=
    fun v => sum_congr rfl fun j _ => by by_cases h : v ∈ S (cols0 j) <;> simp [h]
  have hu1_lt : ∀ v : Fin 13, u1 v < 32 := fun v => by
    rw [hu1_eq v]; exact bit_sum5_lt (fun j => decide (v ∈ S (cols0 j)))
  have hu1_bit : ∀ v : Fin 13, ∀ j : Fin 5, (u1 v).testBit j.1 = decide (v ∈ S (cols0 j)) := fun v j => by
    rw [hu1_eq v]; exact bit_sum5_testBit (fun t : Fin 5 => decide (v ∈ S (cols0 t))) j
  have hu1_pop : ∀ v : Fin 13, pop6 (u1 v) = (univ.filter fun j : Fin 5 => v ∈ S (cols0 j)).card := fun v => by
    have h := pop6_eq_card5 ⟨u1 v, hu1_lt v⟩
    rw [h]; congr 1; ext j; simp [hu1_bit v j]
  have hu1_le_cols : ∀ v : Fin 13, pop6 (u1 v) ≤ (univ.filter fun c : Fin 6 => v ∈ S c).card ∧
      ((univ.filter fun c : Fin 6 => v ∈ S c).card =
        pop6 (u1 v) + (if v ∈ S cstar then 1 else 0)) := by
    intro v
    have hbij : (univ.filter fun j : Fin 5 => v ∈ S (cols0 j)).card =
        ((univ.erase cstar).filter fun c : Fin 6 => v ∈ S c).card :=
      Finset.card_bij (fun j _ => cols0 j)
        (fun j hj => mem_filter.mpr ⟨mem_erase.mpr ⟨hcols0_ne j, mem_univ _⟩, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => hcols0_inj h)
        (fun c hc => by
          obtain ⟨hcm, hvc⟩ := mem_filter.mp hc
          obtain ⟨j, rfl⟩ := hcols0_surj c (mem_erase.mp hcm).1
          exact ⟨j, mem_filter.mpr ⟨mem_univ _, hvc⟩, rfl⟩)
    have hsp : (univ.filter fun c : Fin 6 => v ∈ S c).card =
        ((univ.erase cstar).filter fun c : Fin 6 => v ∈ S c).card + (if v ∈ S cstar then 1 else 0) := by
      have heq : (univ.erase cstar).filter (fun c : Fin 6 => v ∈ S c) =
          (univ.filter fun c : Fin 6 => v ∈ S c).erase cstar := by
        ext c; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]
      rw [heq]
      by_cases hcs : v ∈ S cstar
      · have hmem_cs : cstar ∈ (univ.filter fun c : Fin 6 => v ∈ S c) := mem_filter.mpr ⟨mem_univ _, hcs⟩
        rw [if_pos hcs, card_erase_of_mem hmem_cs]
        have hpos : 1 ≤ (univ.filter fun c : Fin 6 => v ∈ S c).card := card_pos.mpr ⟨cstar, hmem_cs⟩
        omega
      · rw [if_neg hcs, erase_eq_of_notMem (by simp [hcs]), add_zero]
    rw [hu1_pop v, hbij]; omega
  -- Pad P1 to Fin 5 → Option (Fin 13) and sort descending by code:
  let eP := Fintype.equivFinOfCardEq (Fintype.card_coe P1)
  let vs_init : Fin 5 → Option (Fin 13) := fun i =>
    if hi : i.1 < P1.card then some (eP.symm ⟨i.1, hi⟩).1 else none
  let cs_init : Fin 5 → ℕ := fun i => match vs_init i with | none => 0 | some v => code1 v
  obtain ⟨eV, heV_anti⟩ := exists_antitone_perm 5 cs_init
  let vs : Fin 5 → Option (Fin 13) := fun i => vs_init (eV i)
  let cs : Fin 5 → ℕ := fun i => cs_init (eV i)
  have hvs_inj : ∀ i j : Fin 5, ∀ x : Fin 13, vs i = some x → vs j = some x → i = j := by
    intro i j x hi hj
    dsimp only [vs, vs_init] at hi hj
    split_ifs at hi with h1; split_ifs at hj with h2
    injection hi with hx1; injection hj with hx2
    have heq : (⟨(eV i).1, h1⟩ : Fin P1.card) = ⟨(eV j).1, h2⟩ :=
      eP.symm.injective (Subtype.ext (hx1.trans hx2.symm))
    exact eV.injective (Fin.ext (Fin.mk.inj heq))
  have hvs_mem : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → v ∈ P1 := by
    intro i v hv; dsimp only [vs, vs_init] at hv; split_ifs at hv with h1
    injection hv with hv'; subst hv'; exact (eP.symm ⟨(eV i).1, h1⟩).2
  have hvs_cov_P1 : ∀ v ∈ P1, ∃ i : Fin 5, vs i = some v := by
    intro v hv
    let k := eP ⟨v, hv⟩
    refine ⟨eV.symm ⟨k.1, lt_of_lt_of_le k.2 hP1_card_le5⟩, ?_⟩
    dsimp only [vs, vs_init]; rw [Equiv.apply_symm_apply, dif_pos k.2]
    congr 1; exact congrArg Subtype.val (eP.symm_apply_apply ⟨v, hv⟩)
  have hvs_cov : ∀ v : Fin 13, ((v ∉ b₁ ∧ d3 v ≤ 2) ∨ (v ∈ b₁ ∧ d3 v = 1)) → ∃ i : Fin 5, vs i = some v :=
    fun v hv => hvs_cov_P1 v (mem_filter.mpr ⟨mem_univ _, hv⟩)
  have hcs_eq : ∀ i : Fin 5, cs i = match vs i with | none => 0 | some v => code1 v := fun _ => rfl
  have hcs_ok : ∀ i : Fin 5, match vs i with
      | none => cs i = 0
      | some v => 64 ≤ cs i ∧ cs i / 64 - 1 = d3 v ∧ d3 v ≤ 2 ∧
          (cs i / 32 % 2 = 1 ↔ v ∈ b₁) ∧ (v ∈ b₁ → d3 v = 1) ∧
          ∀ j : Fin 5, v ∈ S (cols0 j) → (cs i % 32).testBit j.1 = true := by
    intro i
    cases hvi : vs i with
    | none => rw [hcs_eq, hvi]
    | some v =>
      have hvP := hvs_mem i v hvi
      have hcv : cs i = code1 v := by rw [hcs_eq, hvi]
      have hu := hu1_lt v
      have hdv : d3 v ≤ 2 ∧ (v ∈ b₁ → d3 v = 1) := by
        rcases (mem_filter.mp hvP).2 with ⟨hnb, hd⟩ | ⟨hb, hd⟩
        · exact ⟨hd, fun h => absurd h hnb⟩
        · exact ⟨by omega, fun _ => hd⟩
      have hdiv64 : code1 v / 64 = d3 v + 1 := by dsimp only [code1]; split_ifs <;> omega
      have hdiv32 : code1 v / 32 % 2 = if v ∈ b₁ then 1 else 0 := by dsimp only [code1]; split_ifs <;> omega
      have hmod32 : code1 v % 32 = u1 v := by dsimp only [code1]; split_ifs <;> omega
      rw [hcv]
      refine ⟨by dsimp only [code1]; omega, by omega, hdv.1,
        by rw [hdiv32]; split_ifs with hb <;> simp [hb], hdv.2, fun j hj => ?_⟩
      rw [hmod32, hu1_bit v j, decide_eq_true hj]
  -- Every cs i is in tbl1:
  have hjs_ex : ∀ i : Fin 5, ∃ j : Fin 24, tbl1 j.1 = cs i := by
    intro i
    cases hvi : vs i with
    | none =>
      have h0 : cs i = 0 := by rw [hcs_eq, hvi]
      exact ⟨0, by rw [h0]; decide⟩
    | some v =>
      have hvP := hvs_mem i v hvi
      have hcv : cs i = code1 v := by rw [hcs_eq, hvi]
      have hu := hu1_lt v
      have hlt256 : cs i < 256 := by
        rw [hcv]; dsimp only [code1]
        rcases (mem_filter.mp hvP).2 with ⟨_, hd⟩ | ⟨_, hd⟩ <;> split_ifs <;> omega
      refine tbl1_complete ⟨cs i, hlt256⟩ ?_
      have hdiv64 : cs i / 64 = d3 v + 1 := by rw [hcv]; dsimp only [code1]; split_ifs <;> omega
      have hdiv32 : cs i / 32 % 2 = if v ∈ b₁ then 1 else 0 := by rw [hcv]; dsimp only [code1]; split_ifs <;> omega
      have hmod32 : cs i % 32 = u1 v := by rw [hcv]; dsimp only [code1]; split_ifs <;> omega
      have hcol_v := hcol_card_eq v
      have hpop_sp := hu1_le_cols v
      rcases (mem_filter.mp hvP).2 with ⟨hnb, hd⟩ | ⟨hb, hd⟩
      · rw [hT_deg_out v hnb] at hcol_v
        have hpop_eq : d3 v = pop6 (u1 v) + (if v ∈ S cstar then 1 else 0) := hcol_v.symm.trans hpop_sp.2
        interval_cases hdv : d3 v
        · have hu0 : u1 v = 0 := by
            have h0 : pop6 (u1 v) = 0 := by omega
            have hcard0 : (univ.filter fun j : Fin 5 => v ∈ S (cols0 j)).card = 0 := by rw [← hu1_pop v, h0]
            rw [card_eq_zero] at hcard0
            exact sum_eq_zero fun j _ => if_neg fun h => by
              have : j ∈ univ.filter (fun j : Fin 5 => v ∈ S (cols0 j)) := mem_filter.mpr ⟨mem_univ _, h⟩
              rw [hcard0] at this; exact notMem_empty _ this
          right; left; change cs i = 64; rw [hcv]; dsimp only [code1]; rw [hdv, if_neg hnb, hu0]
        · right; right; right; left
          refine ⟨by omega, by rw [hdiv32, if_neg hnb], by rw [hmod32]; omega⟩
        · right; right; right; right
          refine ⟨by omega, by rw [hdiv32, if_neg hnb], by rw [hmod32]; split_ifs at hpop_eq <;> omega,
            by rw [hmod32]; omega⟩
      · rw [hT_deg_in v hb, hd] at hcol_v
        have hu0 : u1 v = 0 := by
          have h0 : pop6 (u1 v) = 0 := by omega
          have hcard0 : (univ.filter fun j : Fin 5 => v ∈ S (cols0 j)).card = 0 := by rw [← hu1_pop v, h0]
          rw [card_eq_zero] at hcard0
          exact sum_eq_zero fun j _ => if_neg fun h => by
            have : j ∈ univ.filter (fun j : Fin 5 => v ∈ S (cols0 j)) := mem_filter.mpr ⟨mem_univ _, h⟩
            rw [hcard0] at this; exact notMem_empty _ this
        right; right; left; change cs i = 160; rw [hcv]; dsimp only [code1]; rw [hd, if_pos hb, hu0]
  let js : Fin 5 → Fin 24 := fun i => (hjs_ex i).choose
  have hjs_tbl : ∀ i : Fin 5, tbl1 (js i).1 = cs i := fun i => (hjs_ex i).choose_spec
  have hjs_anti : ∀ a b : Fin 5, a ≤ b → (js b).1 ≤ (js a).1 := fun a b hab => by
    rw [← tbl1_mono, hjs_tbl b, hjs_tbl a]; exact heV_anti a b hab
  -- Sum over Fin 5 of any function vanishing on none equals sum over P1:
  have hsum_P1 : ∀ (f : Fin 13 → ℕ),
      ∑ i : Fin 5, (match vs i with | none => 0 | some v => f v) = ∑ v ∈ P1, f v := by
    intro f
    have hsplit : ∑ i : Fin 5, (match vs i with | none => 0 | some v => f v) =
        ∑ i ∈ univ.filter (fun i : Fin 5 => (vs i).isSome), (match vs i with | none => 0 | some v => f v) := by
      rw [← sum_filter_add_sum_filter_not univ (fun i : Fin 5 => (vs i).isSome)]
      have h0 : ∑ i ∈ univ.filter (fun i : Fin 5 => ¬(vs i).isSome),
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
        obtain ⟨i, hi⟩ := hvs_cov_P1 v hv
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [hi]; rfl⟩, by simp [hi]⟩)
      (fun i hi => by
        cases hvi : vs i with
        | none => exfalso; have := (mem_filter.mp hi).2; rw [hvi] at this; simp at this
        | some v => simp [hvi])
  -- Check tot = cost1 (cs 0) + ... + cost1 (cs 4) = ∑ v ∈ P1, (4 - d3 v):
  have hcost_i : ∀ i : Fin 5, cost1 (cs i) = match vs i with | none => 0 | some v => 4 - d3 v := by
    intro i
    cases hvi : vs i with
    | none =>
      have h0 : cs i = 0 := by rw [hcs_eq, hvi]
      simp [cost1, h0]
    | some v =>
      have hc := hcs_ok i; rw [hvi] at hc
      have hge := hc.1; have hdiv := hc.2.1; have hdle := hc.2.2.1
      change cost1 (cs i) = 4 - d3 v
      dsimp only [cost1]; rw [if_neg (by omega), ← hdiv]; omega
  have htot_eq : cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4) =
      ∑ v ∈ P1, (4 - d3 v) := by
    have h5 : cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4) =
        ∑ i : Fin 5, cost1 (cs i) := by rw [Fin.sum_univ_five]
    rw [h5, sum_congr rfl fun i _ => hcost_i i, hsum_P1]
  have htot_le12 : cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4) ≤ 12 := by
    rw [htot_eq]; exact (sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ P1)).trans (le_of_eq hsum_def)
  -- Close tot = 0 immediately via good1P_all_zero:
  by_cases htot0 : cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4) = 0
  · have hall0 : ∀ i : Fin 5, cs i = 0 := fun i => by
      have hc0 : cost1 (cs i) = 0 := by
        fin_cases i
        · change cost1 (cs 0) = 0; omega
        · change cost1 (cs 1) = 0; omega
        · change cost1 (cs 2) = 0; omega
        · change cost1 (cs 3) = 0; omega
        · change cost1 (cs 4) = 0; omega
      cases hvi : vs i with
      | none => rw [hcs_eq, hvi]
      | some v =>
        have hc := hcs_ok i; rw [hvi] at hc
        have hdle := hc.2.2.1
        rw [hcost_i i, hvi] at hc0; change 4 - d3 v = 0 at hc0; omega
    exact good1P_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 cstar hdisj_star
      cols0 hcols0_inj hcols0_ne vs hvs_inj hvs_cov cs (fun _ => 0) (fun _ => 0) hcs_ok
      (fun _ => by decide) (fun _ _ _ _ h => by simp at h) 5 0 (Or.inl rfl)
      (by rw [hall0 0, hall0 1, hall0 2, hall0 3, hall0 4]; exact good1P_all_zero)
  -- Prove rw1Mono W = true:
  have hrw_mono : rw1Mono (rw1E (js 0).1 + rw1E (js 1).1 + rw1E (js 2).1 + rw1E (js 3).1 + rw1E (js 4).1) = true := by
    have hfield : ∀ col : Fin 5,
        (rw1E (js 0).1 + rw1E (js 1).1 + rw1E (js 2).1 + rw1E (js 3).1 + rw1E (js 4).1) / 64 ^ col.1 % 64 =
        w_raw (cols0 col) := by
      intro col
      have hsum5 : rw1E (js 0).1 + rw1E (js 1).1 + rw1E (js 2).1 + rw1E (js 3).1 + rw1E (js 4).1 =
          ∑ i : Fin 5, rw1E (js i).1 := (Fin.sum_univ_five (fun i : Fin 5 => rw1E (js i).1)).symm
      rw [hsum5]
      have hnc : ∀ q : ℕ, ∑ i : Fin 5, (rw1E (js i).1 / 64 ^ q % 64) < 64 := by
        intro q
        by_cases hq : q < 5
        · have hle : ∀ i : Fin 5, rw1E (js i).1 / 64 ^ q % 64 ≤ 8 := fun i => by
            have hs := rw1E_spec (js i) ⟨q, hq⟩; dsimp only at hs; rw [hs]; split_ifs <;> omega
          have := sum_le_sum fun i (_ : i ∈ univ) => hle i
          rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this; omega
        · have h0 : ∀ i : Fin 5, rw1E (js i).1 / 64 ^ q % 64 = 0 := fun i => by
            have hlt : rw1E (js i).1 < 64 ^ 5 := by dsimp only [rw1E]; omega
            have hge : 64 ^ 5 ≤ 64 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
            rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hge), Nat.zero_mod]
          rw [sum_eq_zero fun i _ => h0 i]; omega
      rw [base_sum_no_carry 64 (by omega) (fun i => rw1E (js i).1) hnc col.1]
      have hterm : ∀ i : Fin 5, rw1E (js i).1 / 64 ^ col.1 % 64 =
          match vs i with
          | none => 0
          | some v => if v ∉ b₁ ∧ v ∈ S (cols0 col) then (if d3 v = 1 then 8 else if d3 v = 2 then 1 else 0) else 0 := by
        intro i
        rw [rw1E_spec (js i) col, hjs_tbl i]
        cases hvi : vs i with
        | none =>
          have h0 : cs i = 0 := by rw [hcs_eq, hvi]
          simp [h0]
        | some v =>
          have hcv : cs i = code1 v := by rw [hcs_eq, hvi]
          have hu := hu1_lt v
          have hdiv64 : cs i / 64 = d3 v + 1 := by rw [hcv]; dsimp only [code1]; split_ifs <;> omega
          have hdiv32 : cs i / 32 % 2 = if v ∈ b₁ then 1 else 0 := by rw [hcv]; dsimp only [code1]; split_ifs <;> omega
          have hmod32 : cs i % 32 = u1 v := by rw [hcv]; dsimp only [code1]; split_ifs <;> omega
          rw [hdiv64, hdiv32, hmod32, hu1_bit v col]
          by_cases hvb : v ∈ b₁ <;> by_cases hvS : v ∈ S (cols0 col)
          · simp [hvb, hvS]
          · simp [hvb, hvS]
          · simp only [hvb, ↓reduceIte, hvS, decide_true, and_self, not_false_eq_true]
            by_cases h1 : d3 v = 1
            · rw [if_pos (by omega), if_pos h1]
            · rw [if_neg (by omega), if_neg h1]
              by_cases h2 : d3 v = 2
              · rw [if_pos (by omega), if_pos h2]
              · rw [if_neg (by omega), if_neg h2]
          · simp [hvb, hvS]
      rw [sum_congr rfl fun i _ => hterm i, hsum_P1]
    have h01 := heC_mono 0 1 (by decide)
    have h12 := heC_mono 1 2 (by decide)
    have h23 := heC_mono 2 3 (by decide)
    have h34 := heC_mono 3 4 (by decide)
    have hf0 := hfield 0; have hf1 := hfield 1; have hf2 := hfield 2; have hf3 := hfield 3; have hf4 := hfield 4
    dsimp only [rw1Mono, cols0] at hf0 hf1 hf2 hf3 hf4 ⊢
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, Nat.div_one, pow_one] at hf0 hf1
    change _ / 4096 % 64 = _ at hf2
    change _ / 262144 % 64 = _ at hf3
    change _ / 16777216 % 64 = _ at hf4
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  -- Prove the remaining feasibility bounds for chk1Tuple:
  have hninb_zero_tot : cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 160 = 0 →
      cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4) ≤ 10 := by
    intro h0
    have hdisj : Disjoint P1 b₁ := by
      rw [Finset.disjoint_left]; intro v hvP hvb
      have hd1 : d3 v = 1 := by rcases (mem_filter.mp hvP).2 with ⟨hnb, _⟩ | ⟨_, h1⟩; exact absurd hvb hnb; exact h1
      obtain ⟨i, hi⟩ := hvs_cov_P1 v hvP
      have hc := hcs_ok i; rw [hi] at hc
      have h160 : cs i = 160 := by
        have hcv : cs i = code1 v := by rw [hcs_eq, hi]
        have hcol_v := hcol_card_eq v; rw [hT_deg_in v hvb, hd1] at hcol_v
        have hpop0 : pop6 (u1 v) = 0 := by have := (hu1_le_cols v).1; omega
        have hu0 : u1 v = 0 := by
          have hcard0 : (univ.filter fun j : Fin 5 => v ∈ S (cols0 j)).card = 0 := by rw [← hu1_pop v, hpop0]
          rw [card_eq_zero] at hcard0
          exact sum_eq_zero fun j _ => if_neg fun h => by
            have : j ∈ univ.filter (fun j : Fin 5 => v ∈ S (cols0 j)) := mem_filter.mpr ⟨mem_univ _, h⟩
            rw [hcard0] at this; exact notMem_empty _ this
        rw [hcv]; dsimp only [code1]; rw [hd1, if_pos hvb, hu0]
      dsimp only [cnt1Eq] at h0
      fin_cases i
      · change cs 0 = 160 at h160; simp [h160] at h0
      · change cs 1 = 160 at h160; simp [h160] at h0
      · change cs 2 = 160 at h160; simp [h160] at h0
      · change cs 3 = 160 at h160; simp [h160] at h0
      · change cs 4 = 160 at h160; simp [h160] at h0
    rw [htot_eq]
    have hun := sum_union hdisj (f := fun v => 4 - d3 v)
    have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (P1 ∪ b₁))
    omega
  have hn0_le1 : cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 64 ≤ 1 := by
    have hcnt : cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 64 =
        (univ.filter fun i : Fin 5 => cs i = 64).card := by
      rw [card_filter, Fin.sum_univ_five]; rfl
    rw [hcnt]
    have hsub : (univ.filter fun i : Fin 5 => cs i = 64).card ≤ (univ \ L3.biUnion id).card := by
      refine Finset.card_le_card_of_injOn (fun i => (vs i).getD 0) ?_ ?_
      · intro i hi
        have h64 : cs i = 64 := (mem_filter.mp hi).2
        cases hvi : vs i with
        | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; omega
        | some v =>
          have hc := hcs_ok i; rw [hvi, h64] at hc
          have hd0 : d3 v = 0 := by have := hc.2.1; omega
          change (vs i).getD 0 ∈ univ \ L3.biUnion id
          rw [hvi]; simp only [Option.getD_some, mem_sdiff, mem_univ, true_and, mem_biUnion, id_eq]
          rintro ⟨B, hBL3, hvB⟩
          have hpos : 1 ≤ d3 v := card_pos.mpr ⟨B, mem_filter.mpr ⟨hBL3, hvB⟩⟩
          omega
      · intro a ha b hb hab
        have ha64 : cs a = 64 := (mem_filter.mp ha).2
        have hb64 : cs b = 64 := (mem_filter.mp hb).2
        cases hva : vs a with
        | none => have h0 := hcs_eq a; rw [hva] at h0; dsimp only at h0; omega
        | some va =>
          cases hvb : vs b with
          | none => have h0 := hcs_eq b; rw [hvb] at h0; dsimp only at h0; omega
          | some vb =>
            dsimp only at hab; rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
            exact hvs_inj a b va hva hvb
    have hsd : (univ \ L3.biUnion id).card ≤ 1 := by
      have hW12' : 12 ≤ (L3.biUnion id).card := hW12
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
    exact hsub.trans hsd
  have hninb_le4 : cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 160 ≤ 4 := by
    have hcnt : cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 160 =
        (univ.filter fun i : Fin 5 => cs i = 160).card := by
      rw [card_filter, Fin.sum_univ_five]; rfl
    rw [hcnt, ← hb₁4]
    refine Finset.card_le_card_of_injOn (fun i => (vs i).getD 0) ?_ ?_
    · intro i hi
      have h160 : cs i = 160 := (mem_filter.mp hi).2
      cases hvi : vs i with
      | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; omega
      | some v =>
        have hc := hcs_ok i; rw [hvi, h160] at hc
        dsimp only; rw [hvi]; simp only [Option.getD_some]; exact hc.2.2.2.1.mp (by decide)
    · intro a ha b hb hab
      have ha160 : cs a = 160 := (mem_filter.mp ha).2
      have hb160 : cs b = 160 := (mem_filter.mp hb).2
      cases hva : vs a with
      | none => have h0 := hcs_eq a; rw [hva] at h0; dsimp only at h0; omega
      | some va =>
        cases hvb : vs b with
        | none => have h0 := hcs_eq b; rw [hvb] at h0; dsimp only at h0; omega
        | some vb =>
          dsimp only at hab; rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
          exact hvs_inj a b va hva hvb
  have hnw3_le3 : isW3_1 (cs 0) + isW3_1 (cs 1) + isW3_1 (cs 2) + isW3_1 (cs 3) + isW3_1 (cs 4) ≤ 3 := by
    have hcnt : isW3_1 (cs 0) + isW3_1 (cs 1) + isW3_1 (cs 2) + isW3_1 (cs 3) + isW3_1 (cs 4) =
        (univ.filter fun i : Fin 5 => isW3_1 (cs i) = 1).card := by
      rw [card_filter, Fin.sum_univ_five]
      have h01 : ∀ c : ℕ, isW3_1 c = if isW3_1 c = 1 then 1 else 0 := fun c => by
        dsimp only [isW3_1]; split_ifs <;> omega
      simp_rw [← h01]
    rw [hcnt]
    have hsub : (univ.filter fun i : Fin 5 => isW3_1 (cs i) = 1).card ≤ (univ \ (b₁ ∪ S cstar)).card := by
      refine Finset.card_le_card_of_injOn (fun i => (vs i).getD 0) ?_ ?_
      · intro i hi
        have hw1 : isW3_1 (cs i) = 1 := (mem_filter.mp hi).2
        cases hvi : vs i with
        | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; simp [isW3_1, h0] at hw1
        | some v =>
          have hcv : cs i = code1 v := by rw [hcs_eq, hvi]
          have hc := hcs_ok i; rw [hvi] at hc
          have hne0 : cs i ≠ 0 := by have := hc.1; omega
          have hnotb : v ∉ b₁ := fun hb => by
            have h32 := hc.2.2.2.1.mpr hb
            dsimp only [isW3_1] at hw1; rw [if_neg hne0, if_pos h32] at hw1; omega
          have h32 : cs i / 32 % 2 ≠ 1 := fun h => hnotb (hc.2.2.2.1.mp h)
          dsimp only [isW3_1] at hw1; rw [if_neg hne0, if_neg h32] at hw1
          have hpop : pop6 (cs i % 32) = cs i / 64 - 1 := by
            by_contra hne; rw [if_neg hne] at hw1; omega
          have hmod32 : cs i % 32 = u1 v := by rw [hcv]; dsimp only [code1]; have := hu1_lt v; split_ifs <;> omega
          rw [hmod32, hc.2.1] at hpop
          have hcol_v := hcol_card_eq v; rw [hT_deg_out v hnotb] at hcol_v
          have hsp := (hu1_le_cols v).2
          have hnotcs : v ∉ S cstar := fun hcs => by rw [if_pos hcs] at hsp; omega
          change (vs i).getD 0 ∈ univ \ (b₁ ∪ S cstar)
          rw [hvi]; simp only [Option.getD_some, mem_sdiff, mem_univ, true_and, mem_union, not_or]
          exact ⟨hnotb, hnotcs⟩
      · intro a ha b hb hab
        have hwa : isW3_1 (cs a) = 1 := (mem_filter.mp ha).2
        have hwb : isW3_1 (cs b) = 1 := (mem_filter.mp hb).2
        cases hva : vs a with
        | none => have h0 := hcs_eq a; rw [hva] at h0; dsimp only at h0; simp [isW3_1, h0] at hwa
        | some va =>
          cases hvb : vs b with
          | none => have h0 := hcs_eq b; rw [hvb] at h0; dsimp only at h0; simp [isW3_1, h0] at hwb
          | some vb =>
            dsimp only at hab; rw [hva, hvb] at hab; simp only [Option.getD_some] at hab; subst hab
            exact hvs_inj a b va hva hvb
    have hsd : (univ \ (b₁ ∪ S cstar)).card = 3 := by
      rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, card_union_of_disjoint hdisj_star, hb₁4, hS6 cstar]
    omega
  -- Apply chk1All_ok!
  have hall := chk1All_ok.2
  have h0 := allLt_true hall (js 0).1 (js 0).2
  simp only [forceB_eq, hjs_tbl 0] at h0
  have h1 := allLt_true h0 (js 1).1 (Nat.lt_succ_of_le (hjs_anti 0 1 (by decide)))
  simp only [forceB_eq, hjs_tbl 1] at h1
  have hskip1 : Nat.ble 13 (cost1 (cs 0) + cost1 (cs 1)) = false := nat_ble_false (by omega)
  simp only [skipIf, hskip1, cond_false] at h1
  have h2 := allLt_true h1 (js 2).1 (Nat.lt_succ_of_le (hjs_anti 1 2 (by decide)))
  simp only [forceB_eq, hjs_tbl 2] at h2
  have hskip2 : Nat.ble 13 (cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2)) = false := nat_ble_false (by omega)
  simp only [skipIf, hskip2, cond_false] at h2
  have h3 := allLt_true h2 (js 3).1 (Nat.lt_succ_of_le (hjs_anti 2 3 (by decide)))
  simp only [forceB_eq, hjs_tbl 3] at h3
  have hskip3 : Nat.ble 13 (cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3)) = false := nat_ble_false (by omega)
  simp only [skipIf, hskip3, cond_false] at h3
  have h4 := allLt_true h3 (js 4).1 (Nat.lt_succ_of_le (hjs_anti 3 4 (by decide)))
  simp only [chk1Tuple, forceB_eq, hrw_mono, Bool.not_true, skipIf, cond_false,
    hjs_tbl 0, hjs_tbl 1, hjs_tbl 2, hjs_tbl 3, hjs_tbl 4] at h4
  have hskip4 : (Nat.beq (cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4)) 0 ||
      Nat.ble 13 (cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4)) ||
      (Nat.beq (cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 160) 0 &&
        Nat.ble 11 (cost1 (cs 0) + cost1 (cs 1) + cost1 (cs 2) + cost1 (cs 3) + cost1 (cs 4))) ||
      Nat.ble 2 (cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 64) ||
      Nat.ble 5 (cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 160) ||
      Nat.ble 4 (isW3_1 (cs 0) + isW3_1 (cs 1) + isW3_1 (cs 2) + isW3_1 (cs 3) + isW3_1 (cs 4))) = false := by
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    refine ⟨⟨⟨⟨⟨nat_beq_false htot0, nat_ble_false (by omega)⟩, ?_⟩, nat_ble_false (by omega)⟩, nat_ble_false (by omega)⟩, nat_ble_false (by omega)⟩
    by_cases hninb0 : cnt1Eq (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) 160 = 0
    · right; exact nat_ble_false (by have := hninb_zero_tot hninb0; omega)
    · left; exact nat_beq_false hninb0
  rw [hskip4, cond_false, Bool.or_eq_true] at h4
  rcases h4 with hok | hexcept
  · exact chk1S_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 cstar hdisj_star
      cols0 hcols0_inj hcols0_ne vs hvs_inj hvs_cov cs (fun _ => 0) hcs_ok
      (fun _ => by decide) (fun _ _ _ _ h => by simp at h) 3 (by decide) hok
  -- Helper: extract vs i = some v when cs i ≥ 64, and vs i = none when cs i = 0
  have hsome_of : ∀ i : Fin 5, 64 ≤ cs i → ∃ v : Fin 13, vs i = some v := fun i hge => by
    cases hvi : vs i with
    | none => have h0 := hcs_eq i; rw [hvi] at h0; dsimp only at h0; omega
    | some v => exact ⟨v, rfl⟩
  have hnone_of : ∀ i : Fin 5, cs i = 0 → vs i = none := fun i h0 => by
    cases hvi : vs i with
    | none => rfl
    | some v => have hc := hcs_ok i; rw [hvi] at hc; have := hc.1; omega
  -- Helper: from code1 v = 144 (d3=1, inb=0, u=16), v ∉ b₁, d3 v = 1, v ∈ S (cols0 4), ∀ c ≠ cols0 4, v ∉ S c
  have h144_info : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → cs i = 144 →
      v ∉ b₁ ∧ d3 v = 1 ∧ v ∈ S (cols0 4) ∧ ∀ c : Fin 6, c ≠ cols0 4 → v ∉ S c := by
    intro i v hvi h144
    have hcv : cs i = code1 v := by rw [hcs_eq, hvi]
    have hc := hcs_ok i; rw [hvi, h144] at hc
    have hnb : v ∉ b₁ := fun hb => by have := hc.2.2.2.1.mpr hb; omega
    have hd1 : d3 v = 1 := by have := hc.2.1; omega
    have hu16 : u1 v = 16 := by rw [h144] at hcv; dsimp only [code1] at hcv; rw [hd1, if_neg hnb] at hcv; omega
    have hv4 : v ∈ S (cols0 4) := by
      have hb := hu1_bit v 4; rw [hu16] at hb
      exact of_decide_eq_true (by rw [← hb]; decide)
    have hnot_other : ∀ c : Fin 6, c ≠ cols0 4 → v ∉ S c := fun c hne hvc => by
      have hcol1 : (univ.filter fun c' : Fin 6 => v ∈ S c').card = 1 := by
        rw [hcol_card_eq v, hT_deg_out v hnb, hd1]
      have hsub : ({c, cols0 4} : Finset (Fin 6)) ⊆ univ.filter fun c' : Fin 6 => v ∈ S c' := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
      have := card_le_card hsub; rw [card_pair hne] at this; omega
    exact ⟨hnb, hd1, hv4, hnot_other⟩
  -- Helper: E2 closure for [144,144,144,0,0] and [160,144,144,144,0]
  have hclose_E2 : ∀ (i1 i2 i3 : Fin 5), i1 ≠ i2 → i1 ≠ i3 → i2 ≠ i3 →
      cs i1 = 144 → cs i2 = 144 → cs i3 = 144 →
      (∀ i : Fin 5, i ≠ i1 → i ≠ i2 → i ≠ i3 → cs i = 0 ∨ cs i = 160) → False := by
    intro i1 i2 i3 h12i h13i h23i hs1 hs2 hs3 hoth
    obtain ⟨v1, hv1⟩ := hsome_of i1 (by omega)
    obtain ⟨v2, hv2⟩ := hsome_of i2 (by omega)
    obtain ⟨v3, hv3⟩ := hsome_of i3 (by omega)
    have h12 : v1 ≠ v2 := fun h => h12i (hvs_inj i1 i2 v1 hv1 (h ▸ hv2))
    have h13 : v1 ≠ v3 := fun h => h13i (hvs_inj i1 i3 v1 hv1 (h ▸ hv3))
    have h23 : v2 ≠ v3 := fun h => h23i (hvs_inj i2 i3 v2 hv2 (h ▸ hv3))
    obtain ⟨h1b, hd1, h1S4, h1not⟩ := h144_info i1 v1 hv1 hs1
    obtain ⟨h2b, hd2, h2S4, h2not⟩ := h144_info i2 v2 hv2 hs2
    obtain ⟨h3b, hd3, h3S4, h3not⟩ := h144_info i3 v3 hv3 hs3
    let U : Finset (Fin 13) := {v1, v2, v3}
    have hU3 : U.card = 3 := by rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
    have hsumU : ∑ v ∈ U, (4 - d3 v) = 9 := by
      have h3 : ∑ v ∈ U, (4 - d3 v) = ∑ _v ∈ U, 3 := sum_congr rfl fun v hv => by
        simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> omega
      rw [h3, sum_const, hU3]; decide
    have huniq_b : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ → d3 x ≤ 2 → d3 y ≤ 2 → x = y := by
      intro x y hxb hyb hxd hyd
      by_contra hne
      have hxU : x ∉ U := by simp only [U, mem_insert, mem_singleton, not_or]; exact ⟨fun h => h1b (h ▸ hxb), fun h => h2b (h ▸ hxb), fun h => h3b (h ▸ hxb)⟩
      have hyU : y ∉ U := by simp only [U, mem_insert, mem_singleton, not_or]; exact ⟨fun h => h1b (h ▸ hyb), fun h => h2b (h ▸ hyb), fun h => h3b (h ▸ hyb)⟩
      have hsub : insert x (insert y U) ⊆ univ := subset_univ _
      have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) hsub
      rw [sum_insert (by simp [hne, hxU]), sum_insert hyU, hsumU] at hle; omega
    obtain ⟨vh, hvhU, ch, hch_ne, hhit_h⟩ := hit_of_3_d1_same_col L T hlin b₁ hb₁L hb₁4 hb3 hT c3 hc3 hcol2 hno_iso
      (fun x y hx hy hxd hyd => huniq_b x y hx hy (le_of_eq hxd) (le_of_eq hyd))
      (cols0 4) U (by omega)
      (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
      (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
      (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> assumption)
    have hrest : ∀ v : Fin 13, v ≠ v1 → v ≠ v2 → v ≠ v3 → d3 v ≤ 2 → v ∈ b₁ := by
      intro v hne1 hne2 hne3 hdv
      by_contra hnb
      obtain ⟨i, hi⟩ := hvs_cov v (Or.inl ⟨hnb, hdv⟩)
      have hi1 : i ≠ i1 := fun h => hne1 (Option.some.inj (hi.symm.trans (h ▸ hv1)))
      have hi2 : i ≠ i2 := fun h => hne2 (Option.some.inj (hi.symm.trans (h ▸ hv2)))
      have hi3 : i ≠ i3 := fun h => hne3 (Option.some.inj (hi.symm.trans (h ▸ hv3)))
      have hci := hoth i hi1 hi2 hi3
      have hok := hcs_ok i; rw [hi] at hok
      rcases hci with h0 | h160
      · have := hok.1; omega
      · exact hnb (hok.2.2.2.1.mp (by rw [h160]))
    simp only [U, mem_insert, mem_singleton] at hvhU
    rcases hvhU with rfl | rfl | rfl
    · exact close_c1_E2 L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hd4 hMcore c3 hc3 hcol2 hS6
        cstar (cols0 4) ch (hcols0_ne 4) hch_ne hdisj_star v2 v3 vh h23 h12.symm h13.symm
        h2b h3b h1b hd2 hd3 hd1 h2not h3not h1not hhit_h
        (fun v h2 h3 h1 => hrest v h1 h2 h3) huniq_b
    · exact close_c1_E2 L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hd4 hMcore c3 hc3 hcol2 hS6
        cstar (cols0 4) ch (hcols0_ne 4) hch_ne hdisj_star v1 v3 vh h13 h12 h23.symm
        h1b h3b h2b hd1 hd3 hd2 h1not h3not h2not hhit_h
        (fun v h1 h3 h2 => hrest v h1 h2 h3) huniq_b
    · exact close_c1_E2 L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hd4 hMcore c3 hc3 hcol2 hS6
        cstar (cols0 4) ch (hcols0_ne 4) hch_ne hdisj_star v1 v2 vh h12 h13 h23
        h1b h2b h3b hd1 hd2 hd3 h1not h2not h3not hhit_h hrest huniq_b
  -- Helper: extract 5 vertices of d3 = 2, ∉ b₁ for the 8 E3 tuples (all cs i ∈ {200, 208, 210, 212, 216})
  have hE3_setup : (∀ i : Fin 5, cs i ∈ ({200, 208, 210, 212, 216} : Finset ℕ)) →
      ∃ (vv : Fin 5 → Fin 13),
        (∀ i, vs i = some (vv i)) ∧
        Function.Injective vv ∧
        (∀ i, vv i ∉ b₁ ∧ d3 (vv i) = 2 ∧ u1 (vv i) = cs i % 32) ∧
        (∀ w : Fin 13, w ∉ b₁ → 2 ≤ d3 w) ∧
        (∀ w : Fin 13, w ∉ P1 → (w ∉ b₁ ∧ 3 ≤ d3 w) ∨ (w ∈ b₁ ∧ 2 ≤ d3 w)) ∧
        (∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ → d3 x = 2 → d3 y = 2 → x = y) := by
    intro hmem5
    have hexv : ∀ i : Fin 5, ∃ v : Fin 13, vs i = some v := fun i =>
      hsome_of i (by have hm := hmem5 i; simp only [mem_insert, mem_singleton] at hm; rcases hm with h | h | h | h | h <;> omega)
    let vv : Fin 5 → Fin 13 := fun i => (hexv i).choose
    have hvv_eq : ∀ i, vs i = some (vv i) := fun i => (hexv i).choose_spec
    have hvv_inj : Function.Injective vv := fun a b hab => hvs_inj a b (vv a) (hvv_eq a) (hab ▸ hvv_eq b)
    have hvv_info : ∀ i, vv i ∉ b₁ ∧ d3 (vv i) = 2 ∧ u1 (vv i) = cs i % 32 := fun i => by
      have hc := hcs_ok i; rw [hvv_eq i] at hc
      have hm := hmem5 i; simp only [mem_insert, mem_singleton] at hm
      have hnb : vv i ∉ b₁ := fun hb => by
        have h32 := hc.2.2.2.1.mpr hb
        rcases hm with h | h | h | h | h <;> rw [h] at h32 <;> omega
      have hd2 : d3 (vv i) = 2 := by rcases hm with h | h | h | h | h <;> rw [h] at hc <;> omega
      have hu : u1 (vv i) = cs i % 32 := by
        have hcv : cs i = code1 (vv i) := by rw [hcs_eq, hvv_eq i]
        rw [hcv]; dsimp only [code1]; have := hu1_lt (vv i); split_ifs <;> omega
      exact ⟨hnb, hd2, hu⟩
    have hP1_eq : P1 = univ.image vv := by
      ext v; simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hv; obtain ⟨i, hi⟩ := hvs_cov_P1 v hv; exact ⟨i, Option.some.inj ((hvv_eq i).symm.trans hi)⟩
      · rintro ⟨i, rfl⟩; exact hvs_mem i (vv i) (hvv_eq i)
    have hP1_sum10 : ∑ v ∈ P1, (4 - d3 v) = 10 := by
      rw [hP1_eq, sum_image (fun a _ b _ h => hvv_inj h)]
      have h2 : ∀ i : Fin 5, 4 - d3 (vv i) = 2 := fun i => by have := (hvv_info i).2.1; omega
      simp_rw [h2, sum_const, card_univ, Fintype.card_fin]; decide
    have hd2_out : ∀ w : Fin 13, w ∉ b₁ → 2 ≤ d3 w := fun w hwb => by
      by_cases hwP : w ∈ P1
      · rw [hP1_eq] at hwP; obtain ⟨i, _, rfl⟩ := mem_image.mp hwP; have := (hvv_info i).2.1; omega
      · by_contra hlt; exact hwP (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hwb, by omega⟩⟩)
    have hrest : ∀ w : Fin 13, w ∉ P1 → (w ∉ b₁ ∧ 3 ≤ d3 w) ∨ (w ∈ b₁ ∧ 2 ≤ d3 w) := fun w hwP => by
      by_cases hwb : w ∈ b₁
      · right; refine ⟨hwb, ?_⟩
        have hpos := hd3_pos_in w hwb
        by_contra hlt; exact hwP (mem_filter.mpr ⟨mem_univ _, Or.inr ⟨hwb, by omega⟩⟩)
      · left; refine ⟨hwb, ?_⟩
        by_contra hlt; exact hwP (mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hwb, by omega⟩⟩)
    have huniq_b2 : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ → d3 x = 2 → d3 y = 2 → x = y := by
      intro x y hxb hyb hxd hyd
      by_contra hne
      have hxP : x ∉ P1 := fun h => by rw [hP1_eq] at h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact (hvv_info i).1 hxb
      have hyP : y ∉ P1 := fun h => by rw [hP1_eq] at h; obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact (hvv_info i).1 hyb
      have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (insert x (insert y P1)))
      rw [sum_insert (by simp [hne, hxP]), sum_insert hyP, hP1_sum10] at hle; omega
    exact ⟨vv, hvv_eq, hvv_inj, hvv_info, hd2_out, hrest, huniq_b2⟩
  -- Helper: for any v with vv i = v, cs i = 208 → v ∈ S cstar ∩ S (cols0 4) → ∃ h < 4, 1 ≤ hit(v, cols0 h)
  have hhit_208 : ∀ (vv : Fin 5 → Fin 13), (∀ i, vs i = some (vv i)) →
      (∀ w : Fin 13, w ∉ b₁ → 2 ≤ d3 w) →
      ∀ i : Fin 5, cs i = 208 →
      ∃ h : Fin 5, h.1 < 4 ∧ 1 ≤ ((S (cols0 h)).filter fun u => ∃ B ∈ L3, vv i ∈ B ∧ u ∈ B).card := by
    intro vv hvv hd2_out i h208
    have hc := hcs_ok i; rw [hvv i, h208] at hc
    have hnb : vv i ∉ b₁ := fun hb => by have := hc.2.2.2.1.mpr hb; omega
    have hd2 : d3 (vv i) = 2 := by omega
    have hu16 : u1 (vv i) = 16 := by
      have hcv : cs i = code1 (vv i) := by rw [hcs_eq, hvv i]
      rw [h208] at hcv; dsimp only [code1] at hcv; rw [hd2, if_neg hnb] at hcv; omega
    have hv4 : vv i ∈ S (cols0 4) := by
      have hb := hu1_bit (vv i) 4; rw [hu16] at hb
      exact of_decide_eq_true (by rw [← hb]; decide)
    have hvstar : vv i ∈ S cstar := by
      have hcol := hcol_card_eq (vv i); rw [hT_deg_out (vv i) hnb, hd2] at hcol
      have hsp := (hu1_le_cols (vv i)).2
      have hpop : pop6 (u1 (vv i)) = 1 := by rw [hu16]; decide
      by_contra hns; rw [if_neg hns] at hsp; omega
    obtain ⟨c, hcs, hc4, hhit⟩ := c1_hit_of_in_cstar L T hlin b₁ hb3 hT c3 hc3 hcol2 cstar (cols0 4)
      (hcols0_ne 4) hdisj_star hd2_out (vv i) hvstar hv4
    obtain ⟨h, rfl⟩ := hcols0_surj c hcs
    have hh4 : h.1 < 4 := by have hne : h ≠ 4 := fun he => hc4 (congrArg cols0 he); omega
    refine ⟨h, hh4, ?_⟩
    convert hhit using 2; ext u; simp only [S, L3, mem_filter]
  -- Helper: close any of the 7 chk1E3One tuples!
  have hclose_E3 : chk1E3One (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) = true →
      (∀ i : Fin 5, cs i ∈ ({208, 210, 212, 216} : Finset ℕ)) →
      cs 3 = 208 → cs 4 = 208 → False := by
    intro he3 hmem4 hc3_208 hc4_208
    obtain ⟨vv, hvv_eq, hvv_inj, hvv_info, hd2_out, hrest, huniq_b2⟩ :=
      hE3_setup (fun i => by have hm := hmem4 i; simp only [mem_insert, mem_singleton] at hm ⊢; rcases hm with h | h | h | h <;> simp [h])
    obtain ⟨h3, hh3_lt, hhit3⟩ := hhit_208 vv hvv_eq hd2_out 3 hc3_208
    obtain ⟨h4, hh4_lt, hhit4⟩ := hhit_208 vv hvv_eq hd2_out 4 hc4_208
    -- Find idx3 ∈ {0, 1, 2} and hi < 4 with (2^hi) &&& (cs idx3 % 32) = 0 and 1 ≤ hit(vv idx3, cols0 hi):
    have hex_i3 : ∃ idx3 : Fin 3, ∃ hi : Fin 5, hi.1 < 4 ∧
        Nat.land (2 ^ hi.1) (cs ⟨idx3.1, by omega⟩ % 32) = 0 ∧
        1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv ⟨idx3.1, by omega⟩ ∈ B ∧ u ∈ B).card := by
      by_cases hc2_208 : cs 2 = 208
      · obtain ⟨hi, hhi_lt, hhit2⟩ := hhit_208 vv hvv_eq hd2_out 2 hc2_208
        refine ⟨2, hi, hhi_lt, ?_, hhit2⟩
        change Nat.land (2 ^ hi.1) (cs 2 % 32) = 0
        rw [hc2_208]; exact land_two_pow_eq_zero (by interval_cases hi.1 <;> decide)
      · -- cs 2 ∈ {210, 212, 216}, and cs 0 ≥ cs 1 ≥ cs 2 > 208 so all three of cs 0, cs 1, cs 2 ∈ {210, 212, 216}!
        have hc2_gt : 208 < cs 2 := by
          have hm2 := hmem4 2; simp only [mem_insert, mem_singleton] at hm2
          rcases hm2 with h2 | h2 | h2 | h2 <;> omega
        have hpop2 : ∀ k : Fin 3, pop6 (u1 (vv ⟨k.1, by omega⟩)) = 2 := fun k => by
          have hk_ge : cs 2 ≤ cs ⟨k.1, by omega⟩ := heV_anti ⟨k.1, by omega⟩ 2 (by show k.1 ≤ 2; omega)
          have hm := hmem4 ⟨k.1, by omega⟩; simp only [mem_insert, mem_singleton] at hm
          rw [(hvv_info ⟨k.1, by omega⟩).2.2]
          rcases hm with h | h | h | h <;> rw [h] at hk_ge ⊢ <;> first | decide | omega
        have hU_not_star : ∀ k : Fin 3, vv ⟨k.1, by omega⟩ ∉ S cstar := fun k hcs => by
          have hcol := hcol_card_eq (vv ⟨k.1, by omega⟩)
          rw [hT_deg_out _ (hvv_info _).1, (hvv_info _).2.1] at hcol
          have hsp := (hu1_le_cols (vv ⟨k.1, by omega⟩)).2
          rw [if_pos hcs, hpop2 k] at hsp; omega
        have hall_S4 : ∀ i : Fin 5, vv i ∈ S (cols0 4) := fun i => by
          have hm := hmem4 i; simp only [mem_insert, mem_singleton] at hm
          have hb := hu1_bit (vv i) 4; rw [(hvv_info i).2.2] at hb
          exact of_decide_eq_true (by rcases hm with h | h | h | h <;> rw [h] at hb <;> rw [← hb] <;> decide)
        let U : Finset (Fin 13) := {vv 0, vv 1, vv 2}
        have hU3 : U.card = 3 := by
          rw [card_insert_of_notMem (by simp [hvv_inj.ne (by decide : (0 : Fin 5) ≠ 1), hvv_inj.ne (by decide : (0 : Fin 5) ≠ 2)]),
              card_pair (hvv_inj.ne (by decide : (1 : Fin 5) ≠ 2))]
        have hP1_eq : P1 = univ.image vv := by
          ext v; simp only [mem_image, mem_univ, true_and]
          constructor
          · intro hv; obtain ⟨i, hi⟩ := hvs_cov_P1 v hv; exact ⟨i, Option.some.inj ((hvv_eq i).symm.trans hi)⟩
          · rintro ⟨i, rfl⟩; exact hvs_mem i (vv i) (hvv_eq i)
        obtain ⟨vh, hvhU, ch, hchs, hch4, hvh_notc, hhit_h⟩ :=
          c1_hit_of_3_in_col4 L T hlin b₁ hb₁L hb₁4 hb3 hT c3 hc3 hcol2 cstar (cols0 4) (hcols0_ne 4) hdisj_star
            U P1
            (fun v hv => by rw [hP1_eq]; simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)
            hU3
            (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> exact hall_S4 _)
            (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exact hU_not_star 0; exact hU_not_star 1; exact hU_not_star 2)
            (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨(hvv_info _).1, (hvv_info _).2.1⟩)
            hrest huniq_b2
            (Or.inl fun v hv => by rw [hP1_eq] at hv; obtain ⟨i, _, rfl⟩ := mem_image.mp hv; exact hall_S4 i)
        obtain ⟨hi, rfl⟩ := hcols0_surj ch hchs
        have hhi4 : hi.1 < 4 := by have hne : hi ≠ 4 := fun h => hch4 (congrArg cols0 h); omega
        have hbitf : ∀ i : Fin 5, vv i = vh → (cs i % 32).testBit hi.1 = false := fun i heq => by
          rw [← (hvv_info i).2.2, hu1_bit (vv i) hi, heq]; exact decide_eq_false hvh_notc
        have hhit_h' : 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vh ∈ B ∧ u ∈ B).card := by
          convert hhit_h using 2; ext u; simp only [S, L3, mem_filter]
        simp only [U, mem_insert, mem_singleton] at hvhU
        rcases hvhU with rfl | rfl | rfl
        · exact ⟨0, hi, hhi4, land_two_pow_eq_zero (hbitf 0 rfl), hhit_h'⟩
        · exact ⟨1, hi, hhi4, land_two_pow_eq_zero (hbitf 1 rfl), hhit_h'⟩
        · exact ⟨2, hi, hhi4, land_two_pow_eq_zero (hbitf 2 rfl), hhit_h'⟩
    obtain ⟨idx3, hi, hhi_lt, hland_i, hhit_i⟩ := hex_i3
    have h1 := allLt_true he3 idx3.1 idx3.2
    have h2 := allLt_true h1 h3.1 hh3_lt
    have hl3 : Nat.land (2 ^ h3.1) (cs 3 % 32) = 0 := by rw [hc3_208]; exact land_two_pow_eq_zero (by interval_cases h3.1 <;> decide)
    have hsk3 : (!(Nat.beq (Nat.land (2 ^ h3.1) (cs 3 % 32)) 0)) = false := by rw [hl3]; rfl
    simp only [skipIf, hsk3, cond_false] at h2
    have h3' := allLt_true h2 h4.1 hh4_lt
    have hl4 : Nat.land (2 ^ h4.1) (cs 4 % 32) = 0 := by rw [hc4_208]; exact land_two_pow_eq_zero (by interval_cases h4.1 <;> decide)
    have hsk4 : (!(Nat.beq (Nat.land (2 ^ h4.1) (cs 4 % 32)) 0)) = false := by rw [hl4]; rfl
    simp only [skipIf, hsk4, cond_false] at h3'
    have h4' := allLt_true h3' hi.1 hhi_lt
    have hci_eq : (if idx3.1 = 0 then cs 0 else if idx3.1 = 1 then cs 1 else cs 2) = cs ⟨idx3.1, by omega⟩ := by
      fin_cases idx3 <;> rfl
    rw [hci_eq] at h4'
    have hski : (!(Nat.beq (Nat.land (2 ^ hi.1) (cs ⟨idx3.1, by omega⟩ % 32)) 0)) = false := by rw [hland_i]; rfl
    simp only [skipIf, hski, cond_false] at h4'
    let bon : Fin 5 → ℕ := fun i =>
      if i.1 = 0 then (if idx3.1 = 0 then 2 ^ hi.1 else 0)
      else if i.1 = 1 then (if idx3.1 = 1 then 2 ^ hi.1 else 0)
      else if i.1 = 2 then (if idx3.1 = 2 then 2 ^ hi.1 else 0)
      else if i.1 = 3 then 2 ^ h3.1
      else 2 ^ h4.1
    have hbon_lt : ∀ i : Fin 5, bon i < 32 := fun i => by
      fin_cases i <;> dsimp only [bon] <;> simp only [Fin.val_mk, ite_true, ite_false, Nat.reduceEqDiff]
      · split_ifs; exact Nat.pow_lt_pow_right (by omega) (by omega : hi.1 < 5); omega
      · split_ifs; exact Nat.pow_lt_pow_right (by omega) (by omega : hi.1 < 5); omega
      · split_ifs; exact Nat.pow_lt_pow_right (by omega) (by omega : hi.1 < 5); omega
      · exact Nat.pow_lt_pow_right (by omega) (by omega : h3.1 < 5)
      · exact Nat.pow_lt_pow_right (by omega) (by omega : h4.1 < 5)
    have hbon_ok : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → ∀ j : Fin 5, (bon i).testBit j.1 = true →
        1 ≤ ((S (cols0 j)).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card := by
      intro i v hvi j hbit
      have hv_eq : v = vv i := Option.some.inj (hvi.symm.trans (hvv_eq i))
      subst hv_eq
      fin_cases i <;> dsimp only [bon] at hbit <;> simp only [Fin.val_mk, ite_true, ite_false, Nat.reduceEqDiff] at hbit
      · split_ifs at hbit with h0
        · have hj : hi = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; have hidx : (⟨idx3.1, by omega⟩ : Fin 5) = 0 := Fin.ext h0; dsimp only; change 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv 0 ∈ B ∧ u ∈ B).card; rw [← hidx]; exact hhit_i
        · simp at hbit
      · split_ifs at hbit with h1
        · have hj : hi = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; have hidx : (⟨idx3.1, by omega⟩ : Fin 5) = 1 := Fin.ext h1; dsimp only; change 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv 1 ∈ B ∧ u ∈ B).card; rw [← hidx]; exact hhit_i
        · simp at hbit
      · split_ifs at hbit with h2
        · have hj : hi = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; have hidx : (⟨idx3.1, by omega⟩ : Fin 5) = 2 := Fin.ext h2; dsimp only; change 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv 2 ∈ B ∧ u ∈ B).card; rw [← hidx]; exact hhit_i
        · simp at hbit
      · have hj : h3 = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
        subst hj; exact hhit3
      · have hj : h4 = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
        subst hj; exact hhit4
    exact chk1S_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 cstar hdisj_star
      cols0 hcols0_inj hcols0_ne vs hvs_inj hvs_cov cs bon hcs_ok hbon_lt
      (fun i v hvi j hbit => by convert hbon_ok i v hvi j hbit using 2; ext u; simp only [S, L3, mem_filter])
      10 (le_refl _) h4'
  -- Now dispatch the 11 exact exceptions in isC1Except!
  have he3_all := chk1E3All_ok.2
  simp only [chk1E3All, Bool.and_eq_true] at he3_all
  simp only [isC1Except, isTup5, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hexcept
  rcases hexcept with (((((((((⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩ |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩) |
    ⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3_⟩, hc4_⟩
  · -- FAIL #1: [144, 144, 64, 0, 0] -> close_c1_E1
    obtain ⟨v1, hv1⟩ := hsome_of 0 (by omega)
    obtain ⟨v2, hv2⟩ := hsome_of 1 (by omega)
    obtain ⟨v0, hv0⟩ := hsome_of 2 (by omega)
    have hv3n := hnone_of 3 hc3_; have hv4n := hnone_of 4 hc4_
    obtain ⟨h1b, hd1, _, h1not⟩ := h144_info 0 v1 hv1 hc0
    obtain ⟨h2b, hd2, _, h2not⟩ := h144_info 1 v2 hv2 hc1
    have hc2_ok := hcs_ok 2; rw [hv0, hc2] at hc2_ok
    have h0b : v0 ∉ b₁ := fun hb => by have := hc2_ok.2.2.2.1.mpr hb; omega
    have hd0 : d3 v0 = 0 := by omega
    have h0not : ∀ c : Fin 6, v0 ∉ S c := fun c hvc => by
      have hcol := hcol_card_eq v0; rw [hT_deg_out v0 h0b, hd0] at hcol
      have hpos : 1 ≤ (univ.filter fun c' : Fin 6 => v0 ∈ S c').card := card_pos.mpr ⟨c, mem_filter.mpr ⟨mem_univ _, hvc⟩⟩
      omega
    have h01 : v0 ≠ v1 := fun h => absurd (hvs_inj 2 0 v0 hv0 (h ▸ hv1)) (by decide)
    have h02 : v0 ≠ v2 := fun h => absurd (hvs_inj 2 1 v0 hv0 (h ▸ hv2)) (by decide)
    have h12 : v1 ≠ v2 := fun h => absurd (hvs_inj 0 1 v1 hv1 (h ▸ hv2)) (by decide)
    have hrest : ∀ v : Fin 13, v ≠ v0 → v ≠ v1 → v ≠ v2 → d3 v ≤ 2 → v ∈ b₁ ∧ d3 v = 2 := by
      intro v hne0 hne1 hne2 hdv
      have hvb : v ∈ b₁ := by
        by_contra hnb
        obtain ⟨i, hi⟩ := hvs_cov v (Or.inl ⟨hnb, hdv⟩)
        fin_cases i
        · exact hne1 (Option.some.inj (hi.symm.trans hv1))
        · exact hne2 (Option.some.inj (hi.symm.trans hv2))
        · exact hne0 (Option.some.inj (hi.symm.trans hv0))
        · change vs 3 = some v at hi; rw [hv3n] at hi; simp at hi
        · change vs 4 = some v at hi; rw [hv4n] at hi; simp at hi
      refine ⟨hvb, ?_⟩
      have hpos := hd3_pos_in v hvb
      by_contra hne
      have hd1v : d3 v = 1 := by omega
      obtain ⟨i, hi⟩ := hvs_cov v (Or.inr ⟨hvb, hd1v⟩)
      fin_cases i
      · exact hne1 (Option.some.inj (hi.symm.trans hv1))
      · exact hne2 (Option.some.inj (hi.symm.trans hv2))
      · exact hne0 (Option.some.inj (hi.symm.trans hv0))
      · change vs 3 = some v at hi; rw [hv3n] at hi; simp at hi
      · change vs 4 = some v at hi; rw [hv4n] at hi; simp at hi
    have huniq_b : ∀ x y : Fin 13, x ∈ b₁ → y ∈ b₁ → d3 x ≤ 2 → d3 y ≤ 2 → x = y := by
      intro x y hxb hyb hxd hyd
      by_contra hne
      let U : Finset (Fin 13) := {v0, v1, v2}
      have hU3 : U.card = 3 := by rw [card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
      have hsumU : ∑ v ∈ U, (4 - d3 v) = 10 := by
        rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]; omega
      have hxU : x ∉ U := by simp only [U, mem_insert, mem_singleton, not_or]; exact ⟨fun h => h0b (h ▸ hxb), fun h => h1b (h ▸ hxb), fun h => h2b (h ▸ hxb)⟩
      have hyU : y ∉ U := by simp only [U, mem_insert, mem_singleton, not_or]; exact ⟨fun h => h0b (h ▸ hyb), fun h => h1b (h ▸ hyb), fun h => h2b (h ▸ hyb)⟩
      have hle := sum_le_sum_of_subset (f := fun v => 4 - d3 v) (subset_univ (insert x (insert y U)))
      rw [sum_insert (by simp [hne, hxU]), sum_insert hyU, hsumU] at hle; omega
    exact close_c1_E1 L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 (cols0 4)
      v0 v1 v2 h01 h02 h12 h0b h1b h2b hd0 hd1 hd2 h0not h1not h2not hrest huniq_b
  · -- FAIL #2: [144, 144, 144, 0, 0] -> hclose_E2
    exact hclose_E2 0 1 2 (by decide) (by decide) (by decide) hc0 hc1 hc2 (fun i h0 h1 h2 => by
      fin_cases i; exact absurd rfl h0; exact absurd rfl h1; exact absurd rfl h2; exact Or.inl hc3_; exact Or.inl hc4_)
  · -- FAIL #3: [160, 144, 144, 144, 0] -> hclose_E2
    exact hclose_E2 1 2 3 (by decide) (by decide) (by decide) hc1 hc2 hc3_ (fun i h1 h2 h3 => by
      fin_cases i; exact Or.inr hc0; exact absurd rfl h1; exact absurd rfl h2; exact absurd rfl h3; exact Or.inl hc4_)
  · -- FAIL #4: [208, 208, 208, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.1.1.1.1.1.1)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_
  · -- FAIL #5: [216, 208, 208, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.1.1.1.1.1.2)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_
  · -- FAIL #6: [216, 212, 208, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.1.1.1.1.2)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_
  · -- FAIL #7: [216, 212, 210, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.1.1.2)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_
  · -- FAIL #8: [216, 216, 208, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.1.1.1.2)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_
  · -- FAIL #9: [216, 216, 212, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.1.2)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_
  · -- FAIL #10: [216, 216, 216, 208, 200] -> c1_hit_of_in_cstar (v3) + c1_hit_of_3_in_col4 (Or.inr) + chk1E3Ten_ok
    obtain ⟨vv, hvv_eq, hvv_inj, hvv_info, hd2_out, hrest, huniq_b2⟩ :=
      hE3_setup (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_])
    obtain ⟨h3, hh3_lt, hhit3⟩ := hhit_208 vv hvv_eq hd2_out 3 hc3_
    have hmem_bit : ∀ i : Fin 5, ∀ j : Fin 5, vv i ∈ S (cols0 j) ↔ (cs i % 32).testBit j.1 = true := fun i j => by
      have hb := hu1_bit (vv i) j; rw [(hvv_info i).2.2] at hb
      exact ⟨fun h => hb.trans (decide_eq_true h), fun h => of_decide_eq_true (hb.symm.trans h)⟩
    have hU_not_star : ∀ k : Fin 3, vv ⟨k.1, by omega⟩ ∉ S cstar := fun k hcs => by
      have hcol := hcol_card_eq (vv ⟨k.1, by omega⟩)
      rw [hT_deg_out _ (hvv_info _).1, (hvv_info _).2.1] at hcol
      have hsp := (hu1_le_cols (vv ⟨k.1, by omega⟩)).2
      have hpop : pop6 (u1 (vv ⟨k.1, by omega⟩)) = 2 := by
        rw [(hvv_info ⟨k.1, by omega⟩).2.2]
        fin_cases k <;> simp [hc0, hc1, hc2] <;> decide
      rw [if_pos hcs, hpop] at hsp; omega
    let U : Finset (Fin 13) := {vv 0, vv 1, vv 2}
    have hU3 : U.card = 3 := by
      rw [card_insert_of_notMem (by simp [hvv_inj.ne (by decide : (0 : Fin 5) ≠ 1), hvv_inj.ne (by decide : (0 : Fin 5) ≠ 2)]),
          card_pair (hvv_inj.ne (by decide : (1 : Fin 5) ≠ 2))]
    have hP1_eq : P1 = univ.image vv := by
      ext v; simp only [mem_image, mem_univ, true_and]
      constructor
      · intro hv; obtain ⟨i, hi⟩ := hvs_cov_P1 v hv; exact ⟨i, Option.some.inj ((hvv_eq i).symm.trans hi)⟩
      · rintro ⟨i, rfl⟩; exact hvs_mem i (vv i) (hvv_eq i)
    have hU_S4 : U ⊆ S (cols0 4) := fun v hv => by
      simp only [U, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hmem_bit 0 4).mpr (by rw [hc0]; decide)
      · exact (hmem_bit 1 4).mpr (by rw [hc1]; decide)
      · exact (hmem_bit 2 4).mpr (by rw [hc2]; decide)
    have hU_S3 : U ⊆ S (cols0 3) := fun v hv => by
      simp only [U, mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl
      · exact (hmem_bit 0 3).mpr (by rw [hc0]; decide)
      · exact (hmem_bit 1 3).mpr (by rw [hc1]; decide)
      · exact (hmem_bit 2 3).mpr (by rw [hc2]; decide)
    have hP1_out4 : (P1 \ S (cols0 4)).card ≤ 1 := by
      have hsub : P1 \ S (cols0 4) ⊆ {vv 4} := fun v hv => by
        obtain ⟨hvP, hvnot⟩ := mem_sdiff.mp hv
        rw [hP1_eq] at hvP; obtain ⟨i, _, rfl⟩ := mem_image.mp hvP
        fin_cases i
        · exact absurd ((hmem_bit 0 4).mpr (by rw [hc0]; decide)) hvnot
        · exact absurd ((hmem_bit 1 4).mpr (by rw [hc1]; decide)) hvnot
        · exact absurd ((hmem_bit 2 4).mpr (by rw [hc2]; decide)) hvnot
        · exact absurd ((hmem_bit 3 4).mpr (by rw [hc3_]; decide)) hvnot
        · exact mem_singleton_self _
      exact (card_le_card hsub).trans (by rw [card_singleton])
    have hP1_out3 : (P1 \ S (cols0 3)).card ≤ 1 := by
      have hsub : P1 \ S (cols0 3) ⊆ {vv 3} := fun v hv => by
        obtain ⟨hvP, hvnot⟩ := mem_sdiff.mp hv
        rw [hP1_eq] at hvP; obtain ⟨i, _, rfl⟩ := mem_image.mp hvP
        fin_cases i
        · exact absurd ((hmem_bit 0 3).mpr (by rw [hc0]; decide)) hvnot
        · exact absurd ((hmem_bit 1 3).mpr (by rw [hc1]; decide)) hvnot
        · exact absurd ((hmem_bit 2 3).mpr (by rw [hc2]; decide)) hvnot
        · exact mem_singleton_self _
        · exact absurd ((hmem_bit 4 3).mpr (by rw [hc4_]; decide)) hvnot
      exact (card_le_card hsub).trans (by rw [card_singleton])
    obtain ⟨vh, hvhU, ch, hchs, hch4, hvh_notc, hhit_h⟩ :=
      c1_hit_of_3_in_col4 L T hlin b₁ hb₁L hb₁4 hb3 hT c3 hc3 hcol2 cstar (cols0 4) (hcols0_ne 4) hdisj_star
        U P1
        (fun v hv => by rw [hP1_eq]; simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)
        hU3 hU_S4
        (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl; exact hU_not_star 0; exact hU_not_star 1; exact hU_not_star 2)
        (fun v hv => by simp only [U, mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl <;> exact ⟨(hvv_info _).1, (hvv_info _).2.1⟩)
        hrest huniq_b2
        (Or.inr ⟨cols0 3, hcols0_ne 3, hcols0_inj.ne (by decide : (3 : Fin 5) ≠ 4), hU_S3, hP1_out4, hP1_out3⟩)
    obtain ⟨hi, rfl⟩ := hcols0_surj ch hchs
    have hhi3 : hi.1 < 3 := by
      have hne4 : hi ≠ 4 := fun h => hch4 (congrArg cols0 h)
      have hne3 : hi ≠ 3 := fun h => hvh_notc (h ▸ hU_S3 hvhU)
      omega
    have hex_idx : ∃ idx3 : Fin 3, vv ⟨idx3.1, by omega⟩ = vh := by
      simp only [U, mem_insert, mem_singleton] at hvhU
      rcases hvhU with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    obtain ⟨idx3, hidx_eq⟩ := hex_idx
    have hten := chk1E3Ten_ok.2
    have h1 := allLt_true hten idx3.1 idx3.2
    have h2 := allLt_true h1 h3.1 hh3_lt
    have hl3 : (!(Nat.beq (Nat.land (2 ^ h3.1) 16) 0)) = false := by interval_cases h3.1 <;> decide
    simp only [skipIf, hl3, cond_false] at h2
    have h3' := allLt_true h2 hi.1 (by omega : hi.1 < 4)
    have hli : (!(Nat.beq (Nat.land (2 ^ hi.1) 24) 0)) = false := by interval_cases hi.1 <;> decide
    simp only [skipIf, hli, cond_false] at h3'
    let bon : Fin 5 → ℕ := fun i =>
      if i.1 = 0 then (if idx3.1 = 0 then 2 ^ hi.1 else 0)
      else if i.1 = 1 then (if idx3.1 = 1 then 2 ^ hi.1 else 0)
      else if i.1 = 2 then (if idx3.1 = 2 then 2 ^ hi.1 else 0)
      else if i.1 = 3 then 2 ^ h3.1
      else 0
    have hbon_lt : ∀ i : Fin 5, bon i < 32 := fun i => by
      fin_cases i <;> dsimp only [bon] <;> simp only [Fin.val_mk, ite_true, ite_false, Nat.reduceEqDiff]
      · split_ifs; exact Nat.pow_lt_pow_right (by omega) (by omega : hi.1 < 5); omega
      · split_ifs; exact Nat.pow_lt_pow_right (by omega) (by omega : hi.1 < 5); omega
      · split_ifs; exact Nat.pow_lt_pow_right (by omega) (by omega : hi.1 < 5); omega
      · exact Nat.pow_lt_pow_right (by omega) (by omega : h3.1 < 5)
      · omega
    have hbon_ok : ∀ i : Fin 5, ∀ v : Fin 13, vs i = some v → ∀ j : Fin 5, (bon i).testBit j.1 = true →
        1 ≤ ((S (cols0 j)).filter fun u => ∃ B ∈ L3, v ∈ B ∧ u ∈ B).card := by
      intro i v hvi j hbit
      have hv_eq : v = vv i := Option.some.inj (hvi.symm.trans (hvv_eq i))
      subst hv_eq
      fin_cases i <;> dsimp only [bon] at hbit <;> simp only [Fin.val_mk, ite_true, ite_false, Nat.reduceEqDiff] at hbit
      · split_ifs at hbit with h0
        · have hj : hi = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; have hidx : (⟨idx3.1, by omega⟩ : Fin 5) = 0 := Fin.ext h0; dsimp only; change 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv 0 ∈ B ∧ u ∈ B).card; rw [← hidx, hidx_eq]
          convert hhit_h using 2; ext u; simp only [S, L3, mem_filter]
        · simp at hbit
      · split_ifs at hbit with h1
        · have hj : hi = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; have hidx : (⟨idx3.1, by omega⟩ : Fin 5) = 1 := Fin.ext h1; dsimp only; change 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv 1 ∈ B ∧ u ∈ B).card; rw [← hidx, hidx_eq]
          convert hhit_h using 2; ext u; simp only [S, L3, mem_filter]
        · simp at hbit
      · split_ifs at hbit with h2
        · have hj : hi = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
          subst hj; have hidx : (⟨idx3.1, by omega⟩ : Fin 5) = 2 := Fin.ext h2; dsimp only; change 1 ≤ ((S (cols0 hi)).filter fun u => ∃ B ∈ L3, vv 2 ∈ B ∧ u ∈ B).card; rw [← hidx, hidx_eq]
          convert hhit_h using 2; ext u; simp only [S, L3, mem_filter]
        · simp at hbit
      · have hj : h3 = j := Fin.ext (by rw [Nat.testBit_two_pow] at hbit; exact of_decide_eq_true hbit)
        subst hj; exact hhit3
      · simp at hbit
    have h3'' : chk1S 10 (cs 0) (cs 1) (cs 2) (cs 3) (cs 4) (bon 0) (bon 1) (bon 2) (bon 3) (bon 4) = true := by
      rw [hc0, hc1, hc2, hc3_, hc4_]; exact h3'
    exact chk1S_sound L T hsize hlin hcov b₁ hb₁L hb₁4 hb3 hT hMcore c3 hc3 hS6 cstar hdisj_star
      cols0 hcols0_inj hcols0_ne vs hvs_inj hvs_cov cs bon hcs_ok hbon_lt
      (fun i v hvi j hbit => by convert hbon_ok i v hvi j hbit using 2; ext u; simp only [S, L3, mem_filter])
      10 (le_refl _) h3''
  · -- FAIL #11: [216, 216, 216, 208, 208]
    exact hclose_E3 (by rw [hc0, hc1, hc2, hc3_, hc4_]; exact he3_all.2)
      (fun i => by fin_cases i <;> simp [hc0, hc1, hc2, hc3_, hc4_]) hc3_ hc4_

theorem h1_r1_h1_solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hL313 _hLlo _hLhi hW12 b₁ hb₁L hb₁4 hb3 _hd4ex hd4 c3 hc3 hcol2 hS6 hno_iso cstar hdisj_star
  exact h1_r1_h1_aux L (L3.erase b₁) hsize hlin hcov hMcore hL313 hW12 b₁ hb₁L hb₁4 hb3 rfl hd4 c3 hc3 hcol2 hS6 hno_iso cstar hdisj_star

end E19H1C1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  exact E19H1C1.h1_r1_h1_solution
