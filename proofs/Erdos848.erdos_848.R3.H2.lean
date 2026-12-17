import OMAReductions.R_Erdos848_erdos_848_R3
import Mathlib

/-!
# Proof of Erdos848.erdos_848.R3.H2 (Mid-Range 986747 <= N <= 160000000)

Closes the remaining open mid-range subgoal of Erdos Problem 848:
for every N in [986747, 160000000] and every subset A of {1, ..., N} such that
a * b + 1 is never squarefree for a, b in A, we have |A| <= (N + 18) / 25.

## Credits and Upstream Attribution

This proof adapts the mid-range analytic-combinatorial architecture (QR-pruned
large-prime tail bounds, precomputed prime/Chebyshev table with Selberg sieve,
Pell equation diagonal tail, and split Case II) from the Apache-2.0 formalization
in MacchaCat/erdos848 (commit 99b8d9bf5704a2b3d175a7d79d295e7688a68356),
the reduction module OMAReductions.R_Erdos848_erdos_848_R3, and our prior
verified proof of Erdos848.erdos_848.R1.H2.R1.H1.

## Extensions to Cover Down to N = 986747

1. Upgraded QRPrune (6 buckets covering [986747, 160000000]):
   - Three new small-N buckets (Nhi = 1.25M, 2.45M, 3.65M) using a flat
     non-closure Pop11 SWAR evaluator and unrolled depth-3 adaptive recursion
     (hbf0..hbf3, avoiding WellFounded.fix) verified in parallel across 16
     decide +kernel certificates, plus exact mod-5 splitting (mMod5_14, mMod5_0)
     for odd b and fast 12-prime trial-division primality certification up to 1567.
   - Three large-N buckets (Nhi = 10M, 34M, 160M) reused directly.
2. Upgraded PrimeTab90:
   - Expanded to 76 verified checkpoints up to PM = 90000.
   - Sharp 2-tier Pell diagonal bound (pellTail_2tier_le, pellC2) separating
     the low-m multi-solution regime from the at-most-one-solution regime.
3. Upgraded Erdos848Mid (17-row schedule rows17 covering [986747, 160000000]):
   - Sharpened witness counting dropping N / p^2 for p > sqrt(N), raised small-prime
     thresholds z = 17 and zu = 29, 23/25 IsStar diagonal density bound, and
     split Case II (q_cut = 53, p_cut = 250).
-/

namespace QRPrune

open Finset Real

def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.add k 1)

lemma forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

def repeatMaskTo (target : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, pat, _ => pat
  | k + 1, pat, len =>
    if target ≤ len then pat
    else forceNat (pat ||| (pat <<< len)) fun pat' => repeatMaskTo target k pat' (len * 2)

lemma repeatMaskTo_spec (target : ℕ) : ∀ k pat len, 0 < len → pat < 2 ^ len →
    target ≤ len * 2 ^ k → ∀ d < target,
    (repeatMaskTo target k pat len).testBit d = pat.testBit (d % len) := by
  intro k
  induction k with
  | zero =>
    intro pat len _ _ hle d hd
    have hdl : d < len := by simpa using lt_of_lt_of_le hd hle
    simp [repeatMaskTo, Nat.mod_eq_of_lt hdl]
  | succ k ih =>
    intro pat len hlen hpat hle d hd
    unfold repeatMaskTo
    split_ifs with htl
    · rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hd htl)]
    · rw [forceNat_eq]
      have hpat' : pat ||| (pat <<< len) < 2 ^ (len * 2) := by
        apply Nat.or_lt_two_pow
        · exact lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) (by omega))
        · rw [Nat.shiftLeft_eq, show 2 ^ (len * 2) = 2 ^ len * 2 ^ len by rw [← pow_add, mul_two]]
          exact Nat.mul_lt_mul_of_pos_right hpat (by positivity)
      have hle' : target ≤ (len * 2) * 2 ^ k := by
        calc target ≤ len * 2 ^ (k + 1) := hle
          _ = (len * 2) * 2 ^ k := by ring
      rw [ih (pat ||| (pat <<< len)) (len * 2) (by omega) hpat' hle' d hd]
      set r := d % (len * 2)
      have hr_lt : r < len * 2 := Nat.mod_lt d (by omega)
      have hrmod : r % len = d % len := Nat.mod_mul_right_mod d len 2
      rw [← hrmod, Nat.testBit_lor, Nat.testBit_shiftLeft]
      by_cases hrl : r < len
      · have hge : ¬ len ≤ r := by omega
        simp [hge, Nat.mod_eq_of_lt hrl]
      · have hge : len ≤ r := by omega
        have htb0 : pat.testBit r = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by decide) hge))
        have hrm : r % len = r - len := by
          have := Nat.mod_eq_sub_mod hge
          rw [this, Nat.mod_eq_of_lt (by omega)]
        simp [htb0, hge, hrm]

def swarM (k : ℕ) : ℕ :=
  let w := 1 <<< k
  repeatMaskTo 16384 14 ((1 <<< w) - 1) (w * 2)

def M0  : ℕ := swarM 0
def M1  : ℕ := swarM 1
def M2  : ℕ := swarM 2
def M3  : ℕ := swarM 3
def M4  : ℕ := swarM 4
def M5  : ℕ := swarM 5
def M6  : ℕ := swarM 6
def M7  : ℕ := swarM 7
def M8  : ℕ := swarM 8
def M9  : ℕ := swarM 9
def M10 : ℕ := swarM 10
def M11 : ℕ := swarM 11

lemma testBit_swarM {k i : ℕ} (hi : i < 16384) :
    (swarM k).testBit i = decide (i % (2 ^ (k + 1)) < 2 ^ k) := by
  unfold swarM
  dsimp only
  have hw : (1 <<< k : ℕ) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hw]
  have hw2 : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [pow_succ]
  have hpat_eq : (1 <<< (2 ^ k) : ℕ) - 1 = 2 ^ (2 ^ k) - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  rw [hpat_eq]
  have hpat_lt : 2 ^ (2 ^ k) - 1 < 2 ^ (2 ^ k * 2) := by
    have h1 : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ k * 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 2 ^ (2 ^ k) := Nat.one_le_pow _ _ (by decide)
    omega
  have hlen_pos : 0 < 2 ^ k * 2 := by positivity
  have hcov : 16384 ≤ (2 ^ k * 2) * 2 ^ 14 := by
    have : 2 ≤ 2 ^ k * 2 := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
      omega
    nlinarith
  rw [repeatMaskTo_spec 16384 14 (2 ^ (2 ^ k) - 1) (2 ^ k * 2) hlen_pos hpat_lt hcov i hi]
  rw [hw2, Nat.testBit_two_pow_sub_one]

lemma div_add_of_no_carry (R : ℕ) (hR : 1 ≤ R) (x y : ℕ)
    (h : ∀ j, (x / R ^ j) % R + (y / R ^ j) % R < R) :
    ∀ j, (x + y) / R ^ j = x / R ^ j + y / R ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    set X := x / R ^ j
    set Y := y / R ^ j
    have hXY : X % R + Y % R < R := h j
    have hX := Nat.div_add_mod X R
    have hY := Nat.div_add_mod Y R
    have hsum : X + Y = R * (X / R + Y / R) + (X % R + Y % R) := by linarith
    rw [hsum, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hXY, Nat.add_zero]

lemma mod_add_of_no_carry (R : ℕ) (hR : 1 ≤ R) (x y : ℕ)
    (h : ∀ j, (x / R ^ j) % R + (y / R ^ j) % R < R) (j : ℕ) :
    ((x + y) / R ^ j) % R = (x / R ^ j) % R + (y / R ^ j) % R := by
  rw [div_add_of_no_carry R hR x y h j]
  set X := x / R ^ j
  set Y := y / R ^ j
  have hXY : X % R + Y % R < R := h j
  have hX := Nat.div_add_mod X R
  have hY := Nat.div_add_mod Y R
  have hsum : X + Y = R * (X / R + Y / R) + (X % R + Y % R) := by linarith
  rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hXY]

def swarInv (m k x : ℕ) : Prop :=
  x < 2 ^ 16384 ∧
  ∀ j, j * 2 ^ k < 16384 →
    (x / (2 ^ (2 ^ k)) ^ j) % 2 ^ (2 ^ k) =
      ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun d => m.testBit d)).card

lemma swarInv_zero {m : ℕ} (hm : m < 2 ^ 16384) : swarInv m 0 m := by
  refine ⟨hm, fun j _ => ?_⟩
  simp only [pow_zero, pow_one, mul_one]
  have hIco : Ico j (j + 1) = {j} := by ext d; simp
  rw [hIco, card_filter, sum_singleton]
  have htb : m.testBit j = decide ((m / 2 ^ j) % 2 = 1) := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ j) with h | h <;> simp [htb, h]

private lemma card_filter_Ico_add (m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ((Ico a c).filter (fun d => m.testBit d)).card =
      ((Ico a b).filter (fun d => m.testBit d)).card +
      ((Ico b c).filter (fun d => m.testBit d)).card := by
  have hunion : Ico a c = Ico a b ∪ Ico b c := by ext d; simp; omega
  have hdisj : Disjoint (Ico a b) (Ico b c) := by
    rw [disjoint_left]; intro d h1 h2; simp at h1 h2; omega
  rw [hunion, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]

private lemma slice_lt_two_pow_bound {x B j : ℕ} (hx : x < 2 ^ 16384) (hj : 16384 ≤ j * B) :
    x / (2 ^ B) ^ j = 0 := by
  apply Nat.div_eq_of_lt
  rw [← pow_mul]
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by rw [mul_comm]; exact hj))

private lemma testBit_slice (x B j t : ℕ) :
    ((x / (2 ^ B) ^ j) % 2 ^ B).testBit t = if t < B then x.testBit (j * B + t) else false := by
  rw [Nat.testBit_mod_two_pow]
  by_cases ht : t < B
  · simp only [ht, decide_true, Bool.true_and, ↓reduceIte]
    rw [← pow_mul, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, mul_comm]
  · simp [ht]

private lemma mul_lt_dvd_le {j d M : ℕ} (hdvd : d ∣ M) (hj : j * d < M) :
    (j + 1) * d ≤ M := by
  obtain ⟨q, rfl⟩ := hdvd
  have : j < q := by nlinarith
  nlinarith

private lemma land_swarM_slice {x k j : ℕ} (hk : k ≤ 11) (hj : j * 2 ^ (k + 1) < 16384) :
    ((x &&& swarM k) / (2 ^ (2 ^ (k + 1))) ^ j) % 2 ^ (2 ^ (k + 1)) =
      (x / (2 ^ (2 ^ k)) ^ (2 * j)) % 2 ^ (2 ^ k) := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [testBit_slice, testBit_slice]
  have hmul : 2 * j * 2 ^ k = j * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have hdvd : 2 ^ (k + 1) ∣ 16384 := by
    rw [show (16384 : ℕ) = 2 ^ 14 by decide]; exact pow_dvd_pow 2 (by omega)
  have hlt16 : j * 2 ^ (k + 1) + 2 ^ (k + 1) ≤ 16384 := by
    have := mul_lt_dvd_le hdvd hj; linarith
  by_cases ht1 : t < 2 ^ k
  · have ht2 : t < 2 ^ (k + 1) := lt_trans ht1 (Nat.pow_lt_pow_right (by decide) (by omega))
    simp only [ht1, ht2, ↓reduceIte, Nat.testBit_land]
    rw [testBit_swarM (by omega)]
    have hmod : (j * 2 ^ (k + 1) + t) % 2 ^ (k + 1) = t := by
      rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht2]
    rw [hmod, decide_eq_true ht1, Bool.and_true, hmul]
  · by_cases ht2 : t < 2 ^ (k + 1)
    · simp only [ht1, ht2, ↓reduceIte, Nat.testBit_land]
      rw [testBit_swarM (by omega)]
      have hmod : (j * 2 ^ (k + 1) + t) % 2 ^ (k + 1) = t := by
        rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht2]
      rw [hmod, decide_eq_false ht1, Bool.and_false]
    · simp [ht1, ht2]

private lemma land_lt_two_pow_left {x y n : ℕ} (hx : x < 2 ^ n) : (x &&& y) < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [Nat.testBit_land, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hi)),
      Bool.false_and]

private lemma shr_lt_two_pow {x s n : ℕ} (hx : x < 2 ^ n) : (x >>> s) < 2 ^ n := by
  rw [Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) hx

private lemma pow_succ_lt_two_pow_pow (k : ℕ) : 2 ^ (k + 1) < 2 ^ (2 ^ (k + 1)) :=
  Nat.pow_lt_pow_right (by decide) Nat.lt_two_pow_self

private lemma pow_succ_lt_two_pow_pow_k {k : ℕ} (hk : 2 ≤ k) : 2 ^ (k + 1) < 2 ^ (2 ^ k) := by
  apply Nat.pow_lt_pow_right (by decide)
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n _ ih => rw [pow_succ]; omega

lemma swarStepDouble_spec {m k x : ℕ} (hk : k ≤ 11) (hinv : swarInv m k x) :
    swarInv m (k + 1) ((x &&& swarM k) + ((x >>> (2 ^ k)) &&& swarM k)) := by
  obtain ⟨hx_lt, hx_sl⟩ := hinv
  set A := x &&& swarM k
  set B := (x >>> (2 ^ k)) &&& swarM k
  have hA_lt : A < 2 ^ 16384 := land_lt_two_pow_left hx_lt
  have hB_lt : B < 2 ^ 16384 := land_lt_two_pow_left (shr_lt_two_pow hx_lt)
  set R := 2 ^ (2 ^ (k + 1))
  have hR_pos : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hAB_slice : ∀ j,
      (A / R ^ j) % R + (B / R ^ j) % R =
        if j * 2 ^ (k + 1) < 16384 then
          ((Ico (j * 2 ^ (k + 1)) ((j + 1) * 2 ^ (k + 1))).filter (fun d => m.testBit d)).card
        else 0 := by
    intro j
    by_cases hj : j * 2 ^ (k + 1) < 16384
    · simp only [hj, ↓reduceIte]
      have hdvd : 2 ^ (k + 1) ∣ 16384 := by
        rw [show (16384 : ℕ) = 2 ^ 14 by decide]; exact pow_dvd_pow 2 (by omega)
      have hlt16 : (j + 1) * 2 ^ (k + 1) ≤ 16384 := mul_lt_dvd_le hdvd hj
      have hA : (A / R ^ j) % R = (x / (2 ^ (2 ^ k)) ^ (2 * j)) % 2 ^ (2 ^ k) :=
        land_swarM_slice hk hj
      have hB : (B / R ^ j) % R = ((x >>> (2 ^ k)) / (2 ^ (2 ^ k)) ^ (2 * j)) % 2 ^ (2 ^ k) :=
        land_swarM_slice hk hj
      have hB2 : (x >>> (2 ^ k)) / (2 ^ (2 ^ k)) ^ (2 * j) = x / (2 ^ (2 ^ k)) ^ (2 * j + 1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
      rw [hA, hB, hB2]
      have hpk : 0 < 2 ^ k := by positivity
      have hj1 : 2 * j * 2 ^ k < 16384 := by rw [pow_succ] at hj; linarith
      have hj2 : (2 * j + 1) * 2 ^ k < 16384 := by rw [pow_succ] at hlt16; nlinarith
      rw [hx_sl (2 * j) hj1, hx_sl (2 * j + 1) hj2]
      rw [← card_filter_Ico_add m (2 * j * 2 ^ k) ((2 * j + 1) * 2 ^ k) ((2 * j + 2) * 2 ^ k)
        (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)),
        show 2 * j * 2 ^ k = j * 2 ^ (k + 1) by rw [pow_succ]; ring,
        show (2 * j + 2) * 2 ^ k = (j + 1) * 2 ^ (k + 1) by rw [pow_succ]; ring]
    · simp only [hj, ↓reduceIte]
      have hge : 16384 ≤ j * 2 ^ (k + 1) := by omega
      rw [slice_lt_two_pow_bound hA_lt hge, slice_lt_two_pow_bound hB_lt hge]; simp
  have hnc : ∀ j, (A / R ^ j) % R + (B / R ^ j) % R < R := by
    intro j
    rw [hAB_slice j]
    split_ifs
    · calc ((Ico (j * 2 ^ (k + 1)) ((j + 1) * 2 ^ (k + 1))).filter (fun d => m.testBit d)).card
          ≤ (Ico (j * 2 ^ (k + 1)) ((j + 1) * 2 ^ (k + 1))).card := card_filter_le _ _
        _ = 2 ^ (k + 1) := by rw [Nat.card_Ico]; exact Nat.sub_eq_of_eq_add (by ring)
        _ < R := pow_succ_lt_two_pow_pow k
    · positivity
  refine ⟨?_, ?_⟩
  · have hq : 2 ^ 14 = 2 ^ (k + 1) * 2 ^ (14 - (k + 1)) := by rw [← pow_add]; congr 1; omega
    set J := 2 ^ (14 - (k + 1))
    have hRJ : R ^ J = 2 ^ 16384 := by
      rw [← pow_mul, show 2 ^ (k + 1) * J = 16384 by rw [show (16384 : ℕ) = 2 ^ 14 by decide, hq]]
    have hdiv0 : (A + B) / R ^ J = 0 := by
      rw [div_add_of_no_carry R hR_pos A B hnc J, hRJ, Nat.div_eq_of_lt hA_lt, Nat.div_eq_of_lt hB_lt]
    rw [← hRJ]
    by_contra hge; push Not at hge
    have : 1 ≤ (A + B) / R ^ J := (Nat.one_le_div_iff (by positivity)).mpr hge
    omega
  · intro j hj
    rw [mod_add_of_no_carry R hR_pos A B hnc j, hAB_slice j, if_pos hj]

lemma swarStepSingle_spec {m k x : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ 11) (hinv : swarInv m k x) :
    swarInv m (k + 1) ((x + (x >>> (2 ^ k))) &&& swarM k) := by
  obtain ⟨hx_lt, hx_sl⟩ := hinv
  set R := 2 ^ (2 ^ k)
  have hR_pos : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
  have hxs_lt : x >>> (2 ^ k) < 2 ^ 16384 := shr_lt_two_pow hx_lt
  have hsum_sl : ∀ j,
      (x / R ^ j) % R + ((x >>> (2 ^ k)) / R ^ j) % R =
        (if j * 2 ^ k < 16384 then
          ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun d => m.testBit d)).card else 0) +
        (if (j + 1) * 2 ^ k < 16384 then
          ((Ico ((j + 1) * 2 ^ k) ((j + 2) * 2 ^ k)).filter (fun d => m.testBit d)).card else 0) := by
    intro j
    have h1 : (x / R ^ j) % R =
        if j * 2 ^ k < 16384 then
          ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun d => m.testBit d)).card else 0 := by
      split_ifs with hj
      · exact hx_sl j hj
      · rw [slice_lt_two_pow_bound hx_lt (by omega)]; simp
    have h2 : ((x >>> (2 ^ k)) / R ^ j) % R =
        if (j + 1) * 2 ^ k < 16384 then
          ((Ico ((j + 1) * 2 ^ k) ((j + 2) * 2 ^ k)).filter (fun d => m.testBit d)).card else 0 := by
      have heq : (x >>> (2 ^ k)) / R ^ j = x / R ^ (j + 1) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ, mul_comm]
      rw [heq]
      split_ifs with hj
      · exact hx_sl (j + 1) hj
      · rw [slice_lt_two_pow_bound hx_lt (by omega)]; simp
    rw [h1, h2]
  have hnc : ∀ j, (x / R ^ j) % R + ((x >>> (2 ^ k)) / R ^ j) % R < R := by
    intro j
    rw [hsum_sl j]
    have hb1 : (if j * 2 ^ k < 16384 then
        ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun d => m.testBit d)).card else 0) ≤ 2 ^ k := by
      split_ifs
      · calc _ ≤ (Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).card := card_filter_le _ _
          _ = 2 ^ k := by rw [Nat.card_Ico]; exact Nat.sub_eq_of_eq_add (by ring)
      · exact Nat.zero_le _
    have hb2 : (if (j + 1) * 2 ^ k < 16384 then
        ((Ico ((j + 1) * 2 ^ k) ((j + 2) * 2 ^ k)).filter (fun d => m.testBit d)).card else 0) ≤ 2 ^ k := by
      split_ifs
      · calc _ ≤ (Ico ((j + 1) * 2 ^ k) ((j + 2) * 2 ^ k)).card := card_filter_le _ _
          _ = 2 ^ k := by rw [Nat.card_Ico]; exact Nat.sub_eq_of_eq_add (by ring)
      · exact Nat.zero_le _
    have hlt := pow_succ_lt_two_pow_pow_k hk2
    rw [pow_succ] at hlt
    omega
  have hsum_lt : x + (x >>> (2 ^ k)) < 2 ^ 16384 := by
    have hq : 2 ^ 14 = 2 ^ k * 2 ^ (14 - k) := by rw [← pow_add]; congr 1; omega
    set J := 2 ^ (14 - k)
    have hRJ : R ^ J = 2 ^ 16384 := by
      rw [← pow_mul, show 2 ^ k * J = 16384 by rw [show (16384 : ℕ) = 2 ^ 14 by decide, hq]]
    have hdiv0 : (x + (x >>> (2 ^ k))) / R ^ J = 0 := by
      rw [div_add_of_no_carry R hR_pos x (x >>> (2 ^ k)) hnc J, hRJ,
          Nat.div_eq_of_lt hx_lt, Nat.div_eq_of_lt hxs_lt]
    rw [← hRJ]
    by_contra hge; push Not at hge
    have : 1 ≤ (x + (x >>> (2 ^ k))) / R ^ J := (Nat.one_le_div_iff (by positivity)).mpr hge
    omega
  refine ⟨land_lt_two_pow_left hsum_lt, fun j hj => ?_⟩
  rw [land_swarM_slice hk hj]
  rw [mod_add_of_no_carry R hR_pos x (x >>> (2 ^ k)) hnc (2 * j), hsum_sl (2 * j)]
  have hdvd : 2 ^ (k + 1) ∣ 16384 := by
    rw [show (16384 : ℕ) = 2 ^ 14 by decide]; exact pow_dvd_pow 2 (by omega)
  have hlt16 : (j + 1) * 2 ^ (k + 1) ≤ 16384 := mul_lt_dvd_le hdvd hj
  have hpk : 0 < 2 ^ k := by positivity
  have hj1 : 2 * j * 2 ^ k < 16384 := by rw [pow_succ] at hj; linarith
  have hj2 : (2 * j + 1) * 2 ^ k < 16384 := by rw [pow_succ] at hlt16; nlinarith
  rw [if_pos hj1, if_pos hj2]
  rw [← card_filter_Ico_add m (2 * j * 2 ^ k) ((2 * j + 1) * 2 ^ k) ((2 * j + 2) * 2 ^ k)
    (Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul_right _ (by omega)),
    show 2 * j * 2 ^ k = j * 2 ^ (k + 1) by rw [pow_succ]; ring,
    show (2 * j + 2) * 2 ^ k = (j + 1) * 2 ^ (k + 1) by rw [pow_succ]; ring]

lemma extract_lane {m k x j maskBit : ℕ} (hinv : swarInv m k x)
    (hj : j * 2 ^ k < 16384) (hmb : 2 ^ k < 2 ^ maskBit) (hmb2 : maskBit ≤ 2 ^ k) :
    ((x >>> (j * 2 ^ k)) &&& (2 ^ maskBit - 1)) =
      ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun d => m.testBit d)).card := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (j * 2 ^ k) = (2 ^ (2 ^ k)) ^ j := by rw [← pow_mul, mul_comm]
  rw [hpow]
  have hdvd : 2 ^ maskBit ∣ 2 ^ (2 ^ k) := pow_dvd_pow 2 hmb2
  rw [← Nat.mod_mod_of_dvd _ hdvd, hinv.2 j hj]
  apply Nat.mod_eq_of_lt
  calc ((Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).filter (fun d => m.testBit d)).card
      ≤ (Ico (j * 2 ^ k) ((j + 1) * 2 ^ k)).card := card_filter_le _ _
    _ = 2 ^ k := by rw [Nat.card_Ico]; exact Nat.sub_eq_of_eq_add (by ring)
    _ < 2 ^ maskBit := hmb

-- =========================================================================
-- QR masks and initial residue masks
-- =========================================================================

def makeQRSmallGo (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | x + 1, m => makeQRSmallGo q x (m ||| (1 <<< (((x + 1) * (x + 1)) % q)))

def makeQRSmall (q : ℕ) : ℕ := makeQRSmallGo q (q - 1) 0

def qrMask (D q : ℕ) : ℕ := repeatMaskTo (D + 1) 14 (makeQRSmall q) q

lemma makeQRSmallGo_lt (q : ℕ) (hq : 0 < q) : ∀ k m, m < 2 ^ q → makeQRSmallGo q k m < 2 ^ q := by
  intro k; induction k with
  | zero => intro m hm; exact hm
  | succ k ih =>
    intro m hm; apply ih; apply Nat.or_lt_two_pow hm
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ hq)

lemma makeQRSmallGo_mono (q : ℕ) : ∀ k m i, m.testBit i = true → (makeQRSmallGo q k m).testBit i = true := by
  intro k; induction k with
  | zero => intro m i h; exact h
  | succ k ih => intro m i h; apply ih; rw [Nat.testBit_lor, h, Bool.true_or]

lemma makeQRSmallGo_mem (q : ℕ) : ∀ k m y, 1 ≤ y → y ≤ k →
    (makeQRSmallGo q k m).testBit ((y * y) % q) = true := by
  intro k; induction k with
  | zero => intro m y hy1 hy0; omega
  | succ k ih =>
    intro m y hy1 hyk
    unfold makeQRSmallGo
    by_cases heq : y = k + 1
    · subst heq; apply makeQRSmallGo_mono
      rw [Nat.testBit_lor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.or_true]
    · exact ih _ y hy1 (by omega)

lemma testBit_qrMask {D q d p : ℕ} (hD : D ≤ 16000) (hq : q.Prime) (hd : d ≤ D)
    (h : (p * p * d) % q = 1) : (qrMask D q).testBit d = true := by
  unfold qrMask
  have hq0 : 0 < q := hq.pos
  have hq2 : 2 ≤ q := hq.two_le
  rw [repeatMaskTo_spec (D + 1) 14 (makeQRSmall q) q hq0
    (makeQRSmallGo_lt q hq0 (q - 1) 0 (by positivity)) (by omega) d (by omega)]
  have : Fact q.Prime := ⟨hq⟩
  have h1 : ((p * p * d : ℕ) : ZMod q) = 1 := by rw [← ZMod.natCast_mod, h]; simp
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro hz; push_cast at h1; rw [hz, zero_mul, zero_mul] at h1; exact zero_ne_one h1
  set y : ℕ := ((p : ZMod q)⁻¹).val with hy_def
  have hy_ne : ((p : ZMod q)⁻¹) ≠ 0 := inv_ne_zero hp0
  have hy_pos : 1 ≤ y := by
    have : y ≠ 0 := by
      intro hz; apply hy_ne
      rw [← ZMod.natCast_zmod_val ((p : ZMod q)⁻¹), ← hy_def, hz, Nat.cast_zero]
    omega
  have hy_lt : y ≤ q - 1 := by have := ZMod.val_lt ((p : ZMod q)⁻¹); omega
  have hyd : (y * y) % q = d % q := by
    have hz : ((y * y : ℕ) : ZMod q) = (d : ZMod q) := by
      push_cast at h1 ⊢
      have hcast : (y : ZMod q) = (p : ZMod q)⁻¹ := by rw [hy_def, ZMod.natCast_zmod_val]
      rw [hcast]
      have hinv : (p : ZMod q)⁻¹ * (p : ZMod q) = 1 := inv_mul_cancel₀ hp0
      calc (p : ZMod q)⁻¹ * (p : ZMod q)⁻¹
          = (p : ZMod q)⁻¹ * (p : ZMod q)⁻¹ * ((p : ZMod q) * (p : ZMod q) * (d : ZMod q)) := by rw [h1, mul_one]
        _ = ((p : ZMod q)⁻¹ * (p : ZMod q)) * ((p : ZMod q)⁻¹ * (p : ZMod q)) * (d : ZMod q) := by ring
        _ = (d : ZMod q) := by rw [hinv, one_mul, one_mul]
    exact (ZMod.natCast_eq_natCast_iff' (y * y) d q).mp hz
  rw [← hyd]
  exact makeQRSmallGo_mem q (q - 1) 0 y hy_pos hy_lt

def rangeMask (D : ℕ) : ℕ := (1 <<< (D + 1)) - 2
def mOdd (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 2 2 &&& rangeMask D
def m1mod4 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 2 4 &&& rangeMask D
def m1mod8 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 2 8 &&& rangeMask D
def mNot0m4 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 14 4 &&& rangeMask D
def m2m4 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 4 4 &&& rangeMask D
def mMod5_23 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 12 5 &&& rangeMask D
def mOddMod5_23 (D : ℕ) : ℕ := mOdd D &&& mMod5_23 D

lemma rangeMask_lt {D : ℕ} (hD : D ≤ 12287) : rangeMask D < 2 ^ 12288 := by
  unfold rangeMask
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ (D + 1) ≤ 2 ^ 12288 := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ 1 ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

lemma testBit_rangeMask_zero (D : ℕ) : (rangeMask D).testBit 0 = false := by
  unfold rangeMask
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_zero]
  obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (D + 1) := dvd_pow_self 2 (Nat.succ_ne_zero D)
  rw [hk]; simp; omega

lemma testBit_rangeMask {D d : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D) :
    (rangeMask D).testBit d = true := by
  unfold rangeMask
  rw [Nat.shiftLeft_eq, one_mul]
  have hpow2 : 2 ≤ 2 ^ (D + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hev : (2 ^ (D + 1) - 2) % 2 = 0 := by
    obtain ⟨k, hk⟩ : 2 ∣ 2 ^ (D + 1) := dvd_pow_self 2 (Nat.succ_ne_zero D)
    rw [hk]; omega
  have h1 : 2 ^ (D + 1) - 1 = (2 ^ (D + 1) - 2) + 1 := by omega
  have htb1 : ∀ i, (1 : ℕ).testBit (i + 1) = false := fun i =>
    Nat.testBit_lt_two_pow (by have : 2 ^ 1 ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega); omega)
  have hor : (2 ^ (D + 1) - 2) ||| 1 = 2 ^ (D + 1) - 1 := by
    rw [h1]
    apply Nat.eq_of_testBit_eq; intro i
    cases i with
    | zero =>
      rw [Nat.testBit_lor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have : ((2 ^ (D + 1) - 2) + 1) % 2 = 1 := by omega
      simp [hev, this]
    | succ i =>
      rw [Nat.testBit_lor, htb1 i, Bool.or_false, Nat.testBit_succ, Nat.testBit_succ]
      congr 1; omega
  have htb := congrArg (fun n => n.testBit d) hor
  simp only [Nat.testBit_lor, Nat.testBit_two_pow_sub_one] at htb
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', rfl⟩
  rw [htb1 d', Bool.or_false] at htb
  rw [htb, decide_eq_true (by omega)]

-- =========================================================================
-- chkBlk and evalMask11 soundness
-- =========================================================================

def chkBlk (Nhi1 K10sq B prod_b tot_mult L c k s : ℕ) : Bool :=
  match c with
  | 0 => true
  | _ + 1 =>
    forceNat (tot_mult * k) fun c1 =>
    if Nat.blt B c1 then false
    else
      forceNat (B - c1) fun rem =>
      forceNat (tot_mult * s) fun ts =>
      forceNat (1000 * rem) fun r1000 =>
      forceNat (ts * ts) fun lhs =>
      forceNat (r1000 * r1000) fun rsq =>
      Nat.ble (lhs * Nhi1) (rsq * prod_b) || Nat.ble (lhs * K10sq) (rsq * 100 * L)

def evalMask11 (Nhi1 K10sq B prod_b tot_mult m : ℕ) : Bool :=
  match m with
  | 0 => true
  | _ + 1 =>
    forceNat ((m &&& M0) + ((m >>> 1) &&& M0)) fun x1 =>
    forceNat ((x1 &&& M1) + ((x1 >>> 2) &&& M1)) fun x2 =>
    forceNat (x2 &&& 0xf) fun c0 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 1 c0 c0 (c0 * 1000) then false else
    forceNat ((x2 + (x2 >>> 4)) &&& M2) fun x3 =>
    forceNat ((x3 + (x3 >>> 8)) &&& M3) fun x4 =>
    forceNat (x4 &&& 0x1f) fun k1 =>
    forceNat (k1 - c0) fun c1 =>
    forceNat (c0 * 1000 + c1 * 500) fun s1 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 4 c1 k1 s1 then false else
    forceNat ((x4 + (x4 >>> 16)) &&& M4) fun x5 =>
    forceNat ((x5 + (x5 >>> 32)) &&& M5) fun x6 =>
    forceNat (x6 &&& 0x7f) fun k2 =>
    forceNat (k2 - k1) fun c2 =>
    forceNat (s1 + c2 * 250) fun s2 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 16 c2 k2 s2 then false else
    forceNat ((x6 >>> 64) &&& 0x7f) fun c3 =>
    forceNat (k2 + c3) fun k3 =>
    forceNat (s2 + c3 * 125) fun s3 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 64 c3 k3 s3 then false else
    forceNat ((x6 + (x6 >>> 64)) &&& M6) fun x7 =>
    forceNat ((x7 >>> 128) &&& 0xff) fun c4 =>
    forceNat (k3 + c4) fun k4 =>
    forceNat (s3 + c4 * 89) fun s4 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 128 c4 k4 s4 then false else
    forceNat ((x7 + (x7 >>> 128)) &&& M7) fun x8 =>
    forceNat ((x8 >>> 256) &&& 0x1ff) fun c5 =>
    forceNat (k4 + c5) fun k5 =>
    forceNat (s4 + c5 * 63) fun s5 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 256 c5 k5 s5 then false else
    forceNat ((x8 + (x8 >>> 256)) &&& M8) fun x9 =>
    forceNat ((x9 >>> 512) &&& 0x3ff) fun c6 =>
    forceNat (k5 + c6) fun k6 =>
    forceNat (s5 + c6 * 45) fun s6 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 512 c6 k6 s6 then false else
    forceNat ((x9 + (x9 >>> 512)) &&& M9) fun x10 =>
    forceNat ((x10 >>> 1024) &&& 0x7ff) fun c7 =>
    forceNat (k6 + c7) fun k7 =>
    forceNat (s6 + c7 * 32) fun s7 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 1024 c7 k7 s7 then false else
    forceNat ((x10 + (x10 >>> 1024)) &&& M10) fun x11 =>
    forceNat ((x11 >>> 2048) &&& 0xfff) fun c8 =>
    forceNat (k7 + c8) fun k8 =>
    forceNat (s7 + c8 * 23) fun s8 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 2048 c8 k8 s8 then false else
    forceNat ((x11 + (x11 >>> 2048)) &&& M11) fun x12 =>
    forceNat ((x12 >>> 4096) &&& 0x1fff) fun c9 =>
    forceNat (k8 + c9) fun k9 =>
    forceNat (s8 + c9 * 16) fun s9 =>
    if !chkBlk Nhi1 K10sq B prod_b tot_mult 4096 c9 k9 s9 then false else
    forceNat ((x12 >>> 8192) &&& 0x1fff) fun c10 =>
    forceNat (k9 + c10) fun k10 =>
    forceNat (s9 + c10 * 12) fun s10 =>
    chkBlk Nhi1 K10sq B prod_b tot_mult 8192 c10 k10 s10

lemma chkBlk_sound {Nhi K10 B prod_b tot_mult L c k s : ℕ} {fac : ℝ}
    (hpb : 1 ≤ prod_b) (hL : 1 ≤ L) (hc : 1 ≤ c)
    (hchk : chkBlk (Nhi + 1) (K10 * K10) B prod_b tot_mult L c k s = true)
    (hfac0 : 0 ≤ fac)
    (hfac1 : fac ^ 2 * (prod_b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * L : ℕ) ≤ (K10 * K10 : ℕ)) :
    (tot_mult : ℝ) * (k : ℝ) + (tot_mult : ℝ) * ((s : ℝ) / 1000) * fac ≤ (B : ℝ) := by
  unfold chkBlk at hchk
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0) with ⟨c', rfl⟩
  simp only [forceNat_eq] at hchk
  have hBge : tot_mult * k ≤ B := by
    by_contra hlt; push Not at hlt
    have : Nat.blt B (tot_mult * k) = true := Nat.blt_eq.mpr hlt
    simp [this] at hchk
  have hblt : Nat.blt B (tot_mult * k) = false :=
    Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; omega)
  rw [hblt] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Nat.ble_eq] at hchk
  set rem := B - tot_mult * k
  have hremR : (tot_mult : ℝ) * (k : ℝ) + (rem : ℝ) = (B : ℝ) := by
    have : tot_mult * k + rem = B := Nat.add_sub_of_le hBge
    exact_mod_cast this
  suffices hgoal : (tot_mult : ℝ) * (s : ℝ) * fac ≤ 1000 * (rem : ℝ) by
    have : (tot_mult : ℝ) * ((s : ℝ) / 1000) * fac ≤ (rem : ℝ) := by linarith
    linarith
  have hsq : ((tot_mult : ℝ) * (s : ℝ) * fac) ^ 2 ≤ (1000 * (rem : ℝ)) ^ 2 := by
    rcases hchk with h1 | h2
    · have h1R : (((tot_mult * s) * (tot_mult * s) * (Nhi + 1) : ℕ) : ℝ) ≤
          (((1000 * rem) * (1000 * rem) * prod_b : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1R ⊢
      have hpb_pos : (0 : ℝ) < prod_b := by exact_mod_cast hpb
      have hstep : ((tot_mult : ℝ) * s * fac) ^ 2 * prod_b ≤ (1000 * (rem : ℝ)) ^ 2 * prod_b := by
        calc ((tot_mult : ℝ) * s * fac) ^ 2 * prod_b
            = ((tot_mult : ℝ) * s) ^ 2 * (fac ^ 2 * prod_b) := by ring
          _ ≤ ((tot_mult : ℝ) * s) ^ 2 * ((Nhi : ℝ) + 1) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hfac1) (sq_nonneg _)
          _ ≤ (1000 * (rem : ℝ)) ^ 2 * prod_b := by nlinarith
      exact le_of_mul_le_mul_right hstep hpb_pos
    · have h2R : (((tot_mult * s) * (tot_mult * s) * (K10 * K10) : ℕ) : ℝ) ≤
          (((1000 * rem) * (1000 * rem) * 100 * L : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h2R ⊢
      have hL_pos : (0 : ℝ) < 100 * (L : ℝ) := by
        have : (1 : ℝ) ≤ L := by exact_mod_cast hL
        linarith
      have hstep : ((tot_mult : ℝ) * s * fac) ^ 2 * (100 * (L : ℝ)) ≤
          (1000 * (rem : ℝ)) ^ 2 * (100 * (L : ℝ)) := by
        calc ((tot_mult : ℝ) * s * fac) ^ 2 * (100 * (L : ℝ))
            = ((tot_mult : ℝ) * s) ^ 2 * (fac ^ 2 * (100 * (L : ℝ))) := by ring
          _ ≤ ((tot_mult : ℝ) * s) ^ 2 * ((K10 : ℝ) * K10) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hfac2) (sq_nonneg _)
          _ ≤ (1000 * (rem : ℝ)) ^ 2 * (100 * (L : ℝ)) := by nlinarith
      exact le_of_mul_le_mul_right hstep hL_pos
  nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg tot_mult) (Nat.cast_nonneg s)) hfac0,
    Nat.cast_nonneg (α := ℝ) rem]

private lemma sum_inv_sqrt_blk_le (m L R W : ℕ) (hL : 1 ≤ L) (hLW : 1000000 ≤ L * W * W) :
    ∑ d ∈ (Ico L R).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      (((Ico L R).filter (fun d => m.testBit d)).card : ℝ) * ((W : ℝ) / 1000) := by
  calc ∑ d ∈ (Ico L R).filter (fun d => m.testBit d), (1 / √(d : ℝ))
      ≤ ∑ _d ∈ (Ico L R).filter (fun d => m.testBit d), ((W : ℝ) / 1000) := by
        apply sum_le_sum; intro d hd
        simp only [mem_filter, mem_Ico] at hd
        have hdL : (L : ℝ) ≤ d := by exact_mod_cast hd.1.1
        have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
        have hdpos : (0 : ℝ) < d := lt_of_lt_of_le hLpos hdL
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hdpos) (by norm_num)]
        have hsq : (1000 : ℝ) ^ 2 ≤ ((W : ℝ) * √(d : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hdpos.le]
          have hLWR : (1000000 : ℝ) ≤ (L : ℝ) * W * W := by exact_mod_cast hLW
          nlinarith [sq_nonneg (W : ℝ)]
        have hW0 : 0 ≤ (W : ℝ) * √(d : ℝ) := by positivity
        nlinarith
    _ = (((Ico L R).filter (fun d => m.testBit d)).card : ℝ) * ((W : ℝ) / 1000) := by
        rw [sum_const, nsmul_eq_mul]

private lemma sum_inv_sqrt_split (m a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    ∑ d ∈ (Ico a c).filter (fun d => m.testBit d), (1 / √(d : ℝ)) =
      ∑ d ∈ (Ico a b).filter (fun d => m.testBit d), (1 / √(d : ℝ)) +
      ∑ d ∈ (Ico b c).filter (fun d => m.testBit d), (1 / √(d : ℝ)) := by
  have hunion : Ico a c = Ico a b ∪ Ico b c := by ext d; simp; omega
  have hdisj : Disjoint (Ico a b) (Ico b c) := by
    rw [disjoint_left]; intro d h1 h2; simp at h1 h2; omega
  rw [hunion, filter_union, sum_union (disjoint_filter_filter hdisj)]

theorem evalMask11_sound {Nhi K10 B prod_b tot_mult m M : ℕ} {fac : ℝ}
    (hpb : 1 ≤ prod_b) (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hM : M ≤ 12287)
    (heval : evalMask11 (Nhi + 1) (K10 * K10) B prod_b tot_mult m = true)
    (hfac0 : 0 ≤ fac)
    (hfac1 : fac ^ 2 * (prod_b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ)) :
    (tot_mult : ℝ) * ((((Icc 1 M).filter (fun d => m.testBit d)).card : ℕ) : ℝ) +
      (tot_mult : ℝ) * (∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ))) * fac ≤
      (B : ℝ) := by
  set S := (Icc 1 M).filter (fun d => m.testBit d)
  by_cases hSne : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hSne
    rw [hSne]; simp
  have hm_ne : m ≠ 0 := by
    obtain ⟨d, hd⟩ := hSne
    simp only [S, mem_filter] at hd
    rintro rfl; simp at hd
  have peel : ∀ (b1 b2 : Bool), (if !b1 then false else b2) = true → b1 = true ∧ b2 = true := by
    intro b1 b2 h; cases b1 <;> simp at h ⊢; exact h
  let pop : ℕ → ℕ → ℕ := fun a b => ((Ico a b).filter (fun d => m.testBit d)).card
  have hex0 : ∀ k x maskBit Bnd R, swarInv m k x → 2 ^ k < 2 ^ maskBit → maskBit ≤ 2 ^ k →
      2 ^ maskBit - 1 = Bnd → 2 ^ k = R → 1 ≤ R → (x &&& Bnd) = pop 1 R := by
    intro k x maskBit Bnd R hinv hmb hmb2 hBnd hR h1
    rw [← hBnd, ← Nat.shiftRight_zero (n := x), show (0 : ℕ) = 0 * 2 ^ k by ring]
    have h := extract_lane (j := 0) (maskBit := maskBit) hinv (by simp) hmb hmb2
    rw [zero_mul, zero_add, one_mul, hR] at h
    have h01 := card_filter_Ico_add m 0 1 R (by omega) h1
    have h0 : ((Ico 0 1).filter (fun d => m.testBit d)).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro d hd; simp only [mem_Ico] at hd
      have : d = 0 := by omega
      subst this; simp [hm0]
    rw [zero_mul, h]; dsimp [pop]; omega
  have hexJ : ∀ k x j maskBit sh Bnd L R, swarInv m k x → j * 2 ^ k < 16384 →
      2 ^ k < 2 ^ maskBit → maskBit ≤ 2 ^ k →
      j * 2 ^ k = sh → 2 ^ maskBit - 1 = Bnd → j * 2 ^ k = L → (j + 1) * 2 ^ k = R →
      ((x >>> sh) &&& Bnd) = pop L R := by
    intro k x j maskBit sh Bnd L R hinv hj hmb hmb2 hsh hBnd hL hR
    rw [← hsh, ← hBnd, ← hL, ← hR]
    exact extract_lane (j := j) (maskBit := maskBit) hinv hj hmb hmb2
  have hm16 : m < 2 ^ 16384 := lt_trans hm_lt (Nat.pow_lt_pow_right (by decide) (by decide))
  unfold evalMask11 at heval
  rcases Nat.exists_eq_succ_of_ne_zero hm_ne with ⟨m', hm'⟩
  rw [hm'] at heval
  dsimp only at heval
  rw [← hm'] at heval
  -- Step through evalMask11 ONE forceNat at a time with generalize so M0..M11 are NEVER unfolded!
  have i0 : swarInv m 0 m := swarInv_zero hm16
  rw [forceNat_eq] at heval
  generalize hx1 : ((m &&& M0) + ((m >>> 1) &&& M0)) = x1 at heval
  have i1 : swarInv m 1 x1 := hx1 ▸ swarStepDouble_spec (by decide) i0
  rw [forceNat_eq] at heval
  generalize hx2 : ((x1 &&& M1) + ((x1 >>> 2) &&& M1)) = x2 at heval
  have i2 : swarInv m 2 x2 := hx2 ▸ swarStepDouble_spec (by decide) i1
  rw [forceNat_eq] at heval
  rw [hex0 2 x2 4 0xf 4 i2 (by decide) (by decide) rfl rfl (by decide)] at heval
  obtain ⟨hchk0, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx3 : ((x2 + (x2 >>> 4)) &&& M2) = x3 at heval
  have i3 : swarInv m 3 x3 := hx3 ▸ swarStepSingle_spec (by decide) (by decide) i2
  rw [forceNat_eq] at heval
  generalize hx4 : ((x3 + (x3 >>> 8)) &&& M3) = x4 at heval
  have i4 : swarInv m 4 x4 := hx4 ▸ swarStepSingle_spec (by decide) (by decide) i3
  rw [forceNat_eq] at heval
  rw [hex0 4 x4 5 0x1f 16 i4 (by decide) (by decide) rfl rfl (by decide)] at heval
  rw [forceNat_eq] at heval
  have hc1_eq : pop 1 16 - pop 1 4 = pop 4 16 := by
    have := card_filter_Ico_add m 1 4 16 (by decide) (by decide); dsimp [pop]; omega
  rw [hc1_eq, forceNat_eq] at heval
  obtain ⟨hchk1, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx5 : ((x4 + (x4 >>> 16)) &&& M4) = x5 at heval
  have i5 : swarInv m 5 x5 := hx5 ▸ swarStepSingle_spec (by decide) (by decide) i4
  rw [forceNat_eq] at heval
  generalize hx6 : ((x5 + (x5 >>> 32)) &&& M5) = x6 at heval
  have i6 : swarInv m 6 x6 := hx6 ▸ swarStepSingle_spec (by decide) (by decide) i5
  rw [forceNat_eq] at heval
  rw [hex0 6 x6 7 0x7f 64 i6 (by decide) (by decide) rfl rfl (by decide)] at heval
  rw [forceNat_eq] at heval
  have hc2_eq : pop 1 64 - pop 1 16 = pop 16 64 := by
    have := card_filter_Ico_add m 1 16 64 (by decide) (by decide); dsimp [pop]; omega
  rw [hc2_eq, forceNat_eq] at heval
  obtain ⟨hchk2, heval⟩ := peel _ _ heval
  rw [forceNat_eq, hexJ 6 x6 1 7 64 0x7f 64 128 i6 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk3, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx7 : ((x6 + (x6 >>> 64)) &&& M6) = x7 at heval
  have i7 : swarInv m 7 x7 := hx7 ▸ swarStepSingle_spec (by decide) (by decide) i6
  rw [forceNat_eq, hexJ 7 x7 1 8 128 0xff 128 256 i7 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk4, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx8 : ((x7 + (x7 >>> 128)) &&& M7) = x8 at heval
  have i8 : swarInv m 8 x8 := hx8 ▸ swarStepSingle_spec (by decide) (by decide) i7
  rw [forceNat_eq, hexJ 8 x8 1 9 256 0x1ff 256 512 i8 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk5, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx9 : ((x8 + (x8 >>> 256)) &&& M8) = x9 at heval
  have i9 : swarInv m 9 x9 := hx9 ▸ swarStepSingle_spec (by decide) (by decide) i8
  rw [forceNat_eq, hexJ 9 x9 1 10 512 0x3ff 512 1024 i9 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk6, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx10 : ((x9 + (x9 >>> 512)) &&& M9) = x10 at heval
  have i10 : swarInv m 10 x10 := hx10 ▸ swarStepSingle_spec (by decide) (by decide) i9
  rw [forceNat_eq, hexJ 10 x10 1 11 1024 0x7ff 1024 2048 i10 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk7, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx11 : ((x10 + (x10 >>> 1024)) &&& M10) = x11 at heval
  have i11 : swarInv m 11 x11 := hx11 ▸ swarStepSingle_spec (by decide) (by decide) i10
  rw [forceNat_eq, hexJ 11 x11 1 12 2048 0xfff 2048 4096 i11 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk8, heval⟩ := peel _ _ heval
  rw [forceNat_eq] at heval
  generalize hx12 : ((x11 + (x11 >>> 2048)) &&& M11) = x12 at heval
  have i12 : swarInv m 12 x12 := hx12 ▸ swarStepSingle_spec (by decide) (by decide) i11
  rw [forceNat_eq, hexJ 12 x12 1 13 4096 0x1fff 4096 8192 i12 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  obtain ⟨hchk9, heval⟩ := peel _ _ heval
  rw [forceNat_eq, hexJ 12 x12 2 13 8192 0x1fff 8192 12288 i12 (by decide) (by decide) (by decide) rfl rfl rfl rfl,
      forceNat_eq, forceNat_eq] at heval
  have hchk10 := heval
  -- Helper: given dmax ∈ [L, R), deduce the bound from chkBlk!
  set dmax := S.max' hSne
  have hdmax_mem : dmax ∈ S := max'_mem S hSne
  have hdmax_le : ∀ d ∈ S, d ≤ dmax := fun d hd => le_max' S d hd
  have hdmax_Icc : 1 ≤ dmax ∧ dmax ≤ M ∧ m.testBit dmax = true := by
    simp only [S, mem_filter, mem_Icc] at hdmax_mem
    exact ⟨hdmax_mem.1.1, hdmax_mem.1.2, hdmax_mem.2⟩
  have hfinish : ∀ L R k (s : ℕ), 1 ≤ L → L ≤ dmax → dmax < R →
      pop 1 R = k →
      (∑ d ∈ (Ico 1 R).filter (fun d => m.testBit d), (1 / √(d : ℝ))) ≤ (s : ℝ) / 1000 →
      chkBlk (Nhi + 1) (K10 * K10) B prod_b tot_mult L (pop L R) k s = true →
      (tot_mult : ℝ) * (S.card : ℝ) +
        (tot_mult : ℝ) * (∑ d ∈ S, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
    intro L R k s hL1 hLd hdR hk_eq hs_le hchk
    have hS_sub : S ⊆ (Ico 1 R).filter (fun d => m.testBit d) := by
      intro d hd
      have hdm := hdmax_le d hd
      simp only [S, mem_filter, mem_Icc, mem_Ico] at hd ⊢
      exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
    have hScard : S.card ≤ k := by rw [← hk_eq]; exact card_le_card hS_sub
    have hSsum : ∑ d ∈ S, (1 / √(d : ℝ)) ≤ (s : ℝ) / 1000 :=
      (sum_le_sum_of_subset_of_nonneg hS_sub (fun d _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))).trans hs_le
    have hc_pos : 1 ≤ pop L R := by
      apply Finset.card_pos.mpr
      exact ⟨dmax, mem_filter.mpr ⟨mem_Ico.mpr ⟨hLd, hdR⟩, hdmax_Icc.2.2⟩⟩
    have hLM : L ≤ M := le_trans hLd hdmax_Icc.2.1
    have hfac2' : fac ^ 2 * (100 * L : ℕ) ≤ (K10 * K10 : ℕ) := by
      have hLM_R : (100 * L : ℕ) ≤ (100 * M : ℕ) := Nat.mul_le_mul_left 100 hLM
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hLM_R) (sq_nonneg fac)) hfac2
    have hcb := chkBlk_sound hpb hL1 hc_pos hchk hfac0 hfac1 hfac2'
    have h1 : (tot_mult : ℝ) * (S.card : ℝ) ≤ (tot_mult : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hScard) (Nat.cast_nonneg _)
    have h2 : (tot_mult : ℝ) * (∑ d ∈ S, (1 / √(d : ℝ))) * fac ≤
        (tot_mult : ℝ) * ((s : ℝ) / 1000) * fac :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSsum (Nat.cast_nonneg _)) hfac0
    linarith
  -- Cumulative popcount & sum_inv_sqrt bounds for blocks 0..10
  have hb0 := sum_inv_sqrt_blk_le m 1 4 1000 (by decide) (by decide)
  have hb1 := sum_inv_sqrt_blk_le m 4 16 500 (by decide) (by decide)
  have hb2 := sum_inv_sqrt_blk_le m 16 64 250 (by decide) (by decide)
  have hb3 := sum_inv_sqrt_blk_le m 64 128 125 (by decide) (by decide)
  have hb4 := sum_inv_sqrt_blk_le m 128 256 89 (by decide) (by decide)
  have hb5 := sum_inv_sqrt_blk_le m 256 512 63 (by decide) (by decide)
  have hb6 := sum_inv_sqrt_blk_le m 512 1024 45 (by decide) (by decide)
  have hb7 := sum_inv_sqrt_blk_le m 1024 2048 32 (by decide) (by decide)
  have hb8 := sum_inv_sqrt_blk_le m 2048 4096 23 (by decide) (by decide)
  have hb9 := sum_inv_sqrt_blk_le m 4096 8192 16 (by decide) (by decide)
  have hb10 := sum_inv_sqrt_blk_le m 8192 12288 12 (by decide) (by decide)
  have hs0 : ∑ d ∈ (Ico 1 4).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 : ℕ) : ℝ) / 1000 := by push_cast; linarith
  have hs1 : ∑ d ∈ (Ico 1 16).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 4 16 (by decide) (by decide)]; push_cast; linarith
  have hs2 : ∑ d ∈ (Ico 1 64).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 16 64 (by decide) (by decide)]; push_cast at hs1 ⊢; linarith
  have hs3 : ∑ d ∈ (Ico 1 128).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 64 128 (by decide) (by decide)]; push_cast at hs2 ⊢; linarith
  have hs4 : ∑ d ∈ (Ico 1 256).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 128 256 (by decide) (by decide)]; push_cast at hs3 ⊢; linarith
  have hs5 : ∑ d ∈ (Ico 1 512).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 + pop 256 512 * 63 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 256 512 (by decide) (by decide)]; push_cast at hs4 ⊢; linarith
  have hs6 : ∑ d ∈ (Ico 1 1024).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 + pop 256 512 * 63 + pop 512 1024 * 45 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 512 1024 (by decide) (by decide)]; push_cast at hs5 ⊢; linarith
  have hs7 : ∑ d ∈ (Ico 1 2048).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 + pop 256 512 * 63 + pop 512 1024 * 45 + pop 1024 2048 * 32 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 1024 2048 (by decide) (by decide)]; push_cast at hs6 ⊢; linarith
  have hs8 : ∑ d ∈ (Ico 1 4096).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 + pop 256 512 * 63 + pop 512 1024 * 45 + pop 1024 2048 * 32 +
        pop 2048 4096 * 23 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 2048 4096 (by decide) (by decide)]; push_cast at hs7 ⊢; linarith
  have hs9 : ∑ d ∈ (Ico 1 8192).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 + pop 256 512 * 63 + pop 512 1024 * 45 + pop 1024 2048 * 32 +
        pop 2048 4096 * 23 + pop 4096 8192 * 16 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 4096 8192 (by decide) (by decide)]; push_cast at hs8 ⊢; linarith
  have hs10 : ∑ d ∈ (Ico 1 12288).filter (fun d => m.testBit d), (1 / √(d : ℝ)) ≤
      ((pop 1 4 * 1000 + pop 4 16 * 500 + pop 16 64 * 250 + pop 64 128 * 125 +
        pop 128 256 * 89 + pop 256 512 * 63 + pop 512 1024 * 45 + pop 1024 2048 * 32 +
        pop 2048 4096 * 23 + pop 4096 8192 * 16 + pop 8192 12288 * 12 : ℕ) : ℝ) / 1000 := by
    rw [sum_inv_sqrt_split m 1 8192 12288 (by decide) (by decide)]; push_cast at hs9 ⊢; linarith
  have hpop_add : ∀ a b c, a ≤ b → b ≤ c → pop a c = pop a b + pop b c :=
    fun a b c hab hbc => card_filter_Ico_add m a b c hab hbc
  have hk3 : pop 1 128 = pop 1 64 + pop 64 128 := hpop_add 1 64 128 (by decide) (by decide)
  have hk4 : pop 1 256 = pop 1 64 + pop 64 128 + pop 128 256 := by
    rw [hpop_add 1 128 256 (by decide) (by decide), hk3]
  have hk5 : pop 1 512 = pop 1 64 + pop 64 128 + pop 128 256 + pop 256 512 := by
    rw [hpop_add 1 256 512 (by decide) (by decide), hk4]
  have hk6 : pop 1 1024 = pop 1 64 + pop 64 128 + pop 128 256 + pop 256 512 + pop 512 1024 := by
    rw [hpop_add 1 512 1024 (by decide) (by decide), hk5]
  have hk7 : pop 1 2048 = pop 1 64 + pop 64 128 + pop 128 256 + pop 256 512 + pop 512 1024 + pop 1024 2048 := by
    rw [hpop_add 1 1024 2048 (by decide) (by decide), hk6]
  have hk8 : pop 1 4096 = pop 1 64 + pop 64 128 + pop 128 256 + pop 256 512 + pop 512 1024 + pop 1024 2048 + pop 2048 4096 := by
    rw [hpop_add 1 2048 4096 (by decide) (by decide), hk7]
  have hk9 : pop 1 8192 = pop 1 64 + pop 64 128 + pop 128 256 + pop 256 512 + pop 512 1024 + pop 1024 2048 + pop 2048 4096 + pop 4096 8192 := by
    rw [hpop_add 1 4096 8192 (by decide) (by decide), hk8]
  have hk10 : pop 1 12288 = pop 1 64 + pop 64 128 + pop 128 256 + pop 256 512 + pop 512 1024 + pop 1024 2048 + pop 2048 4096 + pop 4096 8192 + pop 8192 12288 := by
    rw [hpop_add 1 8192 12288 (by decide) (by decide), hk9]
  -- Case split on which of the 11 dyadic blocks contains dmax!
  by_cases h0 : dmax < 4
  · exact hfinish 1 4 _ _ (by decide) hdmax_Icc.1 h0 rfl hs0 hchk0
  by_cases h1 : dmax < 16
  · exact hfinish 4 16 _ _ (by decide) (by omega) h1 rfl hs1 hchk1
  by_cases h2 : dmax < 64
  · exact hfinish 16 64 _ _ (by decide) (by omega) h2 rfl hs2 hchk2
  by_cases h3 : dmax < 128
  · exact hfinish 64 128 _ _ (by decide) (by omega) h3 hk3 hs3 hchk3
  by_cases h4 : dmax < 256
  · exact hfinish 128 256 _ _ (by decide) (by omega) h4 hk4 hs4 hchk4
  by_cases h5 : dmax < 512
  · exact hfinish 256 512 _ _ (by decide) (by omega) h5 hk5 hs5 hchk5
  by_cases h6 : dmax < 1024
  · exact hfinish 512 1024 _ _ (by decide) (by omega) h6 hk6 hs6 hchk6
  by_cases h7 : dmax < 2048
  · exact hfinish 1024 2048 _ _ (by decide) (by omega) h7 hk7 hs7 hchk7
  by_cases h8 : dmax < 4096
  · exact hfinish 2048 4096 _ _ (by decide) (by omega) h8 hk8 hs8 hchk8
  by_cases h9 : dmax < 8192
  · exact hfinish 4096 8192 _ _ (by decide) (by omega) h9 hk9 hs9 hchk9
  · exact hfinish 8192 12288 _ _ (by decide) (by omega) (by omega) hk10 hs10 hchk10

-- =========================================================================
-- maxT, handleBig, and walkQR soundness
-- =========================================================================

def maxT (rem min_p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 20
  | (p, _) :: ps, prod, k =>
    if p < min_p then maxT rem min_p ps prod k
    else if prod * p ≤ rem then maxT rem min_p ps (prod * p) (k + 1)
    else k

def maxT2 (rem min_p : ℕ) (extra : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], prod, k => maxT rem min_p extra prod k
  | (p, _) :: rest, prod, k =>
    if prod * p ≤ rem then maxT2 rem min_p extra rest (prod * p) (k + 1)
    else k

def handleBig (Nhi Nhi1 K10sq B tStop : ℕ) (extra : List (ℕ × ℕ)) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, m, prod_b, mult, min_p =>
    forceNat (Nhi / prod_b) fun rem =>
    forceNat (maxT rem min_p extra 1 0) fun t =>
    if evalMask11 Nhi1 K10sq B prod_b (mult * (1 <<< t)) m then true
    else if t ≤ tStop then false
    else
      if !evalMask11 Nhi1 K10sq B prod_b (mult * (1 <<< tStop)) m then false
      else
        extra.all (fun (q1, m1) =>
          if q1 < min_p || q1 ^ (tStop + 1) > rem then true
          else forceNat (m &&& m1) fun m' =>
            forceNat (prod_b * q1) fun pb' =>
            forceNat (mult * 2) fun mu' =>
            handleBig Nhi Nhi1 K10sq B tStop extra fuel m' pb' mu' (q1 + 1))

def walkQR (Nhi Nhi1 K10sq B tStop minExtra : ℕ) (extra : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], m, prod_b, mult => handleBig Nhi Nhi1 K10sq B tStop extra 6 m prod_b mult minExtra
  | (q, mq) :: rest, m, prod_b, mult =>
    forceNat (Nhi / prod_b) fun rem =>
    forceNat (maxT2 rem minExtra extra ((q, mq) :: rest) 1 0) fun trem =>
    if evalMask11 Nhi1 K10sq B prod_b (mult * (1 <<< trem)) m then true
    else
      walkQR Nhi Nhi1 K10sq B tStop minExtra extra rest m prod_b mult &&
      (if prod_b * q ≤ Nhi then
        forceNat (m &&& mq) fun m' =>
        forceNat (prod_b * q) fun pb' =>
        forceNat (mult * 2) fun mu' =>
        walkQR Nhi Nhi1 K10sq B tStop minExtra extra rest m' pb' mu'
      else true)

-- Clean sorted-list lower bound on product of a Finset of primes!
private lemma prod_le_prod_finset_of_sorted :
    ∀ (L : List ℕ) (S : Finset ℕ), L.Pairwise (· < ·) →
      (∀ p ∈ S, 1 ≤ p) →
      (∀ p ∈ S, p ∈ L ∨ ∀ q ∈ L, q < p) →
      L.length ≤ S.card →
      L.prod ≤ ∏ p ∈ S, p := by
  intro L
  induction L with
  | nil =>
    intro S _ hS1 _ _
    simp only [List.prod_nil]
    exact Finset.one_le_prod' hS1
  | cons a rest ih =>
    intro S hpw hS1 hcov hlen
    rw [List.pairwise_cons] at hpw
    have hSne : S.Nonempty := Finset.card_pos.mp (by simp only [List.length_cons] at hlen; omega)
    set m := S.min' hSne
    have hm_mem : m ∈ S := min'_mem S hSne
    have ham : a ≤ m := by
      rcases hcov m hm_mem with hmem | hgt
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · exact le_rfl
        · exact (hpw.1 m hrest).le
      · exact (hgt a (List.mem_cons_self ..)).le
    set S' := S.erase m
    have hS'_card : rest.length ≤ S'.card := by
      rw [card_erase_of_mem hm_mem]
      simp only [List.length_cons] at hlen; omega
    have hS'_1 : ∀ p ∈ S', 1 ≤ p := fun p hp => hS1 p (mem_of_mem_erase hp)
    have hS'_cov : ∀ p ∈ S', p ∈ rest ∨ ∀ q ∈ rest, q < p := by
      intro p hp
      have hpS : p ∈ S := mem_of_mem_erase hp
      have hpne : p ≠ m := ne_of_mem_erase hp
      have hmp : m < p := lt_of_le_of_ne (min'_le S p hpS) hpne.symm
      rcases hcov p hpS with hmem | hgt
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hrest
        · omega
        · exact Or.inl hrest
      · exact Or.inr (fun q hq => hgt q (List.mem_cons_of_mem a hq))
    have hih := ih S' hpw.2 hS'_1 hS'_cov hS'_card
    rw [List.prod_cons, ← Finset.mul_prod_erase S (fun x => x) hm_mem]
    exact Nat.mul_le_mul ham hih

private lemma card_lt_20_of_prod_lt {F : Finset ℕ} (hF3 : ∀ p ∈ F, 3 ≤ p)
    (hprod : ∏ p ∈ F, p < 3 ^ 20) : F.card ≤ 20 := by
  have h1 : 3 ^ F.card ≤ ∏ p ∈ F, p := by
    calc 3 ^ F.card = ∏ _p ∈ F, 3 := by rw [prod_const]
      _ ≤ ∏ p ∈ F, p := prod_le_prod' hF3
  by_contra hgt; push Not at hgt
  have h2 : 3 ^ 20 ≤ 3 ^ F.card := Nat.pow_le_pow_right (by decide) (by omega)
  omega

private lemma maxT_go_le (rem min_p : ℕ) (hrem : rem < 3 ^ 20) (F : Finset ℕ)
    (hF3 : ∀ p ∈ F, 3 ≤ p) (hFprod : ∏ p ∈ F, p ≤ rem) :
    ∀ (ps : List (ℕ × ℕ)) (acc : List ℕ),
      (acc ++ ps.map Prod.fst).Pairwise (· < ·) →
      (∀ q ∈ ps.map Prod.fst, q < min_p → q ∉ F) →
      (∀ p ∈ F, ∀ q ∈ ps.map Prod.fst, p ≤ q → p ∈ acc ++ ps.map Prod.fst) →
      F.card ≤ maxT rem min_p ps acc.prod acc.length := by
  intro ps
  induction ps with
  | nil =>
    intro acc _ _ _
    unfold maxT
    exact card_lt_20_of_prod_lt hF3 (lt_of_le_of_lt hFprod hrem)
  | cons hd rest ih =>
    rcases hd with ⟨p, mp⟩
    intro acc hpw hskip hcov
    unfold maxT
    split_ifs with hlt hle
    · have hp_not : p ∉ F := hskip p (List.mem_cons_self ..) hlt
      have hpw' : (acc ++ rest.map Prod.fst).Pairwise (· < ·) := by
        simp only [List.map_cons] at hpw
        exact hpw.sublist (List.Sublist.append_left (List.sublist_cons_self p _) acc)
      have hskip' : ∀ q ∈ rest.map Prod.fst, q < min_p → q ∉ F :=
        fun q hq => hskip q (List.mem_cons_of_mem p hq)
      have hcov' : ∀ q ∈ F, ∀ r ∈ rest.map Prod.fst, q ≤ r → q ∈ acc ++ rest.map Prod.fst := by
        intro q hq r hr hqr
        have hmem := hcov q hq r (List.mem_cons_of_mem p hr) hqr
        simp only [List.map_cons, List.mem_append, List.mem_cons] at hmem ⊢
        rcases hmem with ha | rfl | hr'
        · exact Or.inl ha
        · exact absurd hq hp_not
        · exact Or.inr hr'
      exact ih acc hpw' hskip' hcov'
    · have hacc_eq : (acc ++ [p]).prod = acc.prod * p := by simp
      have hlen_eq : (acc ++ [p]).length = acc.length + 1 := by simp
      rw [← hacc_eq, ← hlen_eq]
      apply ih (acc ++ [p])
      · simpa [List.append_assoc] using hpw
      · exact fun q hq => hskip q (List.mem_cons_of_mem p hq)
      · intro q hq r hr hqr
        have hmem := hcov q hq r (List.mem_cons_of_mem p hr) hqr
        simpa [List.append_assoc] using hmem
    · by_contra hgt; push Not at hgt
      set L := acc ++ [p]
      have hL_pw : L.Pairwise (· < ·) := by
        have hsub : L.Sublist (acc ++ (p :: rest.map Prod.fst)) :=
          List.Sublist.append_left (List.Sublist.cons_cons p (List.nil_sublist _)) acc
        exact hpw.sublist hsub
      have hL_cov : ∀ q ∈ F, q ∈ L ∨ ∀ x ∈ L, x < q := by
        intro q hq
        by_cases hqp : q ≤ p
        · left
          have hmem := hcov q hq p (List.mem_cons_self ..) hqp
          simp only [List.map_cons, List.mem_append, List.mem_cons] at hmem
          rcases hmem with ha | rfl | hrest
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · have hpw_r : (p :: rest.map Prod.fst).Pairwise (· < ·) :=
              hpw.sublist (List.sublist_append_right acc _)
            rw [List.pairwise_cons] at hpw_r
            have := hpw_r.1 q hrest; omega
        · right
          intro x hx
          have hxp : x ≤ p := by
            simp only [L, List.mem_append, List.mem_singleton] at hx
            rcases hx with ha | rfl
            · have hsub := hL_pw
              rw [List.pairwise_append] at hsub
              exact (hsub.2.2 x ha p (List.mem_singleton_self _)).le
            · exact le_rfl
          omega
      have hL_len : L.length ≤ F.card := by simp [L]; omega
      have hL_prod := prod_le_prod_finset_of_sorted L F hL_pw (fun q hq => by have := hF3 q hq; omega) hL_cov hL_len
      simp only [L, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hL_prod
      omega

private lemma maxT2_go_le (rem minExtra : ℕ) (hrem : rem < 3 ^ 20) (extra : List (ℕ × ℕ))
    (hextra_ge : ∀ q ∈ extra.map Prod.fst, minExtra ≤ q)
    (F : Finset ℕ) (hF3 : ∀ p ∈ F, 3 ≤ p) (hFprod : ∏ p ∈ F, p ≤ rem) :
    ∀ (rest : List (ℕ × ℕ)) (acc : List ℕ),
      (acc ++ rest.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·) →
      (∀ p ∈ F, ∀ q ∈ rest.map Prod.fst ++ extra.map Prod.fst, p ≤ q →
        p ∈ acc ++ rest.map Prod.fst ++ extra.map Prod.fst) →
      F.card ≤ maxT2 rem minExtra extra rest acc.prod acc.length := by
  intro rest
  induction rest with
  | nil =>
    intro acc hpw hcov
    unfold maxT2
    apply maxT_go_le rem minExtra hrem F hF3 hFprod extra acc
    · simpa using hpw
    · intro q hq hlt; have := hextra_ge q hq; omega
    · intro p hp q hq hpq; simpa using hcov p hp q (by simpa using hq) hpq
  | cons hd tail ih =>
    rcases hd with ⟨p, mp⟩
    intro acc hpw hcov
    unfold maxT2
    split_ifs with hle
    · have hacc_eq : (acc ++ [p]).prod = acc.prod * p := by simp
      have hlen_eq : (acc ++ [p]).length = acc.length + 1 := by simp
      rw [← hacc_eq, ← hlen_eq]
      apply ih (acc ++ [p])
      · simpa [List.append_assoc] using hpw
      · intro q hq r hr hqr
        have hmem := hcov q hq r (by simp only [List.map_cons, List.cons_append, List.mem_cons]; exact Or.inr hr) hqr
        simpa [List.append_assoc] using hmem
    · by_contra hgt; push Not at hgt
      set L := acc ++ [p]
      have hpw' : (acc ++ (p :: (tail.map Prod.fst ++ extra.map Prod.fst))).Pairwise (· < ·) := by
        simpa [List.append_assoc] using hpw
      have hL_pw : L.Pairwise (· < ·) :=
        hpw'.sublist (List.Sublist.append_left (List.Sublist.cons_cons p (List.nil_sublist _)) acc)
      have hL_cov : ∀ q ∈ F, q ∈ L ∨ ∀ x ∈ L, x < q := by
        intro q hq
        by_cases hqp : q ≤ p
        · left
          have hmem := hcov q hq p (by simp) hqp
          simp only [List.map_cons, List.append_assoc, List.cons_append, List.mem_append, List.mem_cons] at hmem
          rcases hmem with ha | rfl | hrest
          · exact List.mem_append_left _ ha
          · exact List.mem_append_right _ (List.mem_singleton_self _)
          · have hpw_r : (p :: (tail.map Prod.fst ++ extra.map Prod.fst)).Pairwise (· < ·) :=
              hpw'.sublist (List.sublist_append_right acc _)
            rw [List.pairwise_cons] at hpw_r
            have hmem_r : q ∈ tail.map Prod.fst ++ extra.map Prod.fst := by
              rw [List.mem_append]; exact hrest
            have := hpw_r.1 q hmem_r; omega
        · right
          intro x hx
          have hxp : x ≤ p := by
            simp only [L, List.mem_append, List.mem_singleton] at hx
            rcases hx with ha | rfl
            · have hsub := hL_pw
              rw [List.pairwise_append] at hsub
              exact (hsub.2.2 x ha p (List.mem_singleton_self _)).le
            · exact le_rfl
          omega
      have hL_len : L.length ≤ F.card := by simp [L]; omega
      have hL_prod := prod_le_prod_finset_of_sorted L F hL_pw (fun q hq => by have := hF3 q hq; omega) hL_cov hL_len
      simp only [L, List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hL_prod
      omega

-- Now prove handleBig_sound and walkQR_sound!
-- Helper: product of prod_b and F divides b when prod_b ∣ b, ∀ p ∈ F, p ∣ b ∧ p.Prime ∧ ¬ p ∣ prod_b.
private lemma mul_prod_dvd_of_disj {b prod_b : ℕ} {F : Finset ℕ}
    (hpb : prod_b ∣ b) (hF : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b) :
    prod_b * (∏ p ∈ F, p) ∣ b := by
  have hFdvd : (∏ p ∈ F, p) ∣ b := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert a s has ih =>
      rw [prod_insert has]
      have ha := hF a (mem_insert_self a s)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
        rw [Nat.coprime_prod_right_iff]
        intro q hq
        have hq' := hF q (mem_insert_of_mem hq)
        exact (Nat.coprime_primes ha.1 hq'.1).mpr (fun h => has (h ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd ha.2.1 (ih (fun q hq => hF q (mem_insert_of_mem hq)))
  have hcop : Nat.Coprime prod_b (∏ p ∈ F, p) := by
    rw [Nat.coprime_prod_right_iff]
    intro p hp
    have hp' := hF p hp
    exact (Nat.Prime.coprime_iff_not_dvd hp'.1).mpr hp'.2.2 |>.symm
  exact hcop.mul_dvd_of_dvd_of_dvd hpb hFdvd

lemma handleBig_sound {Nhi K10 B tStop D b M rho : ℕ} {fac : ℝ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hM : M ≤ D) (hb1 : 1 ≤ b) (hbN : b ≤ Nhi)
    (hfac0 : 0 ≤ fac)
    (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    (hS_qr : ∀ d ∈ S_valid, ∀ q, q.Prime → q ∣ b → q ≠ 2 → (qrMask D q).testBit d = true)
    (extra : List (ℕ × ℕ)) (minExtra : ℕ) (hminE : 3 ≤ minExtra)
    (hextra_pw : (extra.map Prod.fst).Pairwise (· < ·))
    (hextra_mem : ∀ e ∈ extra, e.1.Prime ∧ minExtra ≤ e.1 ∧ e.2 = qrMask D e.1)
    (hextra_cov : ∀ p, p.Prime → minExtra ≤ p → ∀ q ∈ extra.map Prod.fst, p ≤ q → p ∈ extra.map Prod.fst)
    (hextra_pow : ∀ p, p.Prime → minExtra ≤ p → p ^ (tStop + 1) ≤ Nhi → p ∈ extra.map Prod.fst) :
    ∀ fuel m prod_b mult min_p,
      minExtra ≤ min_p →
      1 ≤ prod_b → prod_b ∣ b →
      (∀ p ∈ prod_b.primeFactors, p < min_p) →
      rho ≤ mult * 2 ^ (b.primeFactors.filter (fun p => min_p ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ d ∈ S_valid, m.testBit d = true) →
      handleBig Nhi (Nhi + 1) (K10 * K10) B tStop extra fuel m prod_b mult min_p = true →
      (rho : ℝ) * (S_valid.card : ℝ) +
        (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  intro fuel
  induction fuel with
  | zero => intro m prod_b mult min_p _ _ _ _ _ _ _ _ h; simp [handleBig] at h
  | succ fuel ih =>
    intro m prod_b mult min_p hmin_le hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hhb
    unfold handleBig at hhb
    simp only [forceNat_eq] at hhb
    set rem := Nhi / prod_b
    set F := b.primeFactors.filter (fun p => min_p ≤ p)
    set t := maxT rem min_p extra 1 0
    have hF_prop : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b := by
      intro p hp
      simp only [F, mem_filter, Nat.mem_primeFactors] at hp
      refine ⟨hp.1.1, hp.1.2.1, fun hd => ?_⟩
      have hmem : p ∈ prod_b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1.1, hd, by omega⟩
      have := hpb_lt p hmem; omega
    have hprod_le_rem : ∏ p ∈ F, p ≤ rem := by
      have hdvd := mul_prod_dvd_of_disj hpb_dvd hF_prop
      have hle : prod_b * (∏ p ∈ F, p) ≤ Nhi := (Nat.le_of_dvd (by omega) hdvd).trans hbN
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
    have hF3 : ∀ p ∈ F, 3 ≤ p := by
      intro p hp; simp only [F, mem_filter] at hp; omega
    have hF_le_t : F.card ≤ t := by
      have hrem_lt : rem < 3 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hNhi_lt
      simpa using maxT_go_le rem min_p hrem_lt F hF3 hprod_le_rem extra []
        (by simpa using hextra_pw)
        (fun q _ hlt hqF => by simp only [F, mem_filter] at hqF; omega)
        (fun p hp q hq hpq => by
          simp only [F, mem_filter, Nat.mem_primeFactors] at hp
          simpa using hextra_cov p hp.1.1 (by omega) q hq hpq)
    have hfac1' : fac ^ 2 * (prod_b : ℝ) ≤ (Nhi + 1 : ℕ) := by
      have hpb_le_b : prod_b ≤ b := Nat.le_of_dvd (by omega) hpb_dvd
      exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hpb_le_b) (sq_nonneg fac)) hfac1
    have hS_sub_m : S_valid ⊆ (Icc 1 M).filter (fun d => m.testBit d) :=
      fun d hd => mem_filter.mpr ⟨hS_sub hd, hm_cov d hd⟩
    have hfinish_mult : ∀ mult_eff, rho ≤ mult_eff →
        evalMask11 (Nhi + 1) (K10 * K10) B prod_b mult_eff m = true →
        (rho : ℝ) * (S_valid.card : ℝ) +
          (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
      intro mult_eff hle_eff hev
      have hmain := evalMask11_sound hpb1 hm_lt hm0 (le_trans hM hD) hev hfac0 hfac1' hfac2
      have hcard : S_valid.card ≤ ((Icc 1 M).filter (fun d => m.testBit d)).card := card_le_card hS_sub_m
      have hsum : ∑ d ∈ S_valid, (1 / √(d : ℝ)) ≤
          ∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hS_sub_m (fun d _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
      have h1 : (rho : ℝ) * (S_valid.card : ℝ) ≤
          (mult_eff : ℝ) * ((((Icc 1 M).filter (fun d => m.testBit d)).card : ℕ) : ℝ) :=
        mul_le_mul (by exact_mod_cast hle_eff) (by exact_mod_cast hcard) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤
          (mult_eff : ℝ) * (∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ))) * fac := by
        apply mul_le_mul_of_nonneg_right _ hfac0
        exact mul_le_mul (by exact_mod_cast hle_eff) hsum
          (sum_nonneg (fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))) (Nat.cast_nonneg _)
      linarith
    -- Check Branch 1: evalMask11 with mult * 2^t passed!
    by_cases hev_t : evalMask11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< t)) m = true
    · apply hfinish_mult (mult * (1 <<< t)) _ hev_t
      rw [Nat.shiftLeft_eq, one_mul]
      exact le_trans hrho (Nat.mul_le_mul_left mult (Nat.pow_le_pow_right (by decide) hF_le_t))
    · rw [if_neg hev_t] at hhb
      by_cases ht_le : t ≤ tStop
      · rw [if_pos ht_le] at hhb; simp at hhb
      · rw [if_neg ht_le] at hhb
        have hev_ts : evalMask11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< tStop)) m = true := by
          by_contra hne
          have hf : evalMask11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< tStop)) m = false :=
            Bool.eq_false_iff.mpr hne
          simp [hf] at hhb
        simp only [hev_ts, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hhb
        -- Split on F.card ≤ tStop vs tStop + 1 ≤ F.card!
        by_cases hF_small : F.card ≤ tStop
        · apply hfinish_mult (mult * (1 <<< tStop)) _ hev_ts
          rw [Nat.shiftLeft_eq, one_mul]
          exact le_trans hrho (Nat.mul_le_mul_left mult (Nat.pow_le_pow_right (by decide) hF_small))
        · push Not at hF_small
          have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
          set q1 := F.min' hFne
          have hq1_mem : q1 ∈ F := min'_mem F hFne
          have hq1_prop := hF_prop q1 hq1_mem
          have hq1_ge : min_p ≤ q1 := (mem_filter.mp hq1_mem).2
          have hq1_pow : q1 ^ (tStop + 1) ≤ rem := by
            have hpow_le : q1 ^ F.card ≤ ∏ p ∈ F, p := by
              calc q1 ^ F.card = ∏ _p ∈ F, q1 := by rw [prod_const]
                _ ≤ ∏ p ∈ F, p := prod_le_prod' (fun p hp => min'_le F p hp)
            have hpow_mono : q1 ^ (tStop + 1) ≤ q1 ^ F.card :=
              Nat.pow_le_pow_right hq1_prop.1.pos (by omega)
            exact le_trans (le_trans hpow_mono hpow_le) hprod_le_rem
          have hq1_in : q1 ∈ extra.map Prod.fst :=
            hextra_pow q1 hq1_prop.1 (by omega) (le_trans hq1_pow (Nat.div_le_self _ _))
          rw [List.mem_map] at hq1_in
          obtain ⟨⟨q1', m1⟩, hpair_mem, hq1_eq⟩ := hq1_in
          dsimp only at hq1_eq; subst hq1_eq
          have hm1_eq : m1 = qrMask D q1 := (hextra_mem (q1, m1) hpair_mem).2.2
          rw [List.all_eq_true] at hhb
          have hrec := hhb (q1, m1) hpair_mem
          dsimp only at hrec
          have hcond_false : (decide (q1 < min_p) || decide (q1 ^ (tStop + 1) > rem)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
          simp only [hcond_false, Bool.false_eq_true, ↓reduceIte] at hrec
          -- Check all invariants for the recursive call with (m &&& m1, prod_b * q1, mult * 2, q1 + 1)!
          have hpb'_dvd : prod_b * q1 ∣ b := by
            have hcop : Nat.Coprime prod_b q1 :=
              ((Nat.Prime.coprime_iff_not_dvd hq1_prop.1).mpr hq1_prop.2.2).symm
            exact hcop.mul_dvd_of_dvd_of_dvd hpb_dvd hq1_prop.2.1
          have hpb'_lt : ∀ p ∈ (prod_b * q1).primeFactors, p < q1 + 1 := by
            intro p hp
            rw [Nat.primeFactors_mul (by omega) hq1_prop.1.ne_zero, mem_union] at hp
            rcases hp with h1 | h2
            · have := hpb_lt p h1; omega
            · rw [hq1_prop.1.primeFactors, mem_singleton] at h2; omega
          have hF'_eq : b.primeFactors.filter (fun p => q1 + 1 ≤ p) = F.erase q1 := by
            ext p
            simp only [F, mem_erase, mem_filter]
            constructor
            · rintro ⟨hp, hge⟩; exact ⟨by omega, hp, by omega⟩
            · rintro ⟨hne, hp, hge⟩
              have hle : q1 ≤ p := min'_le F p (mem_filter.mpr ⟨hp, hge⟩)
              exact ⟨hp, by omega⟩
          have hrho' : rho ≤ mult * 2 * 2 ^ (b.primeFactors.filter (fun p => q1 + 1 ≤ p)).card := by
            rw [hF'_eq, card_erase_of_mem hq1_mem]
            have hpow : 2 * 2 ^ (F.card - 1) = 2 ^ F.card := by
              rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            calc rho ≤ mult * 2 ^ F.card := hrho
              _ = mult * (2 * 2 ^ (F.card - 1)) := by rw [hpow]
              _ = mult * 2 * 2 ^ (F.card - 1) := by ring
          have hm'_lt : (m &&& m1) < 2 ^ 12288 := land_lt_two_pow_left hm_lt
          have hm'_0 : (m &&& m1).testBit 0 = false := by rw [Nat.testBit_land, hm0, Bool.false_and]
          have hm'_cov : ∀ d ∈ S_valid, (m &&& m1).testBit d = true := by
            intro d hd
            rw [Nat.testBit_land, hm_cov d hd, hm1_eq,
              hS_qr d hd q1 hq1_prop.1 hq1_prop.2.1 (by omega), Bool.and_true]
          exact ih (m &&& m1) (prod_b * q1) (mult * 2) (q1 + 1) (by omega)
            (Nat.mul_pos hpb1 hq1_prop.1.pos) hpb'_dvd hpb'_lt hrho' hm'_lt hm'_0 hm'_cov hrec

lemma walkQR_sound {Nhi K10 B tStop minExtra D b M rho : ℕ} {fac : ℝ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hM : M ≤ D) (hb1 : 1 ≤ b) (hbN : b ≤ Nhi)
    (hfac0 : 0 ≤ fac)
    (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    (hS_qr : ∀ d ∈ S_valid, ∀ q, q.Prime → q ∣ b → q ≠ 2 → (qrMask D q).testBit d = true)
    (extra : List (ℕ × ℕ)) (hminE : 3 ≤ minExtra)
    (hextra_pw : (extra.map Prod.fst).Pairwise (· < ·))
    (hextra_mem : ∀ e ∈ extra, e.1.Prime ∧ minExtra ≤ e.1 ∧ e.2 = qrMask D e.1)
    (hextra_cov : ∀ p, p.Prime → minExtra ≤ p → ∀ q ∈ extra.map Prod.fst, p ≤ q → p ∈ extra.map Prod.fst)
    (hextra_pow : ∀ p, p.Prime → minExtra ≤ p → p ^ (tStop + 1) ≤ Nhi → p ∈ extra.map Prod.fst) :
    ∀ (small : List (ℕ × ℕ)) (m prod_b mult : ℕ),
      (small.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·) →
      (∀ e ∈ small, e.1.Prime ∧ 3 ≤ e.1 ∧ e.1 < minExtra ∧ e.2 = qrMask D e.1) →
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b ∨ p ∈ small.map Prod.fst) →
      1 ≤ prod_b → prod_b ∣ b →
      (∀ p ∈ prod_b.primeFactors, p < minExtra ∧ p ∉ small.map Prod.fst) →
      rho ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ small.map Prod.fst ∨ minExtra ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ d ∈ S_valid, m.testBit d = true) →
      walkQR Nhi (Nhi + 1) (K10 * K10) B tStop minExtra extra small m prod_b mult = true →
      (rho : ℝ) * (S_valid.card : ℝ) +
        (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  intro small
  induction small with
  | nil =>
    intro m prod_b mult _ _ _ hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hwalk
    unfold walkQR at hwalk
    have hF_eq : b.primeFactors.filter (fun p => p ∈ ([] : List (ℕ × ℕ)).map Prod.fst ∨ minExtra ≤ p) =
        b.primeFactors.filter (fun p => minExtra ≤ p) := by
      apply filter_congr; intro p _; simp
    rw [hF_eq] at hrho
    exact handleBig_sound hNhi_lt hD hM hb1 hbN hfac0 hfac1 hfac2 S_valid hS_sub hS_qr
      extra minExtra hminE hextra_pw hextra_mem hextra_cov hextra_pow
      6 m prod_b mult minExtra le_rfl hpb1 hpb_dvd (fun p hp => (hpb_lt p hp).1)
      hrho hm_lt hm0 hm_cov hwalk
  | cons hd rest ih =>
    rcases hd with ⟨q, mq⟩
    intro m prod_b mult hpw hsm_mem hsm_cov hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hwalk
    unfold walkQR at hwalk
    simp only [forceNat_eq] at hwalk
    set rem := Nhi / prod_b
    set F := b.primeFactors.filter (fun p => p ∈ ((q, mq) :: rest).map Prod.fst ∨ minExtra ≤ p)
    set trem := maxT2 rem minExtra extra ((q, mq) :: rest) 1 0
    have hq_prop := hsm_mem (q, mq) (List.mem_cons_self ..)
    dsimp only at hq_prop
    -- First check early-pruning branch!
    have hF_prop : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b := by
      intro p hp
      simp only [F, mem_filter, Nat.mem_primeFactors] at hp
      refine ⟨hp.1.1, hp.1.2.1, fun hd => ?_⟩
      have hmem : p ∈ prod_b.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1.1, hd, by omega⟩
      have hlt := hpb_lt p hmem
      rcases hp.2 with h1 | h2
      · exact hlt.2 h1
      · omega
    have hprod_le_rem : ∏ p ∈ F, p ≤ rem := by
      have hdvd := mul_prod_dvd_of_disj hpb_dvd hF_prop
      have hle : prod_b * (∏ p ∈ F, p) ≤ Nhi := (Nat.le_of_dvd (by omega) hdvd).trans hbN
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
    have hF3 : ∀ p ∈ F, 3 ≤ p := by
      intro p hp
      simp only [F, mem_filter, List.map_cons, List.mem_cons] at hp
      rcases hp.2 with (rfl | hrest) | hge
      · exact hq_prop.2.1
      · rw [List.mem_map] at hrest
        obtain ⟨e, he, rfl⟩ := hrest
        exact (hsm_mem e (List.mem_cons_of_mem _ he)).2.1
      · omega
    have hF_le_trem : F.card ≤ trem := by
      have hrem_lt : rem < 3 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hNhi_lt
      simpa using maxT2_go_le rem minExtra hrem_lt extra
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx; exact (hextra_mem e he).2.1)
        F hF3 hprod_le_rem ((q, mq) :: rest) []
        (by simpa using hpw)
        (fun p hp r hr hpr => by
          simp only [F, mem_filter, Nat.mem_primeFactors] at hp
          simp only [List.nil_append]
          rcases hp.2 with h1 | h2
          · exact List.mem_append_left _ h1
          · rw [List.mem_append] at hr
            rcases hr with hr1 | hr2
            · rw [List.mem_map] at hr1
              obtain ⟨e, he, rfl⟩ := hr1
              have := (hsm_mem e he).2.2.1; omega
            · exact List.mem_append_right _ (hextra_cov p hp.1.1 h2 r hr2 hpr))
    by_cases hev_tr : evalMask11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< trem)) m = true
    · have hfac1' : fac ^ 2 * (prod_b : ℝ) ≤ (Nhi + 1 : ℕ) :=
        le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_dvd (by omega) hpb_dvd) (sq_nonneg fac)) hfac1
      have hS_sub_m : S_valid ⊆ (Icc 1 M).filter (fun d => m.testBit d) :=
        fun d hd => mem_filter.mpr ⟨hS_sub hd, hm_cov d hd⟩
      have hmain := evalMask11_sound hpb1 hm_lt hm0 (le_trans hM hD) hev_tr hfac0 hfac1' hfac2
      have hrho_le : rho ≤ mult * (1 <<< trem) := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact le_trans hrho (Nat.mul_le_mul_left mult (Nat.pow_le_pow_right (by decide) hF_le_trem))
      have hcard : S_valid.card ≤ ((Icc 1 M).filter (fun d => m.testBit d)).card := card_le_card hS_sub_m
      have hsum : ∑ d ∈ S_valid, (1 / √(d : ℝ)) ≤
          ∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hS_sub_m (fun d _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
      have h1 : (rho : ℝ) * (S_valid.card : ℝ) ≤
          ((mult * (1 <<< trem) : ℕ) : ℝ) * ((((Icc 1 M).filter (fun d => m.testBit d)).card : ℕ) : ℝ) :=
        mul_le_mul (by exact_mod_cast hrho_le) (by exact_mod_cast hcard) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h2 : (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤
          ((mult * (1 <<< trem) : ℕ) : ℝ) *
            (∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ))) * fac := by
        apply mul_le_mul_of_nonneg_right _ hfac0
        exact mul_le_mul (by exact_mod_cast hrho_le) hsum
          (sum_nonneg (fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))) (Nat.cast_nonneg _)
      linarith
    · rw [if_neg hev_tr, Bool.and_eq_true] at hwalk
      obtain ⟨hwalk_no, hwalk_yes⟩ := hwalk
      have hpw_rest : (rest.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·) := by
        simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hpw
        exact hpw.2
      have hsm_mem_rest : ∀ e ∈ rest, e.1.Prime ∧ 3 ≤ e.1 ∧ e.1 < minExtra ∧ e.2 = qrMask D e.1 :=
        fun e he => hsm_mem e (List.mem_cons_of_mem _ he)
      have hq_not_rest : q ∉ rest.map Prod.fst := by
        simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hpw
        intro hmem
        have := hpw.1 q (List.mem_append_left _ hmem); omega
      -- Split on q ∣ b vs ¬ q ∣ b!
      by_cases hqb : q ∣ b
      · -- q ∣ b: take the right branch!
        have hq_not_pb : ¬ q ∣ prod_b := fun hd =>
          (hpb_lt q (Nat.mem_primeFactors.mpr ⟨hq_prop.1, hd, by omega⟩)).2 (List.mem_cons_self ..)
        have hpb'_dvd : prod_b * q ∣ b :=
          ((Nat.Prime.coprime_iff_not_dvd hq_prop.1).mpr hq_not_pb).symm.mul_dvd_of_dvd_of_dvd hpb_dvd hqb
        have hpb'_le : prod_b * q ≤ Nhi := (Nat.le_of_dvd (by omega) hpb'_dvd).trans hbN
        simp only [hpb'_le, ↓reduceIte] at hwalk_yes
        have hq_in_F : q ∈ F := by
          simp only [F, mem_filter, Nat.mem_primeFactors]
          exact ⟨⟨hq_prop.1, hqb, by omega⟩, Or.inl (List.mem_cons_self ..)⟩
        have hF'_eq : b.primeFactors.filter (fun p => p ∈ rest.map Prod.fst ∨ minExtra ≤ p) = F.erase q := by
          ext p
          simp only [F, mem_erase, mem_filter, List.map_cons, List.mem_cons]
          constructor
          · rintro ⟨hp, h1 | h2⟩
            · exact ⟨fun heq => hq_not_rest (heq ▸ h1), hp, Or.inl (Or.inr h1)⟩
            · exact ⟨by have := hq_prop.2.2.1; omega, hp, Or.inr h2⟩
          · rintro ⟨hne, hp, (rfl | hrest) | hge⟩
            · exact absurd rfl hne
            · exact ⟨hp, Or.inl hrest⟩
            · exact ⟨hp, Or.inr hge⟩
        have hrho' : rho ≤ mult * 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ rest.map Prod.fst ∨ minExtra ≤ p)).card := by
          rw [hF'_eq, card_erase_of_mem hq_in_F]
          have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨q, hq_in_F⟩
          have hpow : 2 * 2 ^ (F.card - 1) = 2 ^ F.card := by
            rw [← pow_succ', Nat.sub_add_cancel hFpos]
          calc rho ≤ mult * 2 ^ F.card := hrho
            _ = mult * (2 * 2 ^ (F.card - 1)) := by rw [hpow]
            _ = mult * 2 * 2 ^ (F.card - 1) := by ring
        have hsm_cov' : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b * q ∨ p ∈ rest.map Prod.fst := by
          intro p hp hp2 hplt
          rcases hsm_cov p hp hp2 hplt with hd | hmem
          · exact Or.inl (dvd_mul_of_dvd_left hd q)
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · exact Or.inl (dvd_mul_left p prod_b)
            · exact Or.inr hrest
        have hpb'_lt : ∀ p ∈ (prod_b * q).primeFactors, p < minExtra ∧ p ∉ rest.map Prod.fst := by
          intro p hp
          rw [Nat.primeFactors_mul (by omega) hq_prop.1.ne_zero, mem_union] at hp
          rcases hp with h1 | h2
          · have := hpb_lt p h1
            exact ⟨this.1, fun hm => this.2 (List.mem_cons_of_mem _ hm)⟩
          · rw [hq_prop.1.primeFactors, mem_singleton] at h2; rw [h2]
            exact ⟨hq_prop.2.2.1, hq_not_rest⟩
        have hm'_lt : (m &&& mq) < 2 ^ 12288 := land_lt_two_pow_left hm_lt
        have hm'_0 : (m &&& mq).testBit 0 = false := by rw [Nat.testBit_land, hm0, Bool.false_and]
        have hm'_cov : ∀ d ∈ S_valid, (m &&& mq).testBit d = true := by
          intro d hd
          rw [Nat.testBit_land, hm_cov d hd, hq_prop.2.2.2,
            hS_qr d hd q hq_prop.1 hqb (by have := hq_prop.2.1; omega), Bool.and_true]
        exact ih (m &&& mq) (prod_b * q) (mult * 2) hpw_rest hsm_mem_rest hsm_cov'
          (Nat.mul_pos hpb1 hq_prop.1.pos) hpb'_dvd hpb'_lt hrho' hm'_lt hm'_0 hm'_cov hwalk_yes
      · -- ¬ q ∣ b: take the left branch!
        have hF'_eq : b.primeFactors.filter (fun p => p ∈ rest.map Prod.fst ∨ minExtra ≤ p) = F := by
          ext p
          simp only [F, mem_filter, List.map_cons, List.mem_cons]
          constructor
          · rintro ⟨hp, h1 | h2⟩; exact ⟨hp, Or.inl (Or.inr h1)⟩; exact ⟨hp, Or.inr h2⟩
          · rintro ⟨hp, (rfl | hrest) | hge⟩
            · exact absurd (Nat.dvd_of_mem_primeFactors hp) hqb
            · exact ⟨hp, Or.inl hrest⟩
            · exact ⟨hp, Or.inr hge⟩
        have hsm_cov' : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b ∨ p ∈ rest.map Prod.fst := by
          intro p hp hp2 hplt
          rcases hsm_cov p hp hp2 hplt with hd | hmem
          · exact Or.inl hd
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · exact absurd (Nat.dvd_of_mem_primeFactors hp) hqb
            · exact Or.inr hrest
        have hpb_lt' : ∀ p ∈ prod_b.primeFactors, p < minExtra ∧ p ∉ rest.map Prod.fst :=
          fun p hp => ⟨(hpb_lt p hp).1, fun hm => (hpb_lt p hp).2 (List.mem_cons_of_mem _ hm)⟩
        rw [← hF'_eq] at hrho
        exact ih m prod_b mult hpw_rest hsm_mem_rest hsm_cov'
          hpb1 hpb_dvd hpb_lt' hrho hm_lt hm0 hm_cov hwalk_no





-- =========================================================================

-- =========================================================================
-- Part 1A-2: Flat Pop11 + Adaptive Depth-3 walkQRFlat (for Buckets 0, 1, 2)
-- =========================================================================

def forcePairList {α : Type} : List (ℕ × ℕ) → (List (ℕ × ℕ) → α) → α
  | [], k => k []
  | (a, b) :: rest, k =>
    forceNat a fun a' => forceNat b fun b' => forcePairList rest fun r' => k ((a', b') :: r')

lemma forcePairList_eq {α : Type} :
    ∀ (L : List (ℕ × ℕ)) (k : List (ℕ × ℕ) → α), forcePairList L k = k L
  | [], k => rfl
  | (a, b) :: rest, k => by simp only [forcePairList, forceNat_eq, forcePairList_eq rest]

structure Pop11 where
  c0 : ℕ
  c1 : ℕ
  k1 : ℕ
  s1 : ℕ
  c2 : ℕ
  k2 : ℕ
  s2 : ℕ
  c3 : ℕ
  k3 : ℕ
  s3 : ℕ
  c4 : ℕ
  k4 : ℕ
  s4 : ℕ
  c5 : ℕ
  k5 : ℕ
  s5 : ℕ
  c6 : ℕ
  k6 : ℕ
  s6 : ℕ
  c7 : ℕ
  k7 : ℕ
  s7 : ℕ
  c8 : ℕ
  k8 : ℕ
  s8 : ℕ
  c9 : ℕ
  k9 : ℕ
  s9 : ℕ
  c10 : ℕ
  k10 : ℕ
  s10 : ℕ

def mkPop11 (m : ℕ) : Pop11 :=
  let x1 := (m &&& M0) + ((m >>> 1) &&& M0)
  let x2 := (x1 &&& M1) + ((x1 >>> 2) &&& M1)
  let c0 := x2 &&& 0xf
  let x3 := (x2 + (x2 >>> 4)) &&& M2
  let x4 := (x3 + (x3 >>> 8)) &&& M3
  let k1 := x4 &&& 0x1f
  let c1 := k1 - c0
  let s1 := c0 * 1000 + c1 * 500
  let x5 := (x4 + (x4 >>> 16)) &&& M4
  let x6 := (x5 + (x5 >>> 32)) &&& M5
  let k2 := x6 &&& 0x7f
  let c2 := k2 - k1
  let s2 := s1 + c2 * 250
  let c3 := (x6 >>> 64) &&& 0x7f
  let k3 := k2 + c3
  let s3 := s2 + c3 * 125
  let x7 := (x6 + (x6 >>> 64)) &&& M6
  let c4 := (x7 >>> 128) &&& 0xff
  let k4 := k3 + c4
  let s4 := s3 + c4 * 89
  let x8 := (x7 + (x7 >>> 128)) &&& M7
  let c5 := (x8 >>> 256) &&& 0x1ff
  let k5 := k4 + c5
  let s5 := s4 + c5 * 63
  let x9 := (x8 + (x8 >>> 256)) &&& M8
  let c6 := (x9 >>> 512) &&& 0x3ff
  let k6 := k5 + c6
  let s6 := s5 + c6 * 45
  let x10 := (x9 + (x9 >>> 512)) &&& M9
  let c7 := (x10 >>> 1024) &&& 0x7ff
  let k7 := k6 + c7
  let s7 := s6 + c7 * 32
  let x11 := (x10 + (x10 >>> 1024)) &&& M10
  let c8 := (x11 >>> 2048) &&& 0xfff
  let k8 := k7 + c8
  let s8 := s7 + c8 * 23
  let x12 := (x11 + (x11 >>> 2048)) &&& M11
  let c9 := (x12 >>> 4096) &&& 0x1fff
  let k9 := k8 + c9
  let s9 := s8 + c9 * 16
  let c10 := (x12 >>> 8192) &&& 0x1fff
  let k10 := k9 + c10
  let s10 := s9 + c10 * 12
  ⟨c0, c1, k1, s1, c2, k2, s2, c3, k3, s3, c4, k4, s4, c5, k5, s5,
   c6, k6, s6, c7, k7, s7, c8, k8, s8, c9, k9, s9, c10, k10, s10⟩

def withFlatPop11 {α : Type} (m : ℕ) (onZero : α) (f : Pop11 → α) : α :=
  match m with
  | 0 => onZero
  | _ + 1 =>
    forceNat ((m &&& M0) + ((m >>> 1) &&& M0)) fun x1 =>
    forceNat ((x1 &&& M1) + ((x1 >>> 2) &&& M1)) fun x2 =>
    forceNat (x2 &&& 0xf) fun c0 =>
    forceNat ((x2 + (x2 >>> 4)) &&& M2) fun x3 =>
    forceNat ((x3 + (x3 >>> 8)) &&& M3) fun x4 =>
    forceNat (x4 &&& 0x1f) fun k1 =>
    forceNat (k1 - c0) fun c1 =>
    forceNat (c0 * 1000 + c1 * 500) fun s1 =>
    forceNat ((x4 + (x4 >>> 16)) &&& M4) fun x5 =>
    forceNat ((x5 + (x5 >>> 32)) &&& M5) fun x6 =>
    forceNat (x6 &&& 0x7f) fun k2 =>
    forceNat (k2 - k1) fun c2 =>
    forceNat (s1 + c2 * 250) fun s2 =>
    forceNat ((x6 >>> 64) &&& 0x7f) fun c3 =>
    forceNat (k2 + c3) fun k3 =>
    forceNat (s2 + c3 * 125) fun s3 =>
    forceNat ((x6 + (x6 >>> 64)) &&& M6) fun x7 =>
    forceNat ((x7 >>> 128) &&& 0xff) fun c4 =>
    forceNat (k3 + c4) fun k4 =>
    forceNat (s3 + c4 * 89) fun s4 =>
    forceNat ((x7 + (x7 >>> 128)) &&& M7) fun x8 =>
    forceNat ((x8 >>> 256) &&& 0x1ff) fun c5 =>
    forceNat (k4 + c5) fun k5 =>
    forceNat (s4 + c5 * 63) fun s5 =>
    forceNat ((x8 + (x8 >>> 256)) &&& M8) fun x9 =>
    forceNat ((x9 >>> 512) &&& 0x3ff) fun c6 =>
    forceNat (k5 + c6) fun k6 =>
    forceNat (s5 + c6 * 45) fun s6 =>
    forceNat ((x9 + (x9 >>> 512)) &&& M9) fun x10 =>
    forceNat ((x10 >>> 1024) &&& 0x7ff) fun c7 =>
    forceNat (k6 + c7) fun k7 =>
    forceNat (s6 + c7 * 32) fun s7 =>
    forceNat ((x10 + (x10 >>> 1024)) &&& M10) fun x11 =>
    forceNat ((x11 >>> 2048) &&& 0xfff) fun c8 =>
    forceNat (k7 + c8) fun k8 =>
    forceNat (s7 + c8 * 23) fun s8 =>
    forceNat ((x11 + (x11 >>> 2048)) &&& M11) fun x12 =>
    forceNat ((x12 >>> 4096) &&& 0x1fff) fun c9 =>
    forceNat (k8 + c9) fun k9 =>
    forceNat (s8 + c9 * 16) fun s9 =>
    forceNat ((x12 >>> 8192) &&& 0x1fff) fun c10 =>
    forceNat (k9 + c10) fun k10 =>
    forceNat (s9 + c10 * 12) fun s10 =>
    f ⟨c0, c1, k1, s1, c2, k2, s2, c3, k3, s3, c4, k4, s4, c5, k5, s5,
       c6, k6, s6, c7, k7, s7, c8, k8, s8, c9, k9, s9, c10, k10, s10⟩

lemma withFlatPop11_eq {α : Type} (m : ℕ) (onZero : α) (f : Pop11 → α) :
    withFlatPop11 m onZero f = if m = 0 then onZero else f (mkPop11 m) := by
  cases m with
  | zero => rfl
  | succ k => simp only [withFlatPop11, mkPop11, forceNat_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

def chkPop11 (Nhi1 K10sq B pb tm : ℕ) (p : Pop11) : Bool :=
  chkBlk Nhi1 K10sq B pb tm 1 p.c0 p.c0 (p.c0 * 1000) &&
  chkBlk Nhi1 K10sq B pb tm 4 p.c1 p.k1 p.s1 &&
  chkBlk Nhi1 K10sq B pb tm 16 p.c2 p.k2 p.s2 &&
  chkBlk Nhi1 K10sq B pb tm 64 p.c3 p.k3 p.s3 &&
  chkBlk Nhi1 K10sq B pb tm 128 p.c4 p.k4 p.s4 &&
  chkBlk Nhi1 K10sq B pb tm 256 p.c5 p.k5 p.s5 &&
  chkBlk Nhi1 K10sq B pb tm 512 p.c6 p.k6 p.s6 &&
  chkBlk Nhi1 K10sq B pb tm 1024 p.c7 p.k7 p.s7 &&
  chkBlk Nhi1 K10sq B pb tm 2048 p.c8 p.k8 p.s8 &&
  chkBlk Nhi1 K10sq B pb tm 4096 p.c9 p.k9 p.s9 &&
  chkBlk Nhi1 K10sq B pb tm 8192 p.c10 p.k10 p.s10

private lemma ite_not_eq_and (a b : Bool) : (if !a then false else b) = (a && b) := by
  cases a <;> simp

lemma chkPop11_eq_evalMask11 (Nhi1 K10sq B pb tm m : ℕ) (hm : m ≠ 0) :
    chkPop11 Nhi1 K10sq B pb tm (mkPop11 m) = evalMask11 Nhi1 K10sq B pb tm m := by
  rcases Nat.exists_eq_succ_of_ne_zero hm with ⟨k, rfl⟩
  unfold evalMask11 chkPop11 mkPop11
  simp only [forceNat_eq, ite_not_eq_and, Bool.and_assoc]

def chkSmallPop11 (Nhi Nhi1 K10sq B t prod_b mult min_p : ℕ) (p : Pop11) : Bool :=
  if !chkPop11 Nhi1 K10sq B prod_b mult p then false
  else if Nat.ble 1 t then
    forceNat (prod_b * min_p) fun pb1 =>
    if Nat.ble pb1 Nhi && !chkPop11 Nhi1 K10sq B pb1 (mult * 2) p then false
    else if Nat.ble 2 t then
      forceNat (pb1 * (min_p + 2)) fun pb2 =>
      if Nat.ble pb2 Nhi && !chkPop11 Nhi1 K10sq B pb2 (mult * 4) p then false else true
    else true
  else true

def maxTTail (rem : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, _ => 20
  | (p, _) :: ps, prod, k =>
    forceNat (prod * p) fun pp =>
    if Nat.ble pp rem then maxTTail rem ps pp (k + 1)
    else k

def maxT2Tail (rem : ℕ) (extra : List (ℕ × ℕ)) : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], prod, k => maxTTail rem extra prod k
  | (p, _) :: rest, prod, k =>
    forceNat (prod * p) fun pp =>
    if Nat.ble pp rem then maxT2Tail rem extra rest pp (k + 1)
    else k

def hbf0 (Nhi Nhi1 K10sq B : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) : Bool :=
  forceNat (Nhi / prod_b) fun rem =>
  forceNat (maxTTail rem ex 1 0) fun t =>
  withFlatPop11 m true fun p =>
  forceNat (mult * (1 <<< t)) fun mt =>
  if chkPop11 Nhi1 K10sq B prod_b mt p then true
  else Nat.ble t 2 && chkSmallPop11 Nhi Nhi1 K10sq B t prod_b mult min_p p

def loopStep (ts rem m prod_b mult : ℕ) (step : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q1, m1) :: rest =>
    forceNat (q1 * q1) fun q2 =>
    if Nat.beq ts 2 then
      if Nat.blt rem (q2 * q1) then true
      else
        (forceNat (m &&& m1) fun m' =>
         forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' =>
         forceNat (q1 + 1) fun q1p =>
         step rest m' pb' mu' q1p) &&
        loopStep ts rem m prod_b mult step rest
    else
      if Nat.blt rem q2 then true
      else
        (forceNat (m &&& m1) fun m' =>
         forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' =>
         forceNat (q1 + 1) fun q1p =>
         step rest m' pb' mu' q1p) &&
        loopStep ts rem m prod_b mult step rest

def hbStep (Nhi Nhi1 K10sq B tsMin : ℕ) (step : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool)
    (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) : Bool :=
  forceNat (Nhi / prod_b) fun rem =>
  forceNat (maxTTail rem ex 1 0) fun t =>
  withFlatPop11 m true fun p =>
  forceNat (mult * (1 <<< t)) fun mt =>
  if chkPop11 Nhi1 K10sq B prod_b mt p then true
  else if Nat.ble t 2 && chkSmallPop11 Nhi Nhi1 K10sq B t prod_b mult min_p p then true
  else if Nat.ble t tsMin then false
  else if chkSmallPop11 Nhi Nhi1 K10sq B 2 prod_b mult min_p p then
    if Nat.ble t 2 then false else loopStep 2 rem m prod_b mult step ex
  else if Nat.beq tsMin 1 && chkSmallPop11 Nhi Nhi1 K10sq B 1 prod_b mult min_p p then
    loopStep 1 rem m prod_b mult step ex
  else false

def loop1 (Nhi Nhi1 K10sq B ts rem m prod_b mult : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q1, m1) :: rest =>
    forceNat (q1 * q1) fun q2 =>
    if Nat.beq ts 2 then
      if Nat.blt rem (q2 * q1) then true
      else
        (forceNat (m &&& m1) fun m' => forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' => forceNat (q1 + 1) fun q1p =>
         hbf0 Nhi Nhi1 K10sq B rest m' pb' mu' q1p) &&
        loop1 Nhi Nhi1 K10sq B ts rem m prod_b mult rest
    else
      if Nat.blt rem q2 then true
      else
        (forceNat (m &&& m1) fun m' => forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' => forceNat (q1 + 1) fun q1p =>
         hbf0 Nhi Nhi1 K10sq B rest m' pb' mu' q1p) &&
        loop1 Nhi Nhi1 K10sq B ts rem m prod_b mult rest

def hbf1 (Nhi Nhi1 K10sq B tsMin : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) : Bool :=
  forceNat (Nhi / prod_b) fun rem =>
  forceNat (maxTTail rem ex 1 0) fun t =>
  withFlatPop11 m true fun p =>
  forceNat (mult * (1 <<< t)) fun mt =>
  if chkPop11 Nhi1 K10sq B prod_b mt p then true
  else if Nat.ble t 2 && chkSmallPop11 Nhi Nhi1 K10sq B t prod_b mult min_p p then true
  else if Nat.ble t tsMin then false
  else if chkSmallPop11 Nhi Nhi1 K10sq B 2 prod_b mult min_p p then
    if Nat.ble t 2 then false else loop1 Nhi Nhi1 K10sq B 2 rem m prod_b mult ex
  else if Nat.beq tsMin 1 && chkSmallPop11 Nhi Nhi1 K10sq B 1 prod_b mult min_p p then
    loop1 Nhi Nhi1 K10sq B 1 rem m prod_b mult ex
  else false

def loop2 (Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q1, m1) :: rest =>
    forceNat (q1 * q1) fun q2 =>
    if Nat.beq ts 2 then
      if Nat.blt rem (q2 * q1) then true
      else
        (forceNat (m &&& m1) fun m' => forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' => forceNat (q1 + 1) fun q1p =>
         hbf1 Nhi Nhi1 K10sq B tsMin rest m' pb' mu' q1p) &&
        loop2 Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult rest
    else
      if Nat.blt rem q2 then true
      else
        (forceNat (m &&& m1) fun m' => forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' => forceNat (q1 + 1) fun q1p =>
         hbf1 Nhi Nhi1 K10sq B tsMin rest m' pb' mu' q1p) &&
        loop2 Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult rest

def hbf2 (Nhi Nhi1 K10sq B tsMin : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) : Bool :=
  forceNat (Nhi / prod_b) fun rem =>
  forceNat (maxTTail rem ex 1 0) fun t =>
  withFlatPop11 m true fun p =>
  forceNat (mult * (1 <<< t)) fun mt =>
  if chkPop11 Nhi1 K10sq B prod_b mt p then true
  else if Nat.ble t 2 && chkSmallPop11 Nhi Nhi1 K10sq B t prod_b mult min_p p then true
  else if Nat.ble t tsMin then false
  else if chkSmallPop11 Nhi Nhi1 K10sq B 2 prod_b mult min_p p then
    if Nat.ble t 2 then false else loop2 Nhi Nhi1 K10sq B tsMin 2 rem m prod_b mult ex
  else if Nat.beq tsMin 1 && chkSmallPop11 Nhi Nhi1 K10sq B 1 prod_b mult min_p p then
    loop2 Nhi Nhi1 K10sq B tsMin 1 rem m prod_b mult ex
  else false

def loop3 (Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (q1, m1) :: rest =>
    forceNat (q1 * q1) fun q2 =>
    if Nat.beq ts 2 then
      if Nat.blt rem (q2 * q1) then true
      else
        (forceNat (m &&& m1) fun m' => forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' => forceNat (q1 + 1) fun q1p =>
         hbf2 Nhi Nhi1 K10sq B tsMin rest m' pb' mu' q1p) &&
        loop3 Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult rest
    else
      if Nat.blt rem q2 then true
      else
        (forceNat (m &&& m1) fun m' => forceNat (prod_b * q1) fun pb' =>
         forceNat (mult * 2) fun mu' => forceNat (q1 + 1) fun q1p =>
         hbf2 Nhi Nhi1 K10sq B tsMin rest m' pb' mu' q1p) &&
        loop3 Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult rest

def hbf3 (Nhi Nhi1 K10sq B tsMin : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) : Bool :=
  forceNat (Nhi / prod_b) fun rem =>
  forceNat (maxTTail rem ex 1 0) fun t =>
  withFlatPop11 m true fun p =>
  forceNat (mult * (1 <<< t)) fun mt =>
  if chkPop11 Nhi1 K10sq B prod_b mt p then true
  else if Nat.ble t 2 && chkSmallPop11 Nhi Nhi1 K10sq B t prod_b mult min_p p then true
  else if Nat.ble t tsMin then false
  else if chkSmallPop11 Nhi Nhi1 K10sq B 2 prod_b mult min_p p then
    if Nat.ble t 2 then false else loop3 Nhi Nhi1 K10sq B tsMin 2 rem m prod_b mult ex
  else if Nat.beq tsMin 1 && chkSmallPop11 Nhi Nhi1 K10sq B 1 prod_b mult min_p p then
    loop3 Nhi Nhi1 K10sq B tsMin 1 rem m prod_b mult ex
  else false

private lemma loop1_eq (Nhi Nhi1 K10sq B ts rem m prod_b mult : ℕ) :
    ∀ L, loop1 Nhi Nhi1 K10sq B ts rem m prod_b mult L =
      loopStep ts rem m prod_b mult (hbf0 Nhi Nhi1 K10sq B) L
  | [] => rfl
  | (q1, m1) :: rest => by simp only [loop1, loopStep, forceNat_eq, loop1_eq Nhi Nhi1 K10sq B ts rem m prod_b mult rest]

private lemma hbf1_eq (Nhi Nhi1 K10sq B tsMin : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) :
    hbf1 Nhi Nhi1 K10sq B tsMin ex m prod_b mult min_p =
      hbStep Nhi Nhi1 K10sq B tsMin (hbf0 Nhi Nhi1 K10sq B) ex m prod_b mult min_p := by
  simp only [hbf1, hbStep, withFlatPop11_eq, forceNat_eq, loop1_eq]

private lemma loop2_eq (Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult : ℕ) :
    ∀ L, loop2 Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult L =
      loopStep ts rem m prod_b mult (hbf1 Nhi Nhi1 K10sq B tsMin) L
  | [] => rfl
  | (q1, m1) :: rest => by simp only [loop2, loopStep, forceNat_eq, loop2_eq Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult rest]

private lemma hbf2_eq (Nhi Nhi1 K10sq B tsMin : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) :
    hbf2 Nhi Nhi1 K10sq B tsMin ex m prod_b mult min_p =
      hbStep Nhi Nhi1 K10sq B tsMin (hbf1 Nhi Nhi1 K10sq B tsMin) ex m prod_b mult min_p := by
  simp only [hbf2, hbStep, withFlatPop11_eq, forceNat_eq, loop2_eq]

private lemma loop3_eq (Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult : ℕ) :
    ∀ L, loop3 Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult L =
      loopStep ts rem m prod_b mult (hbf2 Nhi Nhi1 K10sq B tsMin) L
  | [] => rfl
  | (q1, m1) :: rest => by simp only [loop3, loopStep, forceNat_eq, loop3_eq Nhi Nhi1 K10sq B tsMin ts rem m prod_b mult rest]

private lemma hbf3_eq (Nhi Nhi1 K10sq B tsMin : ℕ) (ex : List (ℕ × ℕ)) (m prod_b mult min_p : ℕ) :
    hbf3 Nhi Nhi1 K10sq B tsMin ex m prod_b mult min_p =
      hbStep Nhi Nhi1 K10sq B tsMin (hbf2 Nhi Nhi1 K10sq B tsMin) ex m prod_b mult min_p := by
  simp only [hbf3, hbStep, withFlatPop11_eq, forceNat_eq, loop3_eq]

def walkQRFlat (Nhi Nhi1 K10sq B tsMin minExtra : ℕ) (extra : List (ℕ × ℕ)) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → Bool
  | [], m, prod_b, mult => hbf3 Nhi Nhi1 K10sq B tsMin extra m prod_b mult minExtra
  | (q, mq) :: rest, m, prod_b, mult =>
    forceNat (Nhi / prod_b) fun rem =>
    forceNat (maxT2Tail rem extra ((q, mq) :: rest) 1 0) fun trem =>
    forceNat (mult * (1 <<< trem)) fun mt =>
    if evalMask11 Nhi1 K10sq B prod_b mt m then true
    else
      walkQRFlat Nhi Nhi1 K10sq B tsMin minExtra extra rest m prod_b mult &&
      (forceNat (prod_b * q) fun pb' =>
       if Nat.ble pb' Nhi then
         forceNat (m &&& mq) fun m' =>
         forceNat (mult * 2) fun mu' =>
         walkQRFlat Nhi Nhi1 K10sq B tsMin minExtra extra rest m' pb' mu'
       else true)

private lemma maxTTail_eq_maxT (rem min_p : ℕ) :
    ∀ (ps : List (ℕ × ℕ)) (prod k : ℕ),
      (∀ e ∈ ps, min_p ≤ e.1) → maxTTail rem ps prod k = maxT rem min_p ps prod k
  | [], _, _, _ => rfl
  | (p, mp) :: rest, prod, k, hge => by
    have hp : min_p ≤ p := hge (p, mp) (List.mem_cons_self ..)
    unfold maxTTail maxT
    simp only [forceNat_eq, show ¬ (p < min_p) by omega, ↓reduceIte, Nat.ble_eq]
    split_ifs with hle
    · exact maxTTail_eq_maxT rem min_p rest (prod * p) (k + 1) (fun e he => hge e (List.mem_cons_of_mem _ he))
    · rfl

private lemma maxT2Tail_eq_maxT2 (rem minExtra : ℕ) (extra : List (ℕ × ℕ))
    (hex : ∀ e ∈ extra, minExtra ≤ e.1) :
    ∀ (sm : List (ℕ × ℕ)) (prod k : ℕ),
      maxT2Tail rem extra sm prod k = maxT2 rem minExtra extra sm prod k
  | [], prod, k => by unfold maxT2Tail maxT2; exact maxTTail_eq_maxT rem minExtra extra prod k hex
  | (p, mp) :: rest, prod, k => by
    unfold maxT2Tail maxT2
    simp only [forceNat_eq, Nat.ble_eq]
    split_ifs with hle
    · exact maxT2Tail_eq_maxT2 rem minExtra extra hex rest (prod * p) (k + 1)
    · rfl

private lemma eval_finish_of_pb {Nhi K10 B D b M rho m pb_eff mult_eff : ℕ} {fac : ℝ}
    (hD : D ≤ 12287) (hM : M ≤ D) (hpb1 : 1 ≤ pb_eff) (hpb_le : pb_eff ≤ b)
    (hfac0 : 0 ≤ fac) (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false) (hm_cov : ∀ d ∈ S_valid, m.testBit d = true)
    (hrho : rho ≤ mult_eff)
    (hev : evalMask11 (Nhi + 1) (K10 * K10) B pb_eff mult_eff m = true) :
    (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  have hfac1' : fac ^ 2 * (pb_eff : ℝ) ≤ (Nhi + 1 : ℕ) :=
    le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hpb_le) (sq_nonneg fac)) hfac1
  have hS_sub_m : S_valid ⊆ (Icc 1 M).filter (fun d => m.testBit d) :=
    fun d hd => mem_filter.mpr ⟨hS_sub hd, hm_cov d hd⟩
  have hmain := evalMask11_sound hpb1 hm_lt hm0 (le_trans hM hD) hev hfac0 hfac1' hfac2
  have hcard : S_valid.card ≤ ((Icc 1 M).filter (fun d => m.testBit d)).card := card_le_card hS_sub_m
  have hsum : ∑ d ∈ S_valid, (1 / √(d : ℝ)) ≤
      ∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg hS_sub_m (fun d _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))
  have h1 : (rho : ℝ) * (S_valid.card : ℝ) ≤
      (mult_eff : ℝ) * ((((Icc 1 M).filter (fun d => m.testBit d)).card : ℕ) : ℝ) :=
    mul_le_mul (by exact_mod_cast hrho) (by exact_mod_cast hcard) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2 : (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤
      (mult_eff : ℝ) * (∑ d ∈ (Icc 1 M).filter (fun d => m.testBit d), (1 / √(d : ℝ))) * fac := by
    apply mul_le_mul_of_nonneg_right _ hfac0
    exact mul_le_mul (by exact_mod_cast hrho) hsum
      (sum_nonneg (fun _ _ => div_nonneg zero_le_one (Real.sqrt_nonneg _))) (Nat.cast_nonneg _)
  linarith

private lemma chkSmallPop11_sound {Nhi K10 B D b M rho m prod_b mult min_p t_lim : ℕ} {fac : ℝ}
    (hD : D ≤ 12287) (hM : M ≤ D) (hb1 : 1 ≤ b) (hbN : b ≤ Nhi)
    (hfac0 : 0 ≤ fac) (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    (hm_ne : m ≠ 0) (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hm_cov : ∀ d ∈ S_valid, m.testBit d = true)
    (hmin3 : 3 ≤ min_p) (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b)
    (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < min_p)
    (hrho : rho ≤ mult * 2 ^ (b.primeFactors.filter (fun p => min_p ≤ p)).card)
    (ht_le2 : t_lim ≤ 2) (hF_le : (b.primeFactors.filter (fun p => min_p ≤ p)).card ≤ t_lim)
    (hchk : chkSmallPop11 Nhi (Nhi + 1) (K10 * K10) B t_lim prod_b mult min_p (mkPop11 m) = true) :
    (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  set F := b.primeFactors.filter (fun p => min_p ≤ p)
  have hF_prop : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b := by
    intro p hp; simp only [F, mem_filter, Nat.mem_primeFactors] at hp
    refine ⟨hp.1.1, hp.1.2.1, fun hd => ?_⟩
    have := hpb_lt p (Nat.mem_primeFactors.mpr ⟨hp.1.1, hd, by omega⟩); omega
  have hFprod_le : prod_b * (∏ p ∈ F, p) ≤ b := Nat.le_of_dvd (by omega) (mul_prod_dvd_of_disj hpb_dvd hF_prop)
  unfold chkSmallPop11 at hchk; simp only [forceNat_eq] at hchk
  set P11 := mkPop11 m with hP11
  have h0 : chkPop11 (Nhi + 1) (K10 * K10) B prod_b mult P11 = true := by
    by_contra hc; have hf := Bool.eq_false_iff.mpr hc
    simp only [hf, Bool.not_false, ↓reduceIte, Bool.false_eq_true] at hchk
  simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  rcases (show F.card = 0 ∨ F.card = 1 ∨ F.card = 2 by omega) with hc0 | hc1 | hc2
  · rw [hP11, chkPop11_eq_evalMask11 _ _ _ _ _ m hm_ne] at h0
    apply eval_finish_of_pb hD hM hpb1 (Nat.le_of_dvd (by omega) hpb_dvd) hfac0 hfac1 hfac2 S_valid hS_sub hm_lt hm0 hm_cov _ h0
    rw [hc0] at hrho; simpa using hrho
  · have ht1 : Nat.ble 1 t_lim = true := Nat.ble_eq.mpr (by omega)
    rw [if_pos ht1] at hchk
    obtain ⟨p1, hp1⟩ := Finset.card_eq_one.mp hc1
    have hp1_mem : p1 ∈ F := hp1 ▸ mem_singleton_self p1
    have hp1_ge : min_p ≤ p1 := (mem_filter.mp hp1_mem).2
    have hpb1_le_b : prod_b * min_p ≤ b := by
      rw [hp1, prod_singleton] at hFprod_le
      exact le_trans (Nat.mul_le_mul_left prod_b hp1_ge) hFprod_le
    have hpb1_le_N : Nat.ble (prod_b * min_p) Nhi = true := Nat.ble_eq.mpr (le_trans hpb1_le_b hbN)
    have h1 : chkPop11 (Nhi + 1) (K10 * K10) B (prod_b * min_p) (mult * 2) P11 = true := by
      by_contra hc; have hf := Bool.eq_false_iff.mpr hc
      simp only [hpb1_le_N, hf, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true] at hchk
    rw [hP11, chkPop11_eq_evalMask11 _ _ _ _ _ m hm_ne] at h1
    apply eval_finish_of_pb hD hM (Nat.mul_pos hpb1 (by omega)) hpb1_le_b hfac0 hfac1 hfac2 S_valid hS_sub hm_lt hm0 hm_cov _ h1
    rw [hc1] at hrho; simpa using hrho
  · have ht1 : Nat.ble 1 t_lim = true := Nat.ble_eq.mpr (by omega)
    have ht2 : Nat.ble 2 t_lim = true := Nat.ble_eq.mpr (by omega)
    rw [if_pos ht1] at hchk
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    set p1 := F.min' hFne
    have hp1_mem : p1 ∈ F := min'_mem F hFne
    have hF2ne : (F.erase p1).Nonempty := Finset.card_pos.mp (by rw [card_erase_of_mem hp1_mem]; omega)
    set p2 := (F.erase p1).min' hF2ne
    have hp2_er : p2 ∈ F.erase p1 := min'_mem (F.erase p1) hF2ne
    have hp2_mem : p2 ∈ F := mem_of_mem_erase hp2_er
    have hp12 : p1 < p2 := lt_of_le_of_ne (min'_le F p2 hp2_mem) (ne_of_mem_erase hp2_er).symm
    have hp1_pr : p1.Prime := (hF_prop p1 hp1_mem).1
    have hp2_pr : p2.Prime := (hF_prop p2 hp2_mem).1
    have hp1_ge : min_p ≤ p1 := (mem_filter.mp hp1_mem).2
    have hp2_ge : min_p + 2 ≤ p2 := by
      have hp1_odd : p1 % 2 = 1 := by rcases hp1_pr.eq_two_or_odd with h | h; omega; exact h
      have hp2_odd : p2 % 2 = 1 := by rcases hp2_pr.eq_two_or_odd with h | h; omega; exact h
      omega
    have hF_eq : F = {p1, p2} := by
      symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exact hp1_mem; exact hp2_mem
      · rw [card_pair (by omega), hc2]
    have hpb2_le_b : prod_b * min_p * (min_p + 2) ≤ b := by
      rw [hF_eq, prod_pair (by omega)] at hFprod_le
      have : prod_b * min_p * (min_p + 2) ≤ prod_b * (p1 * p2) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left prod_b (Nat.mul_le_mul hp1_ge hp2_ge)
      exact le_trans this hFprod_le
    have hpb1_le_N : Nat.ble (prod_b * min_p) Nhi = true := Nat.ble_eq.mpr (le_trans (Nat.le_mul_of_pos_right _ (by omega)) (le_trans hpb2_le_b hbN))
    have hpb2_le_N : Nat.ble (prod_b * min_p * (min_p + 2)) Nhi = true := Nat.ble_eq.mpr (le_trans hpb2_le_b hbN)
    have h1 : chkPop11 (Nhi + 1) (K10 * K10) B (prod_b * min_p) (mult * 2) P11 = true := by
      by_contra hc; have hf := Bool.eq_false_iff.mpr hc
      simp only [hpb1_le_N, hf, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true] at hchk
    simp only [hpb1_le_N, h1, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ht2] at hchk
    have h2 : chkPop11 (Nhi + 1) (K10 * K10) B (prod_b * min_p * (min_p + 2)) (mult * 4) P11 = true := by
      by_contra hc; have hf := Bool.eq_false_iff.mpr hc
      simp only [hpb2_le_N, hf, Bool.not_false, Bool.and_true, ↓reduceIte, Bool.false_eq_true] at hchk
    rw [hP11, chkPop11_eq_evalMask11 _ _ _ _ _ m hm_ne] at h2
    apply eval_finish_of_pb hD hM (Nat.mul_pos (Nat.mul_pos hpb1 (by omega)) (by omega)) hpb2_le_b hfac0 hfac1 hfac2 S_valid hS_sub hm_lt hm0 hm_cov _ h2
    rw [hc2] at hrho; simpa [pow_two, mul_assoc] using hrho

private lemma loopStep_mem_true {ts rem m prod_b mult : ℕ} {step : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool} :
    ∀ (L : List (ℕ × ℕ)),
      (L.map Prod.fst).Pairwise (· < ·) →
      loopStep ts rem m prod_b mult step L = true →
      ∀ q1 m1, (q1, m1) ∈ L →
        (if ts = 2 then q1 * q1 * q1 ≤ rem else q1 * q1 ≤ rem) →
        ∃ rest,
          (∀ e ∈ rest, q1 + 1 ≤ e.1) ∧
          (rest.map Prod.fst).Pairwise (· < ·) ∧
          (∀ e ∈ rest, e ∈ L) ∧
          (∀ e ∈ L, q1 < e.1 → e ∈ rest) ∧
          step rest (m &&& m1) (prod_b * q1) (mult * 2) (q1 + 1) = true := by
  intro L
  induction L with
  | nil => intro _ _ _ _ hm; simp at hm
  | cons hd tl ih =>
    rcases hd with ⟨a, ma⟩
    intro hpw hloop q1 m1 hmem hpow
    rw [List.map_cons, List.pairwise_cons] at hpw
    unfold loopStep at hloop; simp only [forceNat_eq] at hloop
    have hlt_a : a ≤ q1 := by
      rcases List.mem_cons.mp hmem with heq | htl
      · cases heq; exact le_rfl
      · exact (hpw.1 q1 (List.mem_map.mpr ⟨(q1, m1), htl, rfl⟩)).le
    have hpow_a : if ts = 2 then a * a * a ≤ rem else a * a ≤ rem := by
      split_ifs at hpow ⊢
      · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul hlt_a hlt_a) hlt_a) hpow
      · exact le_trans (Nat.mul_le_mul hlt_a hlt_a) hpow
    have hstep_and : step tl (m &&& ma) (prod_b * a) (mult * 2) (a + 1) = true ∧
        loopStep ts rem m prod_b mult step tl = true := by
      by_cases hts : ts = 2
      · subst hts
        have hbeq : Nat.beq 2 2 = true := rfl
        simp only [hbeq, ↓reduceIte] at hloop
        have hnot : Nat.blt rem (a * a * a) = false :=
          Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; simp only [↓reduceIte] at hpow_a; omega)
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hloop; exact hloop
      · have htsf : Nat.beq ts 2 = false :=
          Bool.eq_false_iff.mpr (fun h => hts (Nat.eq_of_beq_eq_true h))
        simp only [htsf, Bool.false_eq_true, ↓reduceIte] at hloop
        have hnot : Nat.blt rem (a * a) = false :=
          Bool.eq_false_iff.mpr (fun h => by rw [Nat.blt_eq] at h; simp only [hts, ↓reduceIte] at hpow_a; omega)
        simp only [hnot, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hloop; exact hloop
    rcases List.mem_cons.mp hmem with heq | htl
    · cases heq
      refine ⟨tl, fun e he => ?_, hpw.2, fun e he => List.mem_cons_of_mem _ he, fun e he hgt => ?_, hstep_and.1⟩
      · have := hpw.1 e.1 (List.mem_map.mpr ⟨e, he, rfl⟩); omega
      · rcases List.mem_cons.mp he with rfl | h'
        · omega
        · exact h'
    · obtain ⟨rest, hge, hpw_r, hsub, hcov, hst⟩ := ih hpw.2 hstep_and.2 q1 m1 htl hpow
      refine ⟨rest, hge, hpw_r, fun e he => List.mem_cons_of_mem _ (hsub e he), fun e he hgt => ?_, hst⟩
      rcases List.mem_cons.mp he with rfl | h'
      · omega
      · exact hcov e h' hgt

private lemma hbf0_sound {Nhi K10 B D b M rho : ℕ} {fac : ℝ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hM : M ≤ D) (hb1 : 1 ≤ b) (hbN : b ≤ Nhi)
    (hfac0 : 0 ≤ fac) (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    {ex : List (ℕ × ℕ)} {m prod_b mult min_p : ℕ}
    (hmin3 : 3 ≤ min_p)
    (hex_pw : (ex.map Prod.fst).Pairwise (· < ·))
    (hex_ge : ∀ e ∈ ex, min_p ≤ e.1)
    (hex_cov : ∀ p, p.Prime → min_p ≤ p → ∀ q ∈ ex.map Prod.fst, p ≤ q → p ∈ ex.map Prod.fst)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b) (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < min_p)
    (hrho : rho ≤ mult * 2 ^ (b.primeFactors.filter (fun p => min_p ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false) (hm_cov : ∀ d ∈ S_valid, m.testBit d = true)
    (hhb : hbf0 Nhi (Nhi + 1) (K10 * K10) B ex m prod_b mult min_p = true) :
    (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  by_cases hm_eq0 : m = 0
  · have hS0 : S_valid = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro d hd
      have := hm_cov d hd; rw [hm_eq0] at this; simp at this
    rw [hS0]; simp
  unfold hbf0 at hhb
  simp only [forceNat_eq, withFlatPop11_eq, hm_eq0, ↓reduceIte] at hhb
  set rem := Nhi / prod_b
  set F := b.primeFactors.filter (fun p => min_p ≤ p)
  set t := maxTTail rem ex 1 0
  have hF_prop : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b := by
    intro p hp; simp only [F, mem_filter, Nat.mem_primeFactors] at hp
    refine ⟨hp.1.1, hp.1.2.1, fun hd => ?_⟩
    have := hpb_lt p (Nat.mem_primeFactors.mpr ⟨hp.1.1, hd, by omega⟩); omega
  have hprod_le_rem : ∏ p ∈ F, p ≤ rem := by
    have hle : prod_b * (∏ p ∈ F, p) ≤ Nhi := (Nat.le_of_dvd (by omega) (mul_prod_dvd_of_disj hpb_dvd hF_prop)).trans hbN
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
  have hF3 : ∀ p ∈ F, 3 ≤ p := fun p hp => by simp only [F, mem_filter] at hp; omega
  have hF_le_t : F.card ≤ t := by
    have hrem_lt : rem < 3 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hNhi_lt
    have heq : t = maxT rem min_p ex 1 0 := maxTTail_eq_maxT rem min_p ex 1 0 hex_ge
    rw [heq]
    simpa using maxT_go_le rem min_p hrem_lt F hF3 hprod_le_rem ex []
      (by simpa using hex_pw) (fun q _ hlt hqF => by simp only [F, mem_filter] at hqF; omega)
      (fun p hp q hq hpq => by simp only [F, mem_filter, Nat.mem_primeFactors] at hp; simpa using hex_cov p hp.1.1 (by omega) q hq hpq)
  by_cases h1 : chkPop11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< t)) (mkPop11 m) = true
  · rw [chkPop11_eq_evalMask11 _ _ _ _ _ m hm_eq0] at h1
    apply eval_finish_of_pb hD hM hpb1 (Nat.le_of_dvd (by omega) hpb_dvd) hfac0 hfac1 hfac2 S_valid hS_sub hm_lt hm0 hm_cov _ h1
    rw [Nat.shiftLeft_eq, one_mul]
    exact le_trans hrho (Nat.mul_le_mul_left mult (Nat.pow_le_pow_right (by decide) hF_le_t))
  · rw [if_neg h1, Bool.and_eq_true, Nat.ble_eq] at hhb
    exact chkSmallPop11_sound hD hM hb1 hbN hfac0 hfac1 hfac2 S_valid hS_sub hm_eq0 hm_lt hm0 hm_cov
      hmin3 hpb1 hpb_dvd hpb_lt hrho hhb.1 hF_le_t hhb.2

private lemma hbStep_sound {Nhi K10 B tsMin D b M rho : ℕ} {fac : ℝ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hM : M ≤ D) (hb1 : 1 ≤ b) (hbN : b ≤ Nhi)
    (htsMin : tsMin = 1 ∨ tsMin = 2)
    (hfac0 : 0 ≤ fac) (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    (hS_qr : ∀ d ∈ S_valid, ∀ q, q.Prime → q ∣ b → q ≠ 2 → (qrMask D q).testBit d = true)
    (step : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool)
    (hstep : ∀ ex' m' pb' mu' mp',
      3 ≤ mp' → (ex'.map Prod.fst).Pairwise (· < ·) →
      (∀ e ∈ ex', e.1.Prime ∧ mp' ≤ e.1 ∧ e.2 = qrMask D e.1) →
      (∀ p, p.Prime → mp' ≤ p → ∀ q ∈ ex'.map Prod.fst, p ≤ q → p ∈ ex'.map Prod.fst) →
      (∀ p, p.Prime → mp' ≤ p → p ^ (tsMin + 1) ≤ Nhi → p ∈ ex'.map Prod.fst) →
      1 ≤ pb' → pb' ∣ b → (∀ p ∈ pb'.primeFactors, p < mp') →
      rho ≤ mu' * 2 ^ (b.primeFactors.filter (fun p => mp' ≤ p)).card →
      m' < 2 ^ 12288 → m'.testBit 0 = false → (∀ d ∈ S_valid, m'.testBit d = true) →
      step ex' m' pb' mu' mp' = true →
      (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ))
    {ex : List (ℕ × ℕ)} {m prod_b mult min_p : ℕ}
    (hmin3 : 3 ≤ min_p)
    (hex_pw : (ex.map Prod.fst).Pairwise (· < ·))
    (hex_mem : ∀ e ∈ ex, e.1.Prime ∧ min_p ≤ e.1 ∧ e.2 = qrMask D e.1)
    (hex_cov : ∀ p, p.Prime → min_p ≤ p → ∀ q ∈ ex.map Prod.fst, p ≤ q → p ∈ ex.map Prod.fst)
    (hex_pow : ∀ p, p.Prime → min_p ≤ p → p ^ (tsMin + 1) ≤ Nhi → p ∈ ex.map Prod.fst)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b) (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < min_p)
    (hrho : rho ≤ mult * 2 ^ (b.primeFactors.filter (fun p => min_p ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false) (hm_cov : ∀ d ∈ S_valid, m.testBit d = true)
    (hhb : hbStep Nhi (Nhi + 1) (K10 * K10) B tsMin step ex m prod_b mult min_p = true) :
    (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  by_cases hm_eq0 : m = 0
  · have hS0 : S_valid = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro d hd
      have := hm_cov d hd; rw [hm_eq0] at this; simp at this
    rw [hS0]; simp
  unfold hbStep at hhb
  simp only [forceNat_eq, withFlatPop11_eq, hm_eq0, ↓reduceIte] at hhb
  set rem := Nhi / prod_b
  set F := b.primeFactors.filter (fun p => min_p ≤ p)
  set t := maxTTail rem ex 1 0
  have hF_prop : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b := by
    intro p hp; simp only [F, mem_filter, Nat.mem_primeFactors] at hp
    refine ⟨hp.1.1, hp.1.2.1, fun hd => ?_⟩
    have := hpb_lt p (Nat.mem_primeFactors.mpr ⟨hp.1.1, hd, by omega⟩); omega
  have hprod_le_rem : ∏ p ∈ F, p ≤ rem := by
    have hle : prod_b * (∏ p ∈ F, p) ≤ Nhi := (Nat.le_of_dvd (by omega) (mul_prod_dvd_of_disj hpb_dvd hF_prop)).trans hbN
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
  have hF3 : ∀ p ∈ F, 3 ≤ p := fun p hp => by simp only [F, mem_filter] at hp; omega
  have hF_le_t : F.card ≤ t := by
    have hrem_lt : rem < 3 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hNhi_lt
    have heq : t = maxT rem min_p ex 1 0 := maxTTail_eq_maxT rem min_p ex 1 0 (fun e he => (hex_mem e he).2.1)
    rw [heq]
    simpa using maxT_go_le rem min_p hrem_lt F hF3 hprod_le_rem ex []
      (by simpa using hex_pw) (fun q _ hlt hqF => by simp only [F, mem_filter] at hqF; omega)
      (fun p hp q hq hpq => by simp only [F, mem_filter, Nat.mem_primeFactors] at hp; simpa using hex_cov p hp.1.1 (by omega) q hq hpq)
  by_cases h1 : chkPop11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< t)) (mkPop11 m) = true
  · rw [chkPop11_eq_evalMask11 _ _ _ _ _ m hm_eq0] at h1
    apply eval_finish_of_pb hD hM hpb1 (Nat.le_of_dvd (by omega) hpb_dvd) hfac0 hfac1 hfac2 S_valid hS_sub hm_lt hm0 hm_cov _ h1
    rw [Nat.shiftLeft_eq, one_mul]
    exact le_trans hrho (Nat.mul_le_mul_left mult (Nat.pow_le_pow_right (by decide) hF_le_t))
  rw [if_neg h1] at hhb
  by_cases h2 : (Nat.ble t 2 && chkSmallPop11 Nhi (Nhi + 1) (K10 * K10) B t prod_b mult min_p (mkPop11 m)) = true
  · rw [Bool.and_eq_true, Nat.ble_eq] at h2
    exact chkSmallPop11_sound hD hM hb1 hbN hfac0 hfac1 hfac2 S_valid hS_sub hm_eq0 hm_lt hm0 hm_cov
      hmin3 hpb1 hpb_dvd hpb_lt hrho h2.1 hF_le_t h2.2
  rw [if_neg h2] at hhb
  by_cases h3 : Nat.ble t tsMin = true
  · rw [if_pos h3] at hhb; simp at hhb
  rw [if_neg h3] at hhb
  have hdispatch : ∀ ts, (ts = 2 ∨ (ts = 1 ∧ tsMin = 1)) →
      chkSmallPop11 Nhi (Nhi + 1) (K10 * K10) B ts prod_b mult min_p (mkPop11 m) = true →
      loopStep ts rem m prod_b mult step ex = true →
      (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
    intro ts hts_ok hchk_ts hloop
    by_cases hF_sm : F.card ≤ ts
    · exact chkSmallPop11_sound hD hM hb1 hbN hfac0 hfac1 hfac2 S_valid hS_sub hm_eq0 hm_lt hm0 hm_cov
        hmin3 hpb1 hpb_dvd hpb_lt hrho (by rcases hts_ok with rfl | ⟨rfl, _⟩ <;> omega) hF_sm hchk_ts
    · push Not at hF_sm
      have hFne : F.Nonempty := Finset.card_pos.mp (by rcases hts_ok with rfl | ⟨rfl, _⟩ <;> omega)
      set q1 := F.min' hFne
      have hq1_mem : q1 ∈ F := min'_mem F hFne
      have hq1_prop := hF_prop q1 hq1_mem
      have hq1_ge : min_p ≤ q1 := (mem_filter.mp hq1_mem).2
      have hq1_pow : q1 ^ (ts + 1) ≤ rem := by
        have hpow_le : q1 ^ F.card ≤ ∏ p ∈ F, p := by
          calc q1 ^ F.card = ∏ _p ∈ F, q1 := by rw [prod_const]
            _ ≤ ∏ p ∈ F, p := prod_le_prod' (fun p hp => min'_le F p hp)
        exact le_trans (le_trans (Nat.pow_le_pow_right hq1_prop.1.pos (by omega)) hpow_le) hprod_le_rem
      have hq1_pow_min : q1 ^ (tsMin + 1) ≤ Nhi := by
        have hle_exp : tsMin + 1 ≤ ts + 1 := by omega
        exact le_trans (le_trans (Nat.pow_le_pow_right hq1_prop.1.pos hle_exp) hq1_pow) (Nat.div_le_self _ _)
      have hq1_in : q1 ∈ ex.map Prod.fst := hex_pow q1 hq1_prop.1 hq1_ge hq1_pow_min
      rw [List.mem_map] at hq1_in
      obtain ⟨⟨q1', m1⟩, hpair_mem, hq1_eq⟩ := hq1_in
      dsimp only at hq1_eq; subst hq1_eq
      have hm1_eq : m1 = qrMask D q1 := (hex_mem (q1, m1) hpair_mem).2.2
      have hpow_ite : if ts = 2 then q1 * q1 * q1 ≤ rem else q1 * q1 ≤ rem := by
        rcases hts_ok with rfl | ⟨rfl, _⟩
        · simpa [pow_succ, mul_assoc] using hq1_pow
        · simpa [pow_two] using hq1_pow
      obtain ⟨rest, hr_ge, hr_pw, hr_sub, hr_cov, hst⟩ := loopStep_mem_true ex hex_pw hloop q1 m1 hpair_mem hpow_ite
      have hpb'_dvd : prod_b * q1 ∣ b :=
        (((Nat.Prime.coprime_iff_not_dvd hq1_prop.1).mpr hq1_prop.2.2).symm).mul_dvd_of_dvd_of_dvd hpb_dvd hq1_prop.2.1
      have hpb'_lt : ∀ p ∈ (prod_b * q1).primeFactors, p < q1 + 1 := by
        intro p hp
        rw [Nat.primeFactors_mul (by omega) hq1_prop.1.ne_zero, mem_union] at hp
        rcases hp with h1' | h2'
        · have := hpb_lt p h1'; omega
        · rw [hq1_prop.1.primeFactors, mem_singleton] at h2'; omega
      have hF'_eq : b.primeFactors.filter (fun p => q1 + 1 ≤ p) = F.erase q1 := by
        ext p; simp only [F, mem_erase, mem_filter]
        constructor
        · rintro ⟨hp, hge⟩; exact ⟨by omega, hp, by omega⟩
        · rintro ⟨hne, hp, hge⟩; have := min'_le F p (mem_filter.mpr ⟨hp, hge⟩); exact ⟨hp, by omega⟩
      have hrho' : rho ≤ mult * 2 * 2 ^ (b.primeFactors.filter (fun p => q1 + 1 ≤ p)).card := by
        rw [hF'_eq, card_erase_of_mem hq1_mem]
        have hpow : 2 * 2 ^ (F.card - 1) = 2 ^ F.card := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        calc rho ≤ mult * 2 ^ F.card := hrho
          _ = mult * (2 * 2 ^ (F.card - 1)) := by rw [hpow]
          _ = mult * 2 * 2 ^ (F.card - 1) := by ring
      have hm'_cov : ∀ d ∈ S_valid, (m &&& m1).testBit d = true := by
        intro d hd
        rw [Nat.testBit_land, hm_cov d hd, hm1_eq, hS_qr d hd q1 hq1_prop.1 hq1_prop.2.1 (by omega), Bool.and_true]
      exact hstep rest (m &&& m1) (prod_b * q1) (mult * 2) (q1 + 1) (by omega) hr_pw
        (fun e he => ⟨(hex_mem e (hr_sub e he)).1, hr_ge e he, (hex_mem e (hr_sub e he)).2.2⟩)
        (fun p hp hge q hq hpq => by
          have hq_ex : q ∈ ex.map Prod.fst := by
            rw [List.mem_map] at hq ⊢; obtain ⟨e, he, rfl⟩ := hq; exact ⟨e, hr_sub e he, rfl⟩
          have hp_ex := hex_cov p hp (by omega) q hq_ex hpq
          rw [List.mem_map] at hp_ex ⊢
          obtain ⟨e, he, rfl⟩ := hp_ex; exact ⟨e, hr_cov e he (by omega), rfl⟩)
        (fun p hp hge hpow' => by
          have hp_ex := hex_pow p hp (by omega) hpow'
          rw [List.mem_map] at hp_ex ⊢
          obtain ⟨e, he, rfl⟩ := hp_ex; exact ⟨e, hr_cov e he (by omega), rfl⟩)
        (Nat.mul_pos hpb1 hq1_prop.1.pos) hpb'_dvd hpb'_lt hrho'
        (land_lt_two_pow_left hm_lt) (by rw [Nat.testBit_land, hm0, Bool.false_and]) hm'_cov hst
  by_cases h4 : chkSmallPop11 Nhi (Nhi + 1) (K10 * K10) B 2 prod_b mult min_p (mkPop11 m) = true
  · rw [if_pos h4] at hhb
    by_cases ht2 : Nat.ble t 2 = true
    · rw [if_pos ht2] at hhb; simp at hhb
    · rw [if_neg ht2] at hhb; exact hdispatch 2 (Or.inl rfl) h4 hhb
  · rw [if_neg h4] at hhb
    by_cases h5 : (Nat.beq tsMin 1 && chkSmallPop11 Nhi (Nhi + 1) (K10 * K10) B 1 prod_b mult min_p (mkPop11 m)) = true
    · rw [if_pos h5] at hhb
      rw [Bool.and_eq_true, Nat.beq_eq] at h5
      exact hdispatch 1 (Or.inr ⟨rfl, h5.1⟩) h5.2 hhb
    · rw [if_neg h5] at hhb; simp at hhb

lemma walkQRFlat_sound {Nhi K10 B tsMin minExtra D b M rho : ℕ} {fac : ℝ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hM : M ≤ D) (hb1 : 1 ≤ b) (hbN : b ≤ Nhi)
    (htsMin : tsMin = 1 ∨ tsMin = 2)
    (hfac0 : 0 ≤ fac) (hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ))
    (hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ))
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 M)
    (hS_qr : ∀ d ∈ S_valid, ∀ q, q.Prime → q ∣ b → q ≠ 2 → (qrMask D q).testBit d = true)
    (extra : List (ℕ × ℕ)) (hminE : 3 ≤ minExtra)
    (hextra_pw : (extra.map Prod.fst).Pairwise (· < ·))
    (hextra_mem : ∀ e ∈ extra, e.1.Prime ∧ minExtra ≤ e.1 ∧ e.2 = qrMask D e.1)
    (hextra_cov : ∀ p, p.Prime → minExtra ≤ p → ∀ q ∈ extra.map Prod.fst, p ≤ q → p ∈ extra.map Prod.fst)
    (hextra_pow : ∀ p, p.Prime → minExtra ≤ p → p ^ (tsMin + 1) ≤ Nhi → p ∈ extra.map Prod.fst) :
    ∀ (small : List (ℕ × ℕ)) (m prod_b mult : ℕ),
      (small.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·) →
      (∀ e ∈ small, e.1.Prime ∧ 3 ≤ e.1 ∧ e.1 < minExtra ∧ e.2 = qrMask D e.1) →
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b ∨ p ∈ small.map Prod.fst) →
      1 ≤ prod_b → prod_b ∣ b →
      (∀ p ∈ prod_b.primeFactors, p < minExtra ∧ p ∉ small.map Prod.fst) →
      rho ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ small.map Prod.fst ∨ minExtra ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ d ∈ S_valid, m.testBit d = true) →
      walkQRFlat Nhi (Nhi + 1) (K10 * K10) B tsMin minExtra extra small m prod_b mult = true →
      (rho : ℝ) * (S_valid.card : ℝ) +
        (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
  intro small
  induction small with
  | nil =>
    intro m prod_b mult _ _ _ hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hwalk
    unfold walkQRFlat at hwalk
    have hF_eq : b.primeFactors.filter (fun p => p ∈ ([] : List (ℕ × ℕ)).map Prod.fst ∨ minExtra ≤ p) =
        b.primeFactors.filter (fun p => minExtra ≤ p) := by apply filter_congr; intro p _; simp
    rw [hF_eq] at hrho
    have hs1 : ∀ ex' m' pb' mu' mp', 3 ≤ mp' → (ex'.map Prod.fst).Pairwise (· < ·) →
        (∀ e ∈ ex', e.1.Prime ∧ mp' ≤ e.1 ∧ e.2 = qrMask D e.1) →
        (∀ p, p.Prime → mp' ≤ p → ∀ q ∈ ex'.map Prod.fst, p ≤ q → p ∈ ex'.map Prod.fst) →
        (∀ p, p.Prime → mp' ≤ p → p ^ (tsMin + 1) ≤ Nhi → p ∈ ex'.map Prod.fst) →
        1 ≤ pb' → pb' ∣ b → (∀ p ∈ pb'.primeFactors, p < mp') →
        rho ≤ mu' * 2 ^ (b.primeFactors.filter (fun p => mp' ≤ p)).card →
        m' < 2 ^ 12288 → m'.testBit 0 = false → (∀ d ∈ S_valid, m'.testBit d = true) →
        hbf1 Nhi (Nhi + 1) (K10 * K10) B tsMin ex' m' pb' mu' mp' = true →
        (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
      intro ex' m' pb' mu' mp' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hh
      rw [hbf1_eq] at hh
      exact hbStep_sound hNhi_lt hD hM hb1 hbN htsMin hfac0 hfac1 hfac2 S_valid hS_sub hS_qr _
        (fun e' m'' p' u' mp'' a1 a2 a3 a4 _ a6 a7 a8 a9 a10 a11 a12 hh' =>
          hbf0_sound hNhi_lt hD hM hb1 hbN hfac0 hfac1 hfac2 S_valid hS_sub a1 a2 (fun x hx => (a3 x hx).2.1) a4 a6 a7 a8 a9 a10 a11 a12 hh')
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hh
    have hs2 : ∀ ex' m' pb' mu' mp', 3 ≤ mp' → (ex'.map Prod.fst).Pairwise (· < ·) →
        (∀ e ∈ ex', e.1.Prime ∧ mp' ≤ e.1 ∧ e.2 = qrMask D e.1) →
        (∀ p, p.Prime → mp' ≤ p → ∀ q ∈ ex'.map Prod.fst, p ≤ q → p ∈ ex'.map Prod.fst) →
        (∀ p, p.Prime → mp' ≤ p → p ^ (tsMin + 1) ≤ Nhi → p ∈ ex'.map Prod.fst) →
        1 ≤ pb' → pb' ∣ b → (∀ p ∈ pb'.primeFactors, p < mp') →
        rho ≤ mu' * 2 ^ (b.primeFactors.filter (fun p => mp' ≤ p)).card →
        m' < 2 ^ 12288 → m'.testBit 0 = false → (∀ d ∈ S_valid, m'.testBit d = true) →
        hbf2 Nhi (Nhi + 1) (K10 * K10) B tsMin ex' m' pb' mu' mp' = true →
        (rho : ℝ) * (S_valid.card : ℝ) + (rho : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * fac ≤ (B : ℝ) := by
      intro ex' m' pb' mu' mp' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hh
      rw [hbf2_eq] at hh
      exact hbStep_sound hNhi_lt hD hM hb1 hbN htsMin hfac0 hfac1 hfac2 S_valid hS_sub hS_qr _ hs1
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hh
    rw [hbf3_eq] at hwalk
    exact hbStep_sound hNhi_lt hD hM hb1 hbN htsMin hfac0 hfac1 hfac2 S_valid hS_sub hS_qr _ hs2
      hminE hextra_pw hextra_mem hextra_cov hextra_pow hpb1 hpb_dvd (fun p hp => (hpb_lt p hp).1)
      hrho hm_lt hm0 hm_cov hwalk
  | cons hd rest ih =>
    rcases hd with ⟨q, mq⟩
    intro m prod_b mult hpw hsm_mem hsm_cov hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hwalk
    unfold walkQRFlat at hwalk; simp only [forceNat_eq] at hwalk
    set rem := Nhi / prod_b
    set F := b.primeFactors.filter (fun p => p ∈ ((q, mq) :: rest).map Prod.fst ∨ minExtra ≤ p)
    set trem := maxT2Tail rem extra ((q, mq) :: rest) 1 0
    have hq_prop := hsm_mem (q, mq) (List.mem_cons_self ..)
    dsimp only at hq_prop
    have hF_prop : ∀ p ∈ F, p.Prime ∧ p ∣ b ∧ ¬ p ∣ prod_b := by
      intro p hp; simp only [F, mem_filter, Nat.mem_primeFactors] at hp
      refine ⟨hp.1.1, hp.1.2.1, fun hd => ?_⟩
      have hlt := hpb_lt p (Nat.mem_primeFactors.mpr ⟨hp.1.1, hd, by omega⟩)
      rcases hp.2 with h1 | h2; exact hlt.2 h1; omega
    have hprod_le_rem : ∏ p ∈ F, p ≤ rem := by
      have hle : prod_b * (∏ p ∈ F, p) ≤ Nhi := (Nat.le_of_dvd (by omega) (mul_prod_dvd_of_disj hpb_dvd hF_prop)).trans hbN
      exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hle)
    have hF3 : ∀ p ∈ F, 3 ≤ p := by
      intro p hp; simp only [F, mem_filter, List.map_cons, List.mem_cons] at hp
      rcases hp.2 with (rfl | hrest) | hge
      · exact hq_prop.2.1
      · rw [List.mem_map] at hrest; obtain ⟨e, he, rfl⟩ := hrest; exact (hsm_mem e (List.mem_cons_of_mem _ he)).2.1
      · omega
    have hF_le_trem : F.card ≤ trem := by
      have hrem_lt : rem < 3 ^ 20 := lt_of_le_of_lt (Nat.div_le_self _ _) hNhi_lt
      have heq : trem = maxT2 rem minExtra extra ((q, mq) :: rest) 1 0 :=
        maxT2Tail_eq_maxT2 rem minExtra extra (fun e he => (hextra_mem e he).2.1) ((q, mq) :: rest) 1 0
      rw [heq]
      simpa using maxT2_go_le rem minExtra hrem_lt extra
        (fun x hx => by rw [List.mem_map] at hx; obtain ⟨e, he, rfl⟩ := hx; exact (hextra_mem e he).2.1)
        F hF3 hprod_le_rem ((q, mq) :: rest) [] (by simpa using hpw)
        (fun p hp r hr hpr => by
          simp only [F, mem_filter, Nat.mem_primeFactors] at hp; simp only [List.nil_append]
          rcases hp.2 with h1 | h2
          · exact List.mem_append_left _ h1
          · rw [List.mem_append] at hr; rcases hr with hr1 | hr2
            · rw [List.mem_map] at hr1; obtain ⟨e, he, rfl⟩ := hr1; have := (hsm_mem e he).2.2.1; omega
            · exact List.mem_append_right _ (hextra_cov p hp.1.1 h2 r hr2 hpr))
    by_cases hev_tr : evalMask11 (Nhi + 1) (K10 * K10) B prod_b (mult * (1 <<< trem)) m = true
    · apply eval_finish_of_pb hD hM hpb1 (Nat.le_of_dvd (by omega) hpb_dvd) hfac0 hfac1 hfac2 S_valid hS_sub hm_lt hm0 hm_cov _ hev_tr
      rw [Nat.shiftLeft_eq, one_mul]
      exact le_trans hrho (Nat.mul_le_mul_left mult (Nat.pow_le_pow_right (by decide) hF_le_trem))
    · rw [if_neg hev_tr, Bool.and_eq_true] at hwalk
      obtain ⟨hwalk_no, hwalk_yes⟩ := hwalk
      have hpw_rest : (rest.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·) := by
        simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hpw; exact hpw.2
      have hsm_mem_rest : ∀ e ∈ rest, e.1.Prime ∧ 3 ≤ e.1 ∧ e.1 < minExtra ∧ e.2 = qrMask D e.1 :=
        fun e he => hsm_mem e (List.mem_cons_of_mem _ he)
      have hq_not_rest : q ∉ rest.map Prod.fst := by
        simp only [List.map_cons, List.cons_append, List.pairwise_cons] at hpw
        intro hm; have := hpw.1 q (List.mem_append_left _ hm); omega
      by_cases hqb : q ∣ b
      · have hq_not_pb : ¬ q ∣ prod_b := fun hd =>
          (hpb_lt q (Nat.mem_primeFactors.mpr ⟨hq_prop.1, hd, by omega⟩)).2 (List.mem_cons_self ..)
        have hpb'_dvd : prod_b * q ∣ b :=
          (((Nat.Prime.coprime_iff_not_dvd hq_prop.1).mpr hq_not_pb).symm).mul_dvd_of_dvd_of_dvd hpb_dvd hqb
        have hpb'_le : Nat.ble (prod_b * q) Nhi = true := Nat.ble_eq.mpr ((Nat.le_of_dvd (by omega) hpb'_dvd).trans hbN)
        rw [if_pos hpb'_le] at hwalk_yes
        have hpb'_lt : ∀ p ∈ (prod_b * q).primeFactors, p < minExtra ∧ p ∉ rest.map Prod.fst := by
          intro p hp; rw [Nat.primeFactors_mul (by omega) hq_prop.1.ne_zero, mem_union] at hp
          rcases hp with h1 | h2
          · exact ⟨(hpb_lt p h1).1, fun hm => (hpb_lt p h1).2 (List.mem_cons_of_mem _ hm)⟩
          · rw [hq_prop.1.primeFactors, mem_singleton] at h2; subst h2; exact ⟨hq_prop.2.2.1, hq_not_rest⟩
        have hqF : q ∈ F := by
          simp only [F, mem_filter, Nat.mem_primeFactors]; exact ⟨⟨hq_prop.1, hqb, by omega⟩, Or.inl (List.mem_cons_self ..)⟩
        have hF'_eq : b.primeFactors.filter (fun p => p ∈ rest.map Prod.fst ∨ minExtra ≤ p) = F.erase q := by
          ext p; simp only [F, mem_erase, mem_filter, List.map_cons, List.mem_cons]
          constructor
          · rintro ⟨hp, h1 | h2⟩
            · exact ⟨fun heq => hq_not_rest (heq ▸ h1), hp, Or.inl (Or.inr h1)⟩
            · exact ⟨by have := hq_prop.2.2.1; omega, hp, Or.inr h2⟩
          · rintro ⟨hne, hp, (rfl | hrest) | hge⟩
            · exact absurd rfl hne
            · exact ⟨hp, Or.inl hrest⟩
            · exact ⟨hp, Or.inr hge⟩
        have hrho' : rho ≤ mult * 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ rest.map Prod.fst ∨ minExtra ≤ p)).card := by
          rw [hF'_eq, card_erase_of_mem hqF]
          have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨q, hqF⟩
          have hpow : 2 * 2 ^ (F.card - 1) = 2 ^ F.card := by rw [← pow_succ', Nat.sub_add_cancel hpos]
          calc rho ≤ mult * 2 ^ F.card := hrho
            _ = mult * (2 * 2 ^ (F.card - 1)) := by rw [hpow]
            _ = mult * 2 * 2 ^ (F.card - 1) := by ring
        have hsm_cov' : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b * q ∨ p ∈ rest.map Prod.fst := by
          intro p hp hp2 hplt
          rcases hsm_cov p hp hp2 hplt with hd | hmem
          · exact Or.inl (dvd_mul_of_dvd_left hd q)
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · exact Or.inl (dvd_mul_left p prod_b)
            · exact Or.inr hrest
        have hm'_cov : ∀ d ∈ S_valid, (m &&& mq).testBit d = true := by
          intro d hd
          rw [Nat.testBit_land, hm_cov d hd, hq_prop.2.2.2,
            hS_qr d hd q hq_prop.1 hqb (by have := hq_prop.2.1; omega), Bool.and_true]
        exact ih (m &&& mq) (prod_b * q) (mult * 2) hpw_rest hsm_mem_rest hsm_cov'
          (Nat.mul_pos hpb1 hq_prop.1.pos) hpb'_dvd hpb'_lt hrho'
          (land_lt_two_pow_left hm_lt) (by rw [Nat.testBit_land, hm0, Bool.false_and]) hm'_cov hwalk_yes
      · have hF'_eq : b.primeFactors.filter (fun p => p ∈ rest.map Prod.fst ∨ minExtra ≤ p) = F := by
          ext p; simp only [F, mem_filter, List.map_cons, List.mem_cons]
          constructor
          · rintro ⟨hp, h1 | h2⟩; exact ⟨hp, Or.inl (Or.inr h1)⟩; exact ⟨hp, Or.inr h2⟩
          · rintro ⟨hp, (rfl | hrest) | hge⟩
            · exact absurd (Nat.dvd_of_mem_primeFactors hp) hqb
            · exact ⟨hp, Or.inl hrest⟩
            · exact ⟨hp, Or.inr hge⟩
        have hsm_cov' : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b ∨ p ∈ rest.map Prod.fst := by
          intro p hp hp2 hplt
          rcases hsm_cov p hp hp2 hplt with hd | hmem
          · exact Or.inl hd
          · simp only [List.map_cons, List.mem_cons] at hmem
            rcases hmem with rfl | hrest
            · exact absurd (Nat.dvd_of_mem_primeFactors hp) hqb
            · exact Or.inr hrest
        have hpb_lt' : ∀ p ∈ prod_b.primeFactors, p < minExtra ∧ p ∉ rest.map Prod.fst :=
          fun p hp => ⟨(hpb_lt p hp).1, fun hm => (hpb_lt p hp).2 (List.mem_cons_of_mem _ hm)⟩
        rw [← hF'_eq] at hrho
        exact ih m prod_b mult hpw_rest hsm_mem_rest hsm_cov'
          hpb1 hpb_dvd hpb_lt' hrho hm_lt hm0 hm_cov hwalk_no
-- Part 1B: sqrtCount, rhoBound, rootSet (adapted from H3.lean, Apache-2.0)
-- =========================================================================

lemma card_mod_eq_le (N Q r : ℕ) :
    ((Icc 1 N).filter (fun a => a % Q = r)).card ≤ N / Q + 1 := by

  calc ((Icc 1 N).filter (fun a => a % Q = r)).card
      ≤ (range (N / Q + 1)).card := by
        apply card_le_card_of_injOn (fun a => a / Q)
        · intro a ha
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2)
        · intro a ha a' ha' h
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ha'
          simp only at h
          rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod a' Q, h, ha.2, ha'.2]
    _ = N / Q + 1 := card_range _


def sqrtCount (b c : ℕ) : ℕ := ((range b).filter (fun x => x * x % b = c % b)).card

theorem sqrtCount_mul_le {b₁ b₂ : ℕ} (h : Nat.Coprime b₁ b₂) (c : ℕ) :
    sqrtCount (b₁ * b₂) c ≤ sqrtCount b₁ c * sqrtCount b₂ c := by
  unfold sqrtCount
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => (x % b₁, x % b₂))
  · intro x hx
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hx
    have hb₁ : 0 < b₁ := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hb₂ : 0 < b₂ := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
    have hmod := hx.2
    simp only [coe_product, coe_filter, Set.mem_prod, Set.mem_ofPred_eq, mem_range]
    refine ⟨⟨Nat.mod_lt _ hb₁, ?_⟩, ⟨Nat.mod_lt _ hb₂, ?_⟩⟩
    · have : x * x % b₁ = c % b₁ := by
        have := congrArg (· % b₁) hmod
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_right b₁ b₂)] using this
      rw [← Nat.mul_mod]; exact this
    · have : x * x % b₂ = c % b₂ := by
        have := congrArg (· % b₂) hmod
        simpa [Nat.mod_mod_of_dvd _ (dvd_mul_left b₂ b₁)] using this
      rw [← Nat.mul_mod]; exact this
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 : x ≡ y [MOD b₁] := hxy.1
    have h2 : x ≡ y [MOD b₂] := hxy.2
    have h12 : x ≡ y [MOD b₁ * b₂] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h12
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h12

theorem sqrtCount_oddPrimePow_le {p e c : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hpc : ¬ p ∣ c) :
    sqrtCount (p ^ e) c ≤ 2 := by
  unfold sqrtCount
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp only [pow_zero]
    calc ((range 1).filter (fun x => x * x % 1 = c % 1)).card ≤ (range 1).card := card_filter_le _ _
      _ ≤ 2 := by simp
  set P := p ^ e with hP
  set S := (range P).filter (fun x => x * x % P = c % P)
  by_cases hS : S = ∅
  · rw [hS]; simp
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hS
  have hPpos : 0 < P := pow_pos hp.pos e
  have hpP : p ∣ P := dvd_pow_self p he.ne'

  have hnd : ∀ z, z * z % P = c % P → ¬ p ∣ z := by
    intro z hz hpz
    apply hpc
    have h2 : (z * z) % P % p = c % P % p := by rw [hz]
    rw [Nat.mod_mod_of_dvd _ hpP, Nat.mod_mod_of_dvd _ hpP] at h2
    exact Nat.dvd_of_mod_eq_zero (h2 ▸ Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hpz z))
  simp only [S, mem_filter, mem_range] at hx₀
  have hx0 := hnd x₀ hx₀.2
  have key : ∀ y ∈ S, y = x₀ ∨ y = P - x₀ := by
    intro y hy
    simp only [S, mem_filter, mem_range] at hy

    have hmod : y * y ≡ x₀ * x₀ [MOD P] := by unfold Nat.ModEq; rw [hx₀.2, hy.2]
    have hdvd : (P : ℤ) ∣ ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) := by
      have := (Nat.modEq_iff_dvd.mp hmod)
      push_cast at this
      have e1 : ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) = (x₀ : ℤ) * x₀ - y * y := by ring
      rw [e1]; exact this
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp

    have hnot : ¬ ((p : ℤ) ∣ (x₀ : ℤ) - y ∧ (p : ℤ) ∣ (x₀ : ℤ) + y) := by
      rintro ⟨h1, h2⟩
      have h3 : (p : ℤ) ∣ 2 * (x₀ : ℤ) := by
        have := dvd_add h1 h2; rw [show (x₀ : ℤ) - y + (x₀ + y) = 2 * x₀ by ring] at this; exact this
      rcases hpZ.dvd_or_dvd h3 with h4 | h4
      · have : p ∣ 2 := by exact_mod_cast h4
        exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
      · exact hx0 (by exact_mod_cast h4)
    have hPZ : (P : ℤ) = (p : ℤ) ^ e := by rw [hP]; push_cast; ring
    by_cases hu : (p : ℤ) ∣ (x₀ : ℤ) - y
    ·
      have hv : ¬ (p : ℤ) ∣ (x₀ : ℤ) + y := fun hv => hnot ⟨hu, hv⟩
      have hcop : IsCoprime ((p : ℤ) ^ e) ((x₀ : ℤ) + y) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hv)
      have : (P : ℤ) ∣ (x₀ : ℤ) - y := by
        rw [hPZ] at hdvd ⊢; exact hcop.dvd_of_dvd_mul_right hdvd
      left
      have hlt : |(x₀ : ℤ) - y| < (P : ℤ) := by
        rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd this hlt
      omega
    ·
      have hcop : IsCoprime ((p : ℤ) ^ e) ((x₀ : ℤ) - y) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpZ).mpr hu)
      have h1 : (P : ℤ) ∣ (x₀ : ℤ) + y := by
        rw [hPZ] at hdvd ⊢; exact hcop.dvd_of_dvd_mul_left hdvd
      have h2 : P ∣ x₀ + y := by exact_mod_cast h1
      right
      obtain ⟨k, hk⟩ := h2
      have hx0pos : 0 < x₀ := Nat.pos_of_ne_zero (fun h => hx0 (h ▸ dvd_zero p))
      rcases k with _ | _ | k
      · omega
      · omega
      · nlinarith
  calc S.card ≤ ({x₀, P - x₀} : Finset ℕ).card := by
        apply card_le_card; intro y hy
        rcases key y hy with h | h <;> simp [h]
    _ ≤ 2 := card_le_two

lemma two_pow_sq_eq {e : ℕ} (he : 3 ≤ e) {x y : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : (2 : ℤ) ^ e ∣ (x - y) * (x + y)) :
    (2 : ℤ) ^ (e - 1) ∣ x - y ∨ (2 : ℤ) ^ (e - 1) ∣ x + y := by
  obtain ⟨u, hu⟩ : (2 : ℤ) ∣ x - y := Int.dvd_of_emod_eq_zero (by omega)
  obtain ⟨v, hv⟩ : (2 : ℤ) ∣ x + y := Int.dvd_of_emod_eq_zero (by omega)
  have hsum : u + v = x := by linarith
  have h4 : (2 : ℤ) ^ e = 2 * 2 * 2 ^ (e - 2) := by
    conv_lhs => rw [show e = (e - 2) + 2 from by omega]
    rw [pow_add]; ring
  have hdvd : (2 : ℤ) ^ (e - 2) ∣ u * v := by
    rw [hu, hv, h4] at h
    have : (2 * 2 * 2 ^ (e - 2) : ℤ) ∣ 2 * 2 * (u * v) := by
      rw [show (2 : ℤ) * u * (2 * v) = 2 * 2 * (u * v) by ring] at h; exact h
    exact (mul_dvd_mul_iff_left (by norm_num : (2 * 2 : ℤ) ≠ 0)).mp this
  have hodd2 : ∀ w : ℤ, w % 2 = 1 → IsCoprime ((2 : ℤ) ^ (e - 2)) w := by
    intro w hw
    apply IsCoprime.pow_left
    exact (Prime.coprime_iff_not_dvd Int.prime_two).mpr (by omega)
  have hpow : (2 : ℤ) ^ (e - 1) = 2 * 2 ^ (e - 2) := by
    rw [← pow_succ']; congr 1; omega
  rcases Int.emod_two_eq_zero_or_one u with hu0 | hu1
  ·
    have hv1 : v % 2 = 1 := by omega
    have := (hodd2 v hv1).dvd_of_dvd_mul_right hdvd
    left; rw [hu, hpow]; exact mul_dvd_mul_left 2 this
  ·
    have := (hodd2 u hu1).dvd_of_dvd_mul_left hdvd
    right; rw [hv, hpow]; exact mul_dvd_mul_left 2 this

theorem sqrtCount_twoPow_le {e c : ℕ} (hc : c % 2 = 1) : sqrtCount (2 ^ e) c ≤ 4 := by
  unfold sqrtCount
  rcases Nat.lt_or_ge e 3 with he | he
  · calc ((range (2 ^ e)).filter (fun x => x * x % 2 ^ e = c % 2 ^ e)).card ≤ (range (2 ^ e)).card :=
          card_filter_le _ _
      _ = 2 ^ e := card_range _
      _ ≤ 4 := by interval_cases e <;> norm_num
  set P := 2 ^ e with hP
  set Q := 2 ^ (e - 1) with hQ
  have hPQ : P = 2 * Q := by rw [hP, hQ, ← pow_succ']; congr 1; omega
  have hQpos : 0 < Q := pow_pos (by norm_num) _
  set S := (range P).filter (fun x => x * x % P = c % P)
  by_cases hS : S = ∅
  · rw [hS]; simp
  obtain ⟨x₀, hx₀⟩ := nonempty_iff_ne_empty.mpr hS
  have h2P : 2 ∣ P := by rw [hPQ]; exact dvd_mul_right 2 Q
  have hoddsol : ∀ z, z * z % P = c % P → z % 2 = 1 := by
    intro z hz
    have h2 : (z * z) % P % 2 = c % P % 2 := by rw [hz]
    rw [Nat.mod_mod_of_dvd _ h2P, Nat.mod_mod_of_dvd _ h2P, hc] at h2
    rcases Nat.mod_two_eq_zero_or_one z with h | h
    · rw [Nat.mul_mod, h] at h2; simp at h2
    · exact h
  simp only [S, mem_filter, mem_range] at hx₀
  have hx0o := hoddsol x₀ hx₀.2

  have key : ∀ y ∈ S, y % Q = x₀ % Q ∨ (y + x₀) % Q = 0 := by
    intro y hy
    simp only [S, mem_filter, mem_range] at hy
    have hyo := hoddsol y hy.2
    have hmod : y * y ≡ x₀ * x₀ [MOD P] := by unfold Nat.ModEq; rw [hx₀.2, hy.2]
    have hdvd : ((2 : ℤ) ^ e) ∣ ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) := by
      have := (Nat.modEq_iff_dvd.mp hmod)
      rw [hP] at this; push_cast at this
      have e1 : ((x₀ : ℤ) - y) * ((x₀ : ℤ) + y) = (x₀ : ℤ) * x₀ - y * y := by ring
      rw [e1]; exact this
    have hQZ : ((Q : ℕ) : ℤ) = (2 : ℤ) ^ (e - 1) := by rw [hQ]; push_cast; ring
    rcases two_pow_sq_eq he (by omega) (by omega) hdvd with h1 | h1
    · left
      have : ((Q : ℕ) : ℤ) ∣ (x₀ : ℤ) - y := by rw [hQZ]; exact h1
      exact (Nat.modEq_iff_dvd).mpr this
    · right
      have : ((Q : ℕ) : ℤ) ∣ (x₀ : ℤ) + y := by rw [hQZ]; exact h1
      have h2 : Q ∣ y + x₀ := by
        have : ((Q : ℕ) : ℤ) ∣ ((y + x₀ : ℕ) : ℤ) := by push_cast; rwa [add_comm]
        exact_mod_cast this
      exact Nat.mod_eq_zero_of_dvd h2

  set r₁ := x₀ % Q
  set r₂ := (Q - x₀ % Q) % Q
  calc S.card ≤ ({r₁, r₁ + Q, r₂, r₂ + Q} : Finset ℕ).card := by
        apply card_le_card
        intro y hy
        have hyP : y < P := by simp only [S, mem_filter, mem_range] at hy; exact hy.1
        have hr1 : r₁ < Q := Nat.mod_lt _ hQpos
        rcases key y hy with h | h
        ·
          have : y = r₁ ∨ y = r₁ + Q := by
            have := Nat.div_add_mod y Q
            have hq : y / Q < 2 := by rw [Nat.div_lt_iff_lt_mul hQpos]; omega
            interval_cases hyq : y / Q <;> omega
          rcases this with h' | h' <;> simp [h']
        ·
          have hy2 : y % Q = r₂ := by
            have ha : y % Q < Q := Nat.mod_lt _ hQpos
            have hb : x₀ % Q < Q := Nat.mod_lt _ hQpos
            rw [Nat.add_mod] at h
            have hdm := Nat.div_add_mod (y % Q + x₀ % Q) Q
            rw [h] at hdm
            have hq : (y % Q + x₀ % Q) / Q < 2 := by rw [Nat.div_lt_iff_lt_mul hQpos]; omega
            simp only [r₂]
            interval_cases hq' : (y % Q + x₀ % Q) / Q
            ·
              have h0 : x₀ % Q = 0 := by omega
              have h0' : y % Q = 0 := by omega
              rw [h0, h0', Nat.sub_zero, Nat.mod_self]
            ·
              rcases Nat.eq_zero_or_pos (x₀ % Q) with h0 | h0
              · rw [h0, Nat.sub_zero, Nat.mod_self]; omega
              · rw [Nat.mod_eq_of_lt (show Q - x₀ % Q < Q by omega)]; omega
          have : y = r₂ ∨ y = r₂ + Q := by
            have := Nat.div_add_mod y Q
            have hq : y / Q < 2 := by rw [Nat.div_lt_iff_lt_mul hQpos]; omega
            interval_cases hyq : y / Q <;> omega
          rcases this with h' | h' <;> simp [h']
    _ ≤ 4 := by
        calc ({r₁, r₁ + Q, r₂, r₂ + Q} : Finset ℕ).card
            ≤ ({r₁ + Q, r₂, r₂ + Q} : Finset ℕ).card + 1 := card_insert_le _ _
          _ ≤ (({r₂, r₂ + Q} : Finset ℕ).card + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ ≤ ((({r₂ + Q} : Finset ℕ).card + 1) + 1) + 1 := by gcongr; exact card_insert_le _ _
          _ = 4 := by simp

lemma sqrtCount_two_le {c : ℕ} (hc : c % 2 = 1) : sqrtCount (2 ^ 1) c ≤ 1 := by
  unfold sqrtCount; rw [pow_one, hc]; decide

lemma sqrtCount_four_le {c : ℕ} (hc : c % 2 = 1) : sqrtCount (2 ^ 2) c ≤ 2 := by
  unfold sqrtCount
  have : c % 4 = 1 ∨ c % 4 = 3 := by omega
  norm_num
  rcases this with h | h <;> rw [h] <;> decide

def oddOmega (b : ℕ) : ℕ := (b.primeFactors.filter (· ≠ 2)).card

def twoFactor (b : ℕ) : ℕ := if 8 ∣ b then 4 else if 4 ∣ b then 2 else 1

def rhoBound (b : ℕ) : ℕ := twoFactor b * 2 ^ oddOmega b

lemma oddOmega_mul {a b : ℕ} (h : Nat.Coprime a b) : oddOmega (a * b) = oddOmega a + oddOmega b := by
  unfold oddOmega
  rw [Nat.Coprime.primeFactors_mul h, filter_union]
  exact card_union_of_disjoint (disjoint_filter_filter h.disjoint_primeFactors)

lemma twoFactor_mul {a b : ℕ} (h : Nat.Coprime a b) : twoFactor a * twoFactor b = twoFactor (a * b) := by

  have h2 : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha, hb⟩
    have := Nat.Coprime.coprime_dvd_left ha (Nat.Coprime.coprime_dvd_right hb h)
    norm_num at this
  have key : ∀ x y : ℕ, ¬ 2 ∣ x → twoFactor x * twoFactor y = twoFactor (x * y) := by
    intro x y hx
    have hx8 : ¬ 8 ∣ x := fun h8 => hx (dvd_trans (by norm_num) h8)
    have hx4 : ¬ 4 ∣ x := fun h4 => hx (dvd_trans (by norm_num) h4)
    have c8 : Nat.Coprime 8 x := Nat.Coprime.pow_left 3 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx)
    have c4 : Nat.Coprime 4 x := Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx)
    have e8 : 8 ∣ x * y ↔ 8 ∣ y := ⟨fun h => c8.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h x⟩
    have e4 : 4 ∣ x * y ↔ 4 ∣ y := ⟨fun h => c4.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h x⟩
    unfold twoFactor
    simp only [hx8, hx4, ite_false, one_mul, e8, e4]
  by_cases ha : 2 ∣ a
  · have hb : ¬ 2 ∣ b := fun hb => h2 ⟨ha, hb⟩
    rw [mul_comm, mul_comm a b]; exact key b a hb
  · exact key a b ha

lemma rhoBound_mul {a b : ℕ} (h : Nat.Coprime a b) : rhoBound a * rhoBound b = rhoBound (a * b) := by
  unfold rhoBound
  rw [oddOmega_mul h, pow_add, ← twoFactor_mul h]; ring

theorem sqrtCount_le_rhoBound : ∀ b c, Nat.Coprime c b → sqrtCount b c ≤ rhoBound b := by
  intro b
  induction b using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro c hc
    rcases eq_or_ne p 2 with rfl | hp2
    · have hodd : c % 2 = 1 := by
        have : Nat.Coprime c 2 := Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 hn.ne') hc
        rcases Nat.mod_two_eq_zero_or_one c with h | h
        · exact absurd (Nat.dvd_of_mod_eq_zero h) (by
            intro h2; have := Nat.Coprime.coprime_dvd_left h2 this; norm_num at this)
        · exact h
      have hω : oddOmega (2 ^ n) = 0 := by
        unfold oddOmega; rw [Nat.primeFactors_prime_pow hn.ne' Nat.prime_two]; simp
      unfold rhoBound; rw [hω, pow_zero, mul_one]
      rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h1 | h2 | h3
      · subst h1; calc sqrtCount (2 ^ 1) c ≤ 1 := sqrtCount_two_le hodd
          _ = twoFactor (2 ^ 1) := by decide
      · subst h2; calc sqrtCount (2 ^ 2) c ≤ 2 := sqrtCount_four_le hodd
          _ = twoFactor (2 ^ 2) := by decide
      · calc sqrtCount (2 ^ n) c ≤ 4 := sqrtCount_twoPow_le hodd
          _ = twoFactor (2 ^ n) := by
            unfold twoFactor
            have : 8 ∣ 2 ^ n := by
              have : (8 : ℕ) = 2 ^ 3 := by norm_num
              rw [this]; exact Nat.pow_dvd_pow 2 h3
            simp [this]
    · have hpc : ¬ p ∣ c := by
        intro h
        have : p ∣ Nat.gcd c (p ^ n) := Nat.dvd_gcd h (dvd_pow_self p hn.ne')
        rw [hc] at this
        exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      calc sqrtCount (p ^ n) c ≤ 2 := sqrtCount_oddPrimePow_le hp hp2 hpc
        _ = rhoBound (p ^ n) := by
          unfold rhoBound oddOmega
          rw [Nat.primeFactors_prime_pow hn.ne' hp]
          have h2 : ¬ 2 ∣ p ^ n := by
            intro h
            have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h)
            exact hp2 this.symm
          have h8 : ¬ 8 ∣ p ^ n := fun h8 => h2 (dvd_trans (by norm_num) h8)
          have h4 : ¬ 4 ∣ p ^ n := fun h4 => h2 (dvd_trans (by norm_num) h4)
          simp [twoFactor, h8, h4, Finset.filter_singleton, hp2]
  | zero => intro c _; simp [sqrtCount]
  | one =>
    intro c _
    unfold sqrtCount rhoBound oddOmega twoFactor
    calc ((range 1).filter (fun x => x * x % 1 = c % 1)).card ≤ (range 1).card := card_filter_le _ _
      _ = 1 := by simp
      _ ≤ _ := by simp
  | coprime a b ha hb hab iha ihb =>
    intro c hc
    calc sqrtCount (a * b) c ≤ sqrtCount a c * sqrtCount b c := sqrtCount_mul_le hab c
      _ ≤ rhoBound a * rhoBound b := Nat.mul_le_mul
          (iha c (Nat.Coprime.coprime_mul_right_right hc)) (ihb c (Nat.Coprime.coprime_mul_left_right hc))
      _ = rhoBound (a * b) := rhoBound_mul hab


def oddPF (b : ℕ) : Finset ℕ := b.primeFactors.filter (· ≠ 2)

lemma oddOmega_eq (b : ℕ) : oddOmega b = (oddPF b).card := rfl

lemma oddPF_prime {b p : ℕ} (hp : p ∈ oddPF b) : p.Prime ∧ p ≠ 2 := by
  unfold oddPF at hp
  rw [mem_filter, Nat.mem_primeFactors] at hp
  exact ⟨hp.1.1, hp.2⟩


def rootSet (b m : ℕ) : Finset ℕ := (range b).filter (fun s => s * s * m % b = 1 % b)

lemma card_rootSet_le (b m : ℕ) : (rootSet b m).card ≤ rhoBound b := by
  by_cases hR : rootSet b m = ∅
  · rw [hR]; simp
  obtain ⟨s₀, hs₀⟩ := nonempty_iff_ne_empty.mpr hR
  simp only [rootSet, mem_filter, mem_range] at hs₀

  have hcop : Nat.Coprime (s₀ * s₀ * m) b := by
    have : s₀ * s₀ * m ≡ 1 [MOD b] := hs₀.2
    have h := Nat.ModEq.gcd_eq this
    rw [Nat.gcd_one_left] at h
    exact h
  have hm : Nat.Coprime m b := Nat.Coprime.coprime_mul_left hcop
  have hs : Nat.Coprime (s₀ * s₀) b := Nat.Coprime.coprime_mul_right hcop
  calc (rootSet b m).card ≤ sqrtCount b (s₀ * s₀) := by
        apply card_le_card
        intro x hx
        simp only [rootSet, mem_filter, mem_range] at hx
        simp only [mem_filter, mem_range]
        refine ⟨hx.1, ?_⟩

        have h1 : x * x * m ≡ s₀ * s₀ * m [MOD b] := by
          unfold Nat.ModEq; rw [hx.2, hs₀.2]
        have h2 : x * x ≡ s₀ * s₀ [MOD b] :=
          Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hm) h1
        exact h2
    _ ≤ rhoBound b := sqrtCount_le_rhoBound b _ hs

lemma card_mod_mem_le (X b : ℕ) (R : Finset ℕ) :
    ((Icc 1 X).filter (fun p => p % b ∈ R)).card ≤ R.card * (X / b + 1) := by
  calc ((Icc 1 X).filter (fun p => p % b ∈ R)).card
      ≤ (R.biUnion (fun r => (Icc 1 X).filter (fun p => p % b = r))).card := by
        apply card_le_card; intro p hp
        simp only [mem_filter] at hp
        simp only [mem_biUnion, mem_filter]
        exact ⟨p % b, hp.2, hp.1, rfl⟩
    _ ≤ ∑ r ∈ R, ((Icc 1 X).filter (fun p => p % b = r)).card := card_biUnion_le
    _ ≤ ∑ _r ∈ R, (X / b + 1) := sum_le_sum (fun r _ => card_mod_eq_le X b r)
    _ = R.card * (X / b + 1) := by simp


-- =========================================================================
-- Part 1C: exSetPred -> walkQR bridge & 7 mask lemmas
-- =========================================================================

def exSetPred (P : ℕ → Prop) [DecidablePred P] (N b Y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => P a ∧ ∃ p ∈ Icc (Y + 1) (N * b + 1), p.Prime ∧ p * p ∣ a * b + 1)

theorem card_exSetPred_le_sum (P : ℕ → Prop) [DecidablePred P] (N b Y : ℕ)
    (hb : 1 ≤ b) (hY : 1 ≤ Y)
    (S_valid : Finset ℕ) (hS_sub : S_valid ⊆ Icc 1 ((N * b + 1) / ((Y + 1) * (Y + 1))))
    (hS_cov : ∀ a ∈ exSetPred P N b Y, ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, a * b + 1 = p * p * d → d ∈ S_valid) :
    ((exSetPred P N b Y).card : ℝ) ≤
      (rhoBound b : ℝ) * (S_valid.card : ℝ) +
        (rhoBound b : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * (√((N * b + 1 : ℕ) : ℝ) / b) := by
  classical
  set K := N * b + 1 with hK
  let Pm : ℕ → Finset ℕ := fun m => (Icc 1 (Nat.sqrt (K / m))).filter (fun p => p % b ∈ rootSet b m)
  have hcard : (exSetPred P N b Y).card ≤ (S_valid.sigma Pm).card := by
    calc (exSetPred P N b Y).card
        ≤ ((S_valid.sigma Pm).image (fun x => (x.2 * x.2 * x.1 - 1) / b)).card := by
          apply card_le_card
          intro a ha
          have ha_orig := ha
          simp only [exSetPred, mem_filter, mem_Icc] at ha
          obtain ⟨⟨ha1, haN⟩, hPa, p, hpI, hp_pr, hdvd⟩ := ha
          have hp1 : Y + 1 ≤ p := hpI.1
          obtain ⟨m, hm⟩ := hdvd
          have hab : a * b + 1 ≤ K := by rw [hK]; nlinarith
          have hm1 : 1 ≤ m := by
            rcases Nat.eq_zero_or_pos m with h0 | h0
            · rw [h0] at hm; simp at hm
            · exact h0
          have hm_in : m ∈ S_valid := hS_cov a ha_orig p hp1 hp_pr m hm
          rw [mem_image]
          refine ⟨⟨m, p⟩, ?_, ?_⟩
          · simp only [mem_sigma, Pm, mem_filter, mem_Icc]
            refine ⟨hm_in, ⟨by omega, ?_⟩, ?_⟩
            · apply Nat.le_sqrt.mpr
              rw [Nat.le_div_iff_mul_le (by omega)]
              rw [show p * p * m = a * b + 1 by rw [hm]]; exact hab
            · simp only [rootSet, mem_filter, mem_range]
              refine ⟨Nat.mod_lt _ (by omega), ?_⟩
              have h1 : p * p * m % b = 1 % b := by
                rw [← hm, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
              have h2 : p % b * (p % b) * m % b = p * p * m % b :=
                (((Nat.mod_modEq p b).mul (Nat.mod_modEq p b)).mul_right m)
              rw [h2, h1]
          · simp only
            rw [show p * p * m = a * b + 1 by rw [hm], Nat.add_sub_cancel, Nat.mul_div_cancel _ (by omega)]
      _ ≤ (S_valid.sigma Pm).card := card_image_le
  have hsig : (S_valid.sigma Pm).card ≤ ∑ m ∈ S_valid, rhoBound b * (Nat.sqrt (K / m) / b + 1) := by
    rw [card_sigma]
    apply sum_le_sum; intro m _
    calc (Pm m).card ≤ (rootSet b m).card * (Nat.sqrt (K / m) / b + 1) := card_mod_mem_le _ _ _
      _ ≤ rhoBound b * (Nat.sqrt (K / m) / b + 1) := Nat.mul_le_mul_right _ (card_rootSet_le b m)
  have hterm : ∀ m ∈ S_valid, ((Nat.sqrt (K / m) / b + 1 : ℕ) : ℝ) ≤
      √(K : ℝ) / b * (1 / √(m : ℝ)) + 1 := by
    intro m hm
    have hmI := mem_Icc.mp (hS_sub hm)
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hmI.1
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    push_cast
    have h1 : ((Nat.sqrt (K / m) / b : ℕ) : ℝ) ≤ (Nat.sqrt (K / m) : ℝ) / b := Nat.cast_div_le
    have h2 : (Nat.sqrt (K / m) : ℝ) ≤ √((K / m : ℕ) : ℝ) := Real.nat_sqrt_le_real_sqrt
    have h3 : ((K / m : ℕ) : ℝ) ≤ (K : ℝ) / m := Nat.cast_div_le
    have h4 : √((K / m : ℕ) : ℝ) ≤ √((K : ℝ) / m) := Real.sqrt_le_sqrt h3
    have h5 : √((K : ℝ) / m) = √(K : ℝ) * (1 / √(m : ℝ)) := by
      rw [Real.sqrt_div' _ hm0.le, div_eq_mul_one_div]
    have : (Nat.sqrt (K / m) : ℝ) / b ≤ √(K : ℝ) / b * (1 / √(m : ℝ)) := by
      rw [div_mul_eq_mul_div, ← h5]
      exact div_le_div_of_nonneg_right (h2.trans h4) hbpos.le
    linarith
  calc ((exSetPred P N b Y).card : ℝ)
      ≤ ((∑ m ∈ S_valid, rhoBound b * (Nat.sqrt (K / m) / b + 1) : ℕ) : ℝ) := by
        exact_mod_cast hcard.trans hsig
    _ = (rhoBound b : ℝ) * ∑ m ∈ S_valid, ((Nat.sqrt (K / m) / b + 1 : ℕ) : ℝ) := by
        push_cast; rw [mul_sum]
    _ ≤ (rhoBound b : ℝ) * ∑ m ∈ S_valid, (√(K : ℝ) / b * (1 / √(m : ℝ)) + 1) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (Nat.cast_nonneg _)
    _ = (rhoBound b : ℝ) * (S_valid.card : ℝ) +
        (rhoBound b : ℝ) * (∑ d ∈ S_valid, (1 / √(d : ℝ))) * (√(K : ℝ) / b) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]; ring

theorem card_exSetPred_le_of_walkQR (P : ℕ → Prop) [DecidablePred P]
    {Nhi K10 B tStop minExtra D N b Y : ℕ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ Nhi)
    (hY : 1 ≤ Y)
    (hM_le_D : N * N + 1 ≤ D * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ K10 * (Y + 1))
    (extra small : List (ℕ × ℕ)) (hminE : 3 ≤ minExtra)
    (hpw : (small.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·))
    (hsm_mem : ∀ e ∈ small, e.1.Prime ∧ 3 ≤ e.1 ∧ e.1 < minExtra ∧ e.2 = qrMask D e.1)
    (hextra_mem : ∀ e ∈ extra, e.1.Prime ∧ minExtra ≤ e.1 ∧ e.2 = qrMask D e.1)
    (hextra_cov : ∀ p, p.Prime → minExtra ≤ p → ∀ q ∈ extra.map Prod.fst, p ≤ q → p ∈ extra.map Prod.fst)
    (hextra_pow : ∀ p, p.Prime → minExtra ≤ p → p ^ (tStop + 1) ≤ Nhi → p ∈ extra.map Prod.fst)
    (m prod_b mult : ℕ)
    (hsm_cov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b ∨ p ∈ small.map Prod.fst)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b)
    (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < minExtra ∧ p ∉ small.map Prod.fst)
    (hrho : rhoBound b ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ small.map Prod.fst ∨ minExtra ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hm_pred : ∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D →
      a * b + 1 = p * p * d → m.testBit d = true)
    (hwalk : walkQR Nhi (Nhi + 1) (K10 * K10) B tStop minExtra extra small m prod_b mult = true) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  classical
  set K := N * b + 1 with hK
  set M := K / ((Y + 1) * (Y + 1)) with hM
  have hM_D : M ≤ D := by
    rw [hM]
    apply Nat.div_le_of_le_mul
    have hKN : K ≤ N * N + 1 := by rw [hK]; nlinarith
    calc K ≤ N * N + 1 := hKN
      _ ≤ D * ((Y + 1) * (Y + 1)) := hM_le_D
      _ = ((Y + 1) * (Y + 1)) * D := mul_comm _ _
  let Q : ℕ → Prop := fun d => ∃ a ∈ Icc 1 N, P a ∧ ∃ p, Y + 1 ≤ p ∧ p.Prime ∧ a * b + 1 = p * p * d
  let _instQ : DecidablePred Q := Classical.decPred Q
  set S_valid := (Icc 1 M).filter Q
  have hS_sub : S_valid ⊆ Icc 1 M := filter_subset _ _
  have hS_cov : ∀ a ∈ exSetPred P N b Y, ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, a * b + 1 = p * p * d → d ∈ S_valid := by
    intro a ha p hp hp_pr d hd
    simp only [exSetPred, mem_filter] at ha
    have haI := mem_Icc.mp ha.1
    have hd1 : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with rfl | h0; simp at hd; exact h0
    have hdM : d ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le (by positivity)]
      calc d * ((Y + 1) * (Y + 1)) ≤ d * (p * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)
        _ = a * b + 1 := by rw [hd]; ring
        _ ≤ K := by rw [hK]; nlinarith
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hdM⟩, a, ha.1, ha.2.1, p, hp, hp_pr, hd⟩
  have hS_qr : ∀ d ∈ S_valid, ∀ q, q.Prime → q ∣ b → q ≠ 2 → (qrMask D q).testBit d = true := by
    intro d hd q hq hqb _
    simp only [S_valid, Q, mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, hdM⟩, a, _, _, p, _, _, hab⟩ := hd
    apply testBit_qrMask (by omega) hq (le_trans hdM hM_D)
    have hq_gt1 : 1 < q := hq.one_lt
    have : (p * p * d) % q = (a * b + 1) % q := by rw [← hab]
    rw [this, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqb a), zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hq_gt1]
  have hm_cov : ∀ d ∈ S_valid, m.testBit d = true := by
    intro d hd
    simp only [S_valid, Q, mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, hdM⟩, a, haI, hPa, p, hp, hp_pr, hab⟩ := hd
    exact hm_pred a (mem_Icc.mpr haI) hPa p hp hp_pr d hd1 (le_trans hdM hM_D) hab
  set fac : ℝ := √(K : ℝ) / b
  have hfac0 : 0 ≤ fac := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ) := by
    clear hm_lt hm0 hm_pred hm_cov hwalk
    have hsq : fac ^ 2 = (K : ℝ) / ((b : ℝ) * b) := by
      dsimp [fac]; rw [div_pow, Real.sq_sqrt hK_nn, sq]
    rw [hsq]
    have hmul : (K : ℝ) / ((b : ℝ) * b) * b = (K : ℝ) / b := by field_simp
    rw [hmul, div_le_iff₀ hb_pos]
    have h1 : (N * b + 1 : ℝ) ≤ ((Nhi : ℝ) + 1) * b := by
      have hN_le : (N : ℝ) ≤ Nhi := by exact_mod_cast hNNhi
      have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      nlinarith
    have hKeq : (K : ℝ) = N * b + 1 := by rw [hK]; push_cast; ring
    push_cast; linarith
  have hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ) := by
    clear hm_lt hm0 hm_pred hm_cov hwalk
    have hsq : fac ^ 2 = (K : ℝ) / ((b : ℝ) * b) := by
      dsimp [fac]; rw [div_pow, Real.sq_sqrt hK_nn, sq]
    have hMR : (M : ℝ) ≤ (K : ℝ) / (((Y : ℝ) + 1) ^ 2) := by
      rw [hM]
      have h1 : ((K / ((Y + 1) * (Y + 1)) : ℕ) : ℝ) ≤ (K : ℝ) / (((Y + 1) * (Y + 1) : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h1; rw [sq]; exact h1
    have hKb : (K : ℝ) / b ≤ (N : ℝ) + 1 := by
      rw [div_le_iff₀ hb_pos]
      have hKeq : (K : ℝ) = N * b + 1 := by rw [hK]; push_cast; ring
      have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      nlinarith
    have hK10R : (10 : ℝ) * ((N : ℝ) + 1) ≤ (K10 : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hK10
    have hYpos : (0 : ℝ) < (Y : ℝ) + 1 := by
      have : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y; linarith
    have hstep1 : fac ^ 2 * (100 * (M : ℝ)) ≤ (10 * ((K : ℝ) / b) / ((Y : ℝ) + 1)) ^ 2 := by
      rw [hsq]
      calc (K : ℝ) / ((b : ℝ) * b) * (100 * (M : ℝ))
          ≤ (K : ℝ) / ((b : ℝ) * b) * (100 * ((K : ℝ) / ((Y : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMR (by norm_num))
              (div_nonneg hK_nn (mul_nonneg hb_pos.le hb_pos.le))
        _ = (10 * ((K : ℝ) / b) / ((Y : ℝ) + 1)) ^ 2 := by field_simp; ring
    have hstep2 : 10 * ((K : ℝ) / b) / ((Y : ℝ) + 1) ≤ (K10 : ℝ) := by
      rw [div_le_iff₀ hYpos]; linarith
    have hstep3 : (10 * ((K : ℝ) / b) / ((Y : ℝ) + 1)) ^ 2 ≤ (K10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (div_nonneg hK_nn hb_pos.le)) hYpos.le) hstep2 2
    push_cast; nlinarith
  have hextra_pw : (extra.map Prod.fst).Pairwise (· < ·) :=
    hpw.sublist (List.sublist_append_right _ _)
  have hstep_sum := card_exSetPred_le_sum P N b Y hb1 hY S_valid hS_sub hS_cov
  have hstep_walk := walkQR_sound hNhi_lt hD hM_D hb1 (le_trans hbN hNNhi) hfac0 hfac1 hfac2
    S_valid hS_sub hS_qr extra hminE hextra_pw hextra_mem hextra_cov hextra_pow
    small m prod_b mult hpw hsm_mem hsm_cov hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hwalk
  exact le_trans hstep_sum hstep_walk

private lemma land_lt_two_pow_right {x y n : ℕ} (hy : y < 2 ^ n) : (x &&& y) < 2 ^ n := by
  rw [Nat.and_comm]; exact land_lt_two_pow_left hy

lemma mOdd_lt {D : ℕ} (hD : D ≤ 12287) : mOdd D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma m1mod4_lt {D : ℕ} (hD : D ≤ 12287) : m1mod4 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma m1mod8_lt {D : ℕ} (hD : D ≤ 12287) : m1mod8 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma mNot0m4_lt {D : ℕ} (hD : D ≤ 12287) : mNot0m4 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma m2m4_lt {D : ℕ} (hD : D ≤ 12287) : m2m4 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma mMod5_23_lt {D : ℕ} (hD : D ≤ 12287) : mMod5_23 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma mOddMod5_23_lt {D : ℕ} (hD : D ≤ 12287) : mOddMod5_23 D < 2 ^ 12288 := land_lt_two_pow_left (mOdd_lt hD)

lemma mOdd_zero (D : ℕ) : (mOdd D).testBit 0 = false := by
  unfold mOdd; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma m1mod4_zero (D : ℕ) : (m1mod4 D).testBit 0 = false := by
  unfold m1mod4; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma m1mod8_zero (D : ℕ) : (m1mod8 D).testBit 0 = false := by
  unfold m1mod8; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma mNot0m4_zero (D : ℕ) : (mNot0m4 D).testBit 0 = false := by
  unfold mNot0m4; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma m2m4_zero (D : ℕ) : (m2m4 D).testBit 0 = false := by
  unfold m2m4; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma mMod5_23_zero (D : ℕ) : (mMod5_23 D).testBit 0 = false := by
  unfold mMod5_23; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma mOddMod5_23_zero (D : ℕ) : (mOddMod5_23 D).testBit 0 = false := by
  unfold mOddMod5_23; rw [Nat.testBit_land, mOdd_zero, Bool.false_and]

lemma testBit_mOdd {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D) (h : d % 2 = 1) :
    (mOdd D).testBit d = true := by
  unfold mOdd
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 2 2 (by decide) (by decide) (by omega) d (by omega), h]; rfl

lemma testBit_m1mod4 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D) (h : d % 4 = 1) :
    (m1mod4 D).testBit d = true := by
  unfold m1mod4
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 2 4 (by decide) (by decide) (by omega) d (by omega), h]; rfl

lemma testBit_m1mod8 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D) (h : d % 8 = 1) :
    (m1mod8 D).testBit d = true := by
  unfold m1mod8
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 2 8 (by decide) (by decide) (by omega) d (by omega), h]; rfl

lemma testBit_mNot0m4 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D) (h : d % 4 ≠ 0) :
    (mNot0m4 D).testBit d = true := by
  unfold mNot0m4
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 14 4 (by decide) (by decide) (by omega) d (by omega)]
  have : d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases this with h' | h' | h' <;> rw [h'] <;> decide

lemma testBit_m2m4 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D) (h : d % 4 = 2) :
    (m2m4 D).testBit d = true := by
  unfold m2m4
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 4 4 (by decide) (by decide) (by omega) d (by omega), h]; rfl

lemma testBit_mMod5_23 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (h : d % 5 = 2 ∨ d % 5 = 3) : (mMod5_23 D).testBit d = true := by
  unfold mMod5_23
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 12 5 (by decide) (by decide) (by omega) d (by omega)]
  rcases h with h' | h' <;> rw [h'] <;> decide


def mMod5_14 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 18 5 &&& rangeMask D
def mMod5_0 (D : ℕ) : ℕ := repeatMaskTo (D + 1) 14 1 5 &&& rangeMask D

lemma mMod5_14_lt {D : ℕ} (hD : D ≤ 12287) : mMod5_14 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma mMod5_0_lt {D : ℕ} (hD : D ≤ 12287) : mMod5_0 D < 2 ^ 12288 := land_lt_two_pow_right (rangeMask_lt hD)
lemma mMod5_14_zero (D : ℕ) : (mMod5_14 D).testBit 0 = false := by
  unfold mMod5_14; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]
lemma mMod5_0_zero (D : ℕ) : (mMod5_0 D).testBit 0 = false := by
  unfold mMod5_0; rw [Nat.testBit_land, testBit_rangeMask_zero, Bool.and_false]

lemma testBit_mMod5_14 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (h : d % 5 = 1 ∨ d % 5 = 4) : (mMod5_14 D).testBit d = true := by
  unfold mMod5_14
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 18 5 (by decide) (by decide) (by omega) d (by omega)]
  rcases h with h' | h' <;> rw [h'] <;> decide

lemma testBit_mMod5_0 {D d : ℕ} (hD : D ≤ 12287) (hd1 : 1 ≤ d) (hdD : d ≤ D)
    (h : d % 5 = 0) : (mMod5_0 D).testBit d = true := by
  unfold mMod5_0
  rw [Nat.testBit_land, testBit_rangeMask hd1 hdD, Bool.and_true,
    repeatMaskTo_spec (D + 1) 14 1 5 (by decide) (by decide) (by omega) d (by omega), h]; decide

theorem card_exSetPred_le_of_walkQRFlat (P : ℕ → Prop) [DecidablePred P]
    {Nhi K10 B tsMin minExtra D N b Y : ℕ}
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ Nhi)
    (htsMin : tsMin = 1 ∨ tsMin = 2) (hY : 1 ≤ Y)
    (hM_le_D : N * N + 1 ≤ D * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ K10 * (Y + 1))
    (extra small : List (ℕ × ℕ)) (hminE : 3 ≤ minExtra)
    (hpw : (small.map Prod.fst ++ extra.map Prod.fst).Pairwise (· < ·))
    (hsm_mem : ∀ e ∈ small, e.1.Prime ∧ 3 ≤ e.1 ∧ e.1 < minExtra ∧ e.2 = qrMask D e.1)
    (hextra_mem : ∀ e ∈ extra, e.1.Prime ∧ minExtra ≤ e.1 ∧ e.2 = qrMask D e.1)
    (hextra_cov : ∀ p, p.Prime → minExtra ≤ p → ∀ q ∈ extra.map Prod.fst, p ≤ q → p ∈ extra.map Prod.fst)
    (hextra_pow : ∀ p, p.Prime → minExtra ≤ p → p ^ (tsMin + 1) ≤ Nhi → p ∈ extra.map Prod.fst)
    (m prod_b mult : ℕ)
    (hsm_cov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∣ prod_b ∨ p ∈ small.map Prod.fst)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b)
    (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < minExtra ∧ p ∉ small.map Prod.fst)
    (hrho : rhoBound b ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ small.map Prod.fst ∨ minExtra ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hm_pred : ∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D →
      a * b + 1 = p * p * d → m.testBit d = true)
    (hwalk : walkQRFlat Nhi (Nhi + 1) (K10 * K10) B tsMin minExtra extra small m prod_b mult = true) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  classical
  set K := N * b + 1 with hK
  set M := K / ((Y + 1) * (Y + 1)) with hM
  have hM_D : M ≤ D := by
    rw [hM]; apply Nat.div_le_of_le_mul
    calc K ≤ N * N + 1 := by rw [hK]; nlinarith
      _ ≤ D * ((Y + 1) * (Y + 1)) := hM_le_D
      _ = ((Y + 1) * (Y + 1)) * D := mul_comm _ _
  let Q : ℕ → Prop := fun d => ∃ a ∈ Icc 1 N, P a ∧ ∃ p, Y + 1 ≤ p ∧ p.Prime ∧ a * b + 1 = p * p * d
  let _instQ : DecidablePred Q := Classical.decPred Q
  set S_valid := (Icc 1 M).filter Q
  have hS_sub : S_valid ⊆ Icc 1 M := filter_subset _ _
  have hS_cov : ∀ a ∈ exSetPred P N b Y, ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, a * b + 1 = p * p * d → d ∈ S_valid := by
    intro a ha p hp hp_pr d hd
    simp only [exSetPred, mem_filter] at ha
    have haI := mem_Icc.mp ha.1
    have hd1 : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with rfl | h0; simp at hd; exact h0
    have hdM : d ≤ M := by
      rw [hM, Nat.le_div_iff_mul_le (by positivity)]
      calc d * ((Y + 1) * (Y + 1)) ≤ d * (p * p) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hp hp)
        _ = a * b + 1 := by rw [hd]; ring
        _ ≤ K := by rw [hK]; nlinarith
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, hdM⟩, a, ha.1, ha.2.1, p, hp, hp_pr, hd⟩
  have hS_qr : ∀ d ∈ S_valid, ∀ q, q.Prime → q ∣ b → q ≠ 2 → (qrMask D q).testBit d = true := by
    intro d hd q hq hqb _
    simp only [S_valid, Q, mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, hdM⟩, a, _, _, p, _, _, hab⟩ := hd
    apply testBit_qrMask (by omega) hq (le_trans hdM hM_D)
    have : (p * p * d) % q = (a * b + 1) % q := by rw [← hab]
    rw [this, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hqb a), zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hq.one_lt]
  have hm_cov : ∀ d ∈ S_valid, m.testBit d = true := by
    intro d hd; simp only [S_valid, Q, mem_filter, mem_Icc] at hd
    obtain ⟨⟨hd1, hdM⟩, a, haI, hPa, p, hp, hp_pr, hab⟩ := hd
    exact hm_pred a (mem_Icc.mpr haI) hPa p hp hp_pr d hd1 (le_trans hdM hM_D) hab
  set fac : ℝ := √(K : ℝ) / b
  have hfac0 : 0 ≤ fac := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb1
  have hK_nn : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hfac1 : fac ^ 2 * (b : ℝ) ≤ (Nhi + 1 : ℕ) := by
    clear hm_lt hm0 hm_pred hm_cov hwalk
    have hsq : fac ^ 2 = (K : ℝ) / ((b : ℝ) * b) := by dsimp [fac]; rw [div_pow, Real.sq_sqrt hK_nn, sq]
    rw [hsq, show (K : ℝ) / ((b : ℝ) * b) * b = (K : ℝ) / b by field_simp, div_le_iff₀ hb_pos]
    have hN_le : (N : ℝ) ≤ Nhi := by exact_mod_cast hNNhi
    have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have hKeq : (K : ℝ) = N * b + 1 := by rw [hK]; push_cast; ring
    push_cast; nlinarith
  have hfac2 : fac ^ 2 * (100 * M : ℕ) ≤ (K10 * K10 : ℕ) := by
    clear hm_lt hm0 hm_pred hm_cov hwalk
    have hsq : fac ^ 2 = (K : ℝ) / ((b : ℝ) * b) := by dsimp [fac]; rw [div_pow, Real.sq_sqrt hK_nn, sq]
    have hMR : (M : ℝ) ≤ (K : ℝ) / (((Y : ℝ) + 1) ^ 2) := by
      rw [hM]; have h1 : ((K / ((Y + 1) * (Y + 1)) : ℕ) : ℝ) ≤ (K : ℝ) / (((Y + 1) * (Y + 1) : ℕ) : ℝ) := Nat.cast_div_le
      push_cast at h1; rw [sq]; exact h1
    have hKb : (K : ℝ) / b ≤ (N : ℝ) + 1 := by
      rw [div_le_iff₀ hb_pos]
      have hKeq : (K : ℝ) = N * b + 1 := by rw [hK]; push_cast; ring
      have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb1
      nlinarith
    have hK10R : (10 : ℝ) * ((N : ℝ) + 1) ≤ (K10 : ℝ) * ((Y : ℝ) + 1) := by exact_mod_cast hK10
    have hYpos : (0 : ℝ) < (Y : ℝ) + 1 := by have : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y; linarith
    have hstep1 : fac ^ 2 * (100 * (M : ℝ)) ≤ (10 * ((K : ℝ) / b) / ((Y : ℝ) + 1)) ^ 2 := by
      rw [hsq]
      calc (K : ℝ) / ((b : ℝ) * b) * (100 * (M : ℝ))
          ≤ (K : ℝ) / ((b : ℝ) * b) * (100 * ((K : ℝ) / ((Y : ℝ) + 1) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMR (by norm_num))
              (div_nonneg hK_nn (mul_nonneg hb_pos.le hb_pos.le))
        _ = (10 * ((K : ℝ) / b) / ((Y : ℝ) + 1)) ^ 2 := by field_simp; ring
    have hstep2 : 10 * ((K : ℝ) / b) / ((Y : ℝ) + 1) ≤ (K10 : ℝ) := by rw [div_le_iff₀ hYpos]; linarith
    have hstep3 : (10 * ((K : ℝ) / b) / ((Y : ℝ) + 1)) ^ 2 ≤ (K10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (mul_nonneg (by norm_num) (div_nonneg hK_nn hb_pos.le)) hYpos.le) hstep2 2
    push_cast; nlinarith
  have hextra_pw : (extra.map Prod.fst).Pairwise (· < ·) := hpw.sublist (List.sublist_append_right _ _)
  exact le_trans (card_exSetPred_le_sum P N b Y hb1 hY S_valid hS_sub hS_cov)
    (walkQRFlat_sound hNhi_lt hD hM_D hb1 (le_trans hbN hNNhi) htsMin hfac0 hfac1 hfac2
      S_valid hS_sub hS_qr extra hminE hextra_pw hextra_mem hextra_cov hextra_pow
      small m prod_b mult hpw hsm_mem hsm_cov hpb1 hpb_dvd hpb_lt hrho hm_lt hm0 hm_cov hwalk)

lemma mod5_of_sq_mul {a b p d : ℕ} (hp : 6 ≤ p) (hp_pr : p.Prime) (heq : a * b + 1 = p * p * d) :
    (((a * b + 1) % 5 = 1 ∨ (a * b + 1) % 5 = 4) → d % 5 = 1 ∨ d % 5 = 4) ∧
    (((a * b + 1) % 5 = 2 ∨ (a * b + 1) % 5 = 3) → d % 5 = 2 ∨ d % 5 = 3) ∧
    ((a * b + 1) % 5 = 0 → d % 5 = 0) := by
  have hp5 : p * p % 5 = 1 ∨ p * p % 5 = 4 := by
    have hnd : p % 5 ≠ 0 := by
      intro hz; have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases hp_pr.eq_one_or_self_of_dvd 5 h5p with h1 | h5 <;> omega
    have : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rw [Nat.mul_mod]; rcases this with h | h | h | h <;> rw [h] <;> decide
  have h5 : (a * b + 1) % 5 = ((p * p % 5) * (d % 5)) % 5 := by rw [heq, Nat.mul_mod]
  have hdlt : d % 5 < 5 := Nat.mod_lt d (by decide)
  refine ⟨?_, ?_, ?_⟩
  · intro h; rcases hp5 with h1 | h4
    · rw [h1] at h5; omega
    · rw [h4] at h5; omega
  · intro h; rcases hp5 with h1 | h4
    · rw [h1] at h5; omega
    · rw [h4] at h5; omega
  · intro h; rcases hp5 with h1 | h4
    · rw [h1] at h5; omega
    · rw [h4] at h5; omega
lemma mod_of_sq_mul {a b p d : ℕ} (hp : 6 ≤ p) (hp_pr : p.Prime) (heq : a * b + 1 = p * p * d) :
    (2 ∣ b → d % 2 = 1) ∧
    (4 ∣ b → d % 4 = 1) ∧
    (8 ∣ b → d % 8 = 1) ∧
    ((a * b + 1) % 4 ≠ 0 → d % 4 ≠ 0) ∧
    ((a * b + 1) % 4 = 2 → d % 4 = 2) ∧
    ((a * b + 1) % 5 = 2 → d % 5 = 2 ∨ d % 5 = 3) := by
  have hp_odd : p % 2 = 1 := by
    rcases hp_pr.eq_two_or_odd with rfl | h; omega; exact h
  have hp8 : p * p % 8 = 1 := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rw [Nat.mul_mod]; rcases this with h | h | h | h <;> rw [h]
  have hp4 : p * p % 4 = 1 := by
    have := congrArg (· % 4) hp8
    rw [Nat.mod_mod_of_dvd _ (by decide)] at this; exact this
  have hp2 : p * p % 2 = 1 := by
    have := congrArg (· % 2) hp8
    rw [Nat.mod_mod_of_dvd _ (by decide)] at this; exact this
  have hp5 : p * p % 5 = 1 ∨ p * p % 5 = 4 := by
    have hnd : p % 5 ≠ 0 := by
      intro hz
      have h5p : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
      rcases hp_pr.eq_one_or_self_of_dvd 5 h5p with h1 | h5 <;> omega
    have : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by omega
    rw [Nat.mul_mod]; rcases this with h | h | h | h <;> rw [h] <;> decide
  have hmod8 : (a * b + 1) % 8 = d % 8 := by rw [heq, Nat.mul_mod, hp8, one_mul, Nat.mod_mod]
  have hmod4 : (a * b + 1) % 4 = d % 4 := by rw [heq, Nat.mul_mod, hp4, one_mul, Nat.mod_mod]
  have hmod2 : (a * b + 1) % 2 = d % 2 := by rw [heq, Nat.mul_mod, hp2, one_mul, Nat.mod_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, rfl⟩; rw [← hmod2, show a * (2 * k) + 1 = 2 * (a * k) + 1 by ring]; omega
  · rintro ⟨k, rfl⟩; rw [← hmod4, show a * (4 * k) + 1 = 4 * (a * k) + 1 by ring]; omega
  · rintro ⟨k, rfl⟩; rw [← hmod8, show a * (8 * k) + 1 = 8 * (a * k) + 1 by ring]; omega
  · intro h; omega
  · intro h; omega
  · intro h
    have h5 : (a * b + 1) % 5 = ((p * p % 5) * (d % 5)) % 5 := by rw [heq, Nat.mul_mod]
    rw [h] at h5
    have : d % 5 < 5 := Nat.mod_lt d (by decide)
    rcases hp5 with h1 | h4
    · rw [h1] at h5; omega
    · rw [h4] at h5; omega

def extraPrimes31 : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347]
def extraPrimes17 : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139]
def smallRawAll31 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29]
def smallRawAll31No3 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29]
def smallRawNo531 : List ℕ := [3, 7, 11, 13, 17, 19, 23, 29]
def smallRawAll17 : List ℕ := [3, 5, 7, 11, 13]
def smallRawNo517 : List ℕ := [3, 7, 11, 13]

lemma extra31_pw1 : (smallRawAll31 ++ extraPrimes31).Pairwise (· < ·) := by decide +kernel
lemma extra31_pw2 : (smallRawAll31No3 ++ extraPrimes31).Pairwise (· < ·) := by decide +kernel
lemma extra31_pw3 : (smallRawNo531 ++ extraPrimes31).Pairwise (· < ·) := by decide +kernel
lemma extra31_mem1 : ∀ p ∈ smallRawAll31, p.Prime ∧ 3 ≤ p ∧ p < 31 := by decide +kernel
lemma extra31_mem2 : ∀ p ∈ smallRawAll31No3, p.Prime ∧ 3 ≤ p ∧ p < 31 := by decide +kernel
lemma extra31_mem3 : ∀ p ∈ smallRawNo531, p.Prime ∧ 3 ≤ p ∧ p < 31 := by decide +kernel
lemma extra31_memE : ∀ p ∈ extraPrimes31, p.Prime ∧ 31 ≤ p ∧ p ≤ 347 := by decide +kernel
lemma extra31_covE : ∀ p < 348, p.Prime → 31 ≤ p → p ∈ extraPrimes31 := by decide +kernel
lemma extra31_cov1 : ∀ p < 31, p.Prime → p ≠ 2 → p ∈ smallRawAll31 := by decide +kernel
lemma extra31_sub2 : ∀ p ∈ smallRawAll31, p ≠ 3 → p ∈ smallRawAll31No3 := by decide +kernel
lemma extra31_sub3 : ∀ p ∈ smallRawAll31, p ≠ 5 → p ∈ smallRawNo531 := by decide +kernel
lemma extra31_cov2 : ∀ p < 31, p.Prime → p ≠ 2 → p ≠ 3 → p ∈ smallRawAll31No3 :=
  fun p hp hpr h2 h3 => extra31_sub2 p (extra31_cov1 p hp hpr h2) h3
lemma extra31_cov3 : ∀ p < 31, p.Prime → p ≠ 2 → p ≠ 5 → p ∈ smallRawNo531 :=
  fun p hp hpr h2 h5 => extra31_sub3 p (extra31_cov1 p hp hpr h2) h5

lemma extra17_pw1 : (smallRawAll17 ++ extraPrimes17).Pairwise (· < ·) := by decide +kernel
lemma extra17_pw2 : (smallRawNo517 ++ extraPrimes17).Pairwise (· < ·) := by decide +kernel
lemma extra17_mem1 : ∀ p ∈ smallRawAll17, p.Prime ∧ 3 ≤ p ∧ p < 17 := by decide +kernel
lemma extra17_mem2 : ∀ p ∈ smallRawNo517, p.Prime ∧ 3 ≤ p ∧ p < 17 := by decide +kernel
lemma extra17_memE : ∀ p ∈ extraPrimes17, p.Prime ∧ 17 ≤ p ∧ p ≤ 139 := by decide +kernel
lemma extra17_covE : ∀ p < 140, p.Prime → 17 ≤ p → p ∈ extraPrimes17 := by decide +kernel
lemma extra17_cov1 : ∀ p < 17, p.Prime → p ≠ 2 → p ∈ smallRawAll17 := by decide +kernel
lemma extra17_sub2 : ∀ p ∈ smallRawAll17, p ≠ 5 → p ∈ smallRawNo517 := by decide +kernel
lemma extra17_cov2 : ∀ p < 17, p.Prime → p ≠ 2 → p ≠ 5 → p ∈ smallRawNo517 :=
  fun p hp hpr h2 h5 => extra17_sub2 p (extra17_cov1 p hp hpr h2) h5

lemma pow3_le_34M {p : ℕ} (h : p ^ 3 ≤ 34000000) : p ≤ 347 := by
  by_contra hgt; push Not at hgt
  have : 348 ^ 3 ≤ p ^ 3 := Nat.pow_le_pow_left hgt 3
  norm_num at this; omega

lemma pow4_le_160M {p : ℕ} (h : p ^ 4 ≤ 160000000) : p ≤ 139 := by
  by_contra hgt; push Not at hgt
  have : 140 ^ 4 ≤ p ^ 4 := Nat.pow_le_pow_left hgt 4
  norm_num at this; omega

-- =========================================================================

private def td12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
private def isP1680 (n : ℕ) : Bool :=
  Nat.ble 2 n && td12.all (fun p => Nat.blt n (p * p) || !Nat.beq (n % p) 0)

private lemma td12_cov : ∀ q ≤ 40, q.Prime → q ∈ td12 := by decide +kernel
private lemma td12_pr : ∀ p ∈ td12, p.Prime := by decide +kernel

private lemma isP1680_iff {n : ℕ} (hn : n ≤ 1680) : isP1680 n = true ↔ n.Prime := by
  unfold isP1680
  rw [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true]
  constructor
  · rintro ⟨h2, hall⟩
    rw [Nat.prime_def_lt']
    refine ⟨h2, fun m hm hmlt hd => ?_⟩
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hqn : q ∣ n := dvd_trans hqm hd
    have hqq : q * q ≤ n ∨ (n / q) * (n / q) ≤ n := by
      have hprod : q * (n / q) = n := Nat.mul_div_cancel' hqn
      rcases le_total q (n / q) with h | h
      · left; calc q * q ≤ q * (n / q) := Nat.mul_le_mul_left q h
          _ = n := hprod
      · right; calc (n / q) * (n / q) ≤ q * (n / q) := Nat.mul_le_mul_right _ h
          _ = n := hprod
    obtain ⟨r, hr_pr, hr_dvd, hr_sq⟩ : ∃ r, r.Prime ∧ r ∣ n ∧ r * r ≤ n := by
      rcases hqq with h1 | h2'
      · exact ⟨q, hq, hqn, h1⟩
      · have hnq_gt1 : 1 < n / q := by
          have : q * (n / q) = n := Nat.mul_div_cancel' hqn
          have : q < n := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hqm) hmlt
          nlinarith
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : n / q ≠ 1)
        exact ⟨r, hr, dvd_trans hrd (Nat.div_dvd_of_dvd hqn),
          le_trans (Nat.mul_le_mul (Nat.le_of_dvd (by omega) hrd) (Nat.le_of_dvd (by omega) hrd)) h2'⟩
    have hr40 : r ≤ 40 := by nlinarith
    have hmem := hall r (td12_cov r hr40 hr_pr)
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hmem
    rcases hmem with hlt | hne
    · omega
    · have h0 : n % r = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
      rw [h0] at hne; exact Bool.noConfusion hne
  · intro hpr
    refine ⟨hpr.two_le, fun p hp => ?_⟩
    simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true']
    by_cases hlt : n < p * p
    · exact Or.inl hlt
    · right
      apply Bool.eq_false_iff.mpr; intro hmod
      have hd : p ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      have hp_pr := td12_pr p hp
      rcases hpr.eq_one_or_self_of_dvd p hd with h1 | heq
      · exact hp_pr.ne_one h1
      · subst heq; have := hp_pr.two_le; nlinarith

def exPrimesA : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123]
def exPrimesB : List ℕ := [31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567]

private lemma exA_pw_all : (smallRawAll31 ++ exPrimesA).Pairwise (· < ·) := by decide +kernel
private lemma exA_pw_no5 : (smallRawNo531 ++ exPrimesA).Pairwise (· < ·) := by decide +kernel
private lemma exB_pw_all : (smallRawAll31 ++ exPrimesB).Pairwise (· < ·) := by decide +kernel
private lemma exB_pw_no5 : (smallRawNo531 ++ exPrimesB).Pairwise (· < ·) := by decide +kernel

private lemma exA_ok_bool : exPrimesA.all (fun p => isP1680 p && Nat.ble 31 p && Nat.ble p 1123) = true := by decide +kernel
private lemma exB_ok_bool : exPrimesB.all (fun p => isP1680 p && Nat.ble 31 p && Nat.ble p 1567) = true := by decide +kernel
private lemma exA_cov_bool : (List.range 1124).all (fun p => !isP1680 p || Nat.blt p 31 || exPrimesA.elem p) = true := by decide +kernel
private lemma exB_cov_bool : (List.range 1568).all (fun p => !isP1680 p || Nat.blt p 31 || exPrimesB.elem p) = true := by decide +kernel

private lemma exA_memE : ∀ p ∈ exPrimesA, p.Prime ∧ 31 ≤ p ∧ p ≤ 1123 := by
  intro p hp
  have h := List.all_eq_true.mp exA_ok_bool p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨(isP1680_iff (by omega)).mp h.1.1, h.1.2, h.2⟩

private lemma exB_memE : ∀ p ∈ exPrimesB, p.Prime ∧ 31 ≤ p ∧ p ≤ 1567 := by
  intro p hp
  have h := List.all_eq_true.mp exB_ok_bool p hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  exact ⟨(isP1680_iff (by omega)).mp h.1.1, h.1.2, h.2⟩

private lemma exA_covE : ∀ p < 1124, p.Prime → 31 ≤ p → p ∈ exPrimesA := by
  intro p hlt hpr h31
  have h := List.all_eq_true.mp exA_cov_bool p (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  have hpT : isP1680 p = true := (isP1680_iff (by omega)).mpr hpr
  rcases h with (h1 | h2) | h3
  · rw [hpT] at h1; contradiction
  · omega
  · exact h3

private lemma exB_covE : ∀ p < 1568, p.Prime → 31 ≤ p → p ∈ exPrimesB := by
  intro p hlt hpr h31
  have h := List.all_eq_true.mp exB_cov_bool p (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, List.elem_eq_mem, decide_eq_true_eq] at h
  have hpT : isP1680 p = true := (isP1680_iff (by omega)).mpr hpr
  rcases h with (h1 | h2) | h3
  · rw [hpT] at h1; contradiction
  · omega
  · exact h3

private lemma pow2_le_1250k {p : ℕ} (h : p ^ 2 ≤ 1250000) : p ≤ 1123 := by
  by_contra hgt; push Not at hgt; have : 1124 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hgt 2; norm_num at this; omega
private lemma pow2_le_2450k {p : ℕ} (h : p ^ 2 ≤ 2450000) : p ≤ 1567 := by
  by_contra hgt; push Not at hgt; have : 1568 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hgt 2; norm_num at this; omega
-- =========================================================================
-- Part 1D: 6-bucket configurations & 6 unified QR tail bounds (986747 .. 160M)
-- =========================================================================

def extraA1 : List (ℕ × ℕ) := exPrimesA.map (fun q => (q, qrMask 1080 q))
def smAllA1 : List (ℕ × ℕ) := smallRawAll31.map (fun q => (q, qrMask 1080 q))
def smNo5A1 : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 1080 q))
def extraA2 : List (ℕ × ℕ) := exPrimesA.map (fun q => (q, qrMask 2900 q))
def smNo5A2 : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 2900 q))

def extraB1 : List (ℕ × ℕ) := exPrimesB.map (fun q => (q, qrMask 1750 q))
def smAllB1 : List (ℕ × ℕ) := smallRawAll31.map (fun q => (q, qrMask 1750 q))
def smNo5B1 : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 1750 q))
def extraB2 : List (ℕ × ℕ) := exPrimesB.map (fun q => (q, qrMask 4200 q))
def smNo5B2 : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 4200 q))

def extraC  : List (ℕ × ℕ) := extraPrimes31.map (fun q => (q, qrMask 2500 q))
def smAllC  : List (ℕ × ℕ) := smallRawAll31.map (fun q => (q, qrMask 2500 q))
def smNo5C  : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 2500 q))

def smallAll5500 : List (ℕ × ℕ) := smallRawAll31.map (fun q => (q, qrMask 5500 q))
def smallNo55500 : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 5500 q))
def extra5500 : List (ℕ × ℕ) := extraPrimes31.map (fun q => (q, qrMask 5500 q))

def smallAll8010 : List (ℕ × ℕ) := smallRawAll31.map (fun q => (q, qrMask 8010 q))
def smallAll8010No3 : List (ℕ × ℕ) := smallRawAll31No3.map (fun q => (q, qrMask 8010 q))
def smallNo58010 : List (ℕ × ℕ) := smallRawNo531.map (fun q => (q, qrMask 8010 q))
def extra8010 : List (ℕ × ℕ) := extraPrimes31.map (fun q => (q, qrMask 8010 q))

def smallAll9320 : List (ℕ × ℕ) := smallRawAll17.map (fun q => (q, qrMask 9320 q))
def smallNo59320 : List (ℕ × ℕ) := smallRawNo517.map (fun q => (q, qrMask 9320 q))
def extra9320 : List (ℕ × ℕ) := extraPrimes17.map (fun q => (q, qrMask 9320 q))

def bktNhi   : ℕ → ℕ | 0 => 1250000 | 1 => 2450000 | 2 => 3650000 | 3 => 10000000 | 4 => 34000000 | _ + 5 => 160000000
def bktD     : ℕ → ℕ | 0 => 1080    | 1 => 1750    | 2 => 2500    | 3 => 5500     | 4 => 8010     | _ + 5 => 9320
def bktK10   : ℕ → ℕ | 0 => 330     | 1 => 420     | 2 => 505     | 3 => 745      | 4 => 895      | _ + 5 => 965
def bktD2    : ℕ → ℕ | 0 => 2900    | 1 => 4200    | 2 => 2500    | 3 => 5500     | 4 => 8010     | _ + 5 => 9320
def bktK10_2 : ℕ → ℕ | 0 => 540     | 1 => 650     | 2 => 505     | 3 => 745      | 4 => 895      | _ + 5 => 965
def bktB_Ib   : ℕ → ℕ | 0 => 1083 | 1 => 1670 | 2 => 4222 | 3 => 9142  | 4 => 13331 | _ + 5 => 30644
def bktB_ev   : ℕ → ℕ | 0 => 1557 | 1 => 2373 | 2 => 5309 | 3 => 11483 | 4 => 16773 | _ + 5 => 49921
def bktB_odd  : ℕ → ℕ | 0 => 1835 | 1 => 2966 | 2 => 7915 | 3 => 17139 | 4 => 24968 | _ + 5 => 57454
def bktB_2m4  : ℕ → ℕ | 0 =>  630 | 1 =>  999 | 2 => 2639 | 3 =>  5713 | 4 =>  8337 | _ + 5 => 19152
def bktB_odd5 : ℕ → ℕ | 0 => 1533 | 1 => 2451 | 2 => 7915 | 3 => 17139 | 4 => 24968 | _ + 5 => 57454
def bktB_ev23 : ℕ → ℕ | 0 => 1312 | 1 => 1859 | 2 => 2127 | 3 =>  4571 | 4 =>  6720 | _ + 5 => 15323

structure BucketCerts : Prop where
  bA_Ib_0 : walkQRFlat 1250000 1250001 (330*330) 1083 1 31 extraA1 smNo5A1 (mMod5_23 1080) 1 1 = true
  bA_Ib_1 : walkQRFlat 1250000 1250001 (330*330) 1083 1 31 extraA1 smNo5A1 (mMod5_23 1080 &&& mOdd 1080) 2 1 = true
  bA_Ib_2 : walkQRFlat 1250000 1250001 (330*330) 1083 1 31 extraA1 smNo5A1 (mMod5_23 1080 &&& m1mod4 1080) 4 2 = true
  bA_Ib_3 : walkQRFlat 1250000 1250001 (330*330) 1083 1 31 extraA1 smNo5A1 (mMod5_23 1080 &&& m1mod8 1080) 8 4 = true
  bA_ev_1 : walkQRFlat 1250000 1250001 (330*330) 1557 1 31 extraA1 smAllA1 (mOdd 1080) 2 1 = true
  bA_ev_2 : walkQRFlat 1250000 1250001 (330*330) 1557 1 31 extraA1 smAllA1 (m1mod4 1080) 4 2 = true
  bA_ev_3 : walkQRFlat 1250000 1250001 (330*330) 1557 1 31 extraA1 smAllA1 (m1mod8 1080) 8 4 = true
  bA_odd  : walkQRFlat 1250000 1250001 (330*330) 1835 1 31 extraA1 smAllA1 (mNot0m4 1080) 1 1 = true
  bA_2m4  : walkQRFlat 1250000 1250001 (330*330)  630 1 31 extraA1 smAllA1 (m2m4 1080) 1 1 = true
  bA_o5_5 : walkQRFlat 1250000 1250001 (330*330) 1533 1 31 extraA1 smNo5A1 (mNot0m4 1080 &&& mMod5_14 1080) 5 2 = true
  bA_o5_14 : walkQRFlat 1250000 1250001 (330*330) 1533 1 31 extraA1 smNo5A1 (mNot0m4 1080 &&& mMod5_14 1080) 1 1 = true
  bA_o5_23 : walkQRFlat 1250000 1250001 (330*330) 1533 1 31 extraA1 smNo5A1 (mNot0m4 1080 &&& mMod5_23 1080) 1 1 = true
  bA_o5_0 : walkQRFlat 1250000 1250001 (330*330) 1533 1 31 extraA1 smNo5A1 (mNot0m4 1080 &&& mMod5_0 1080) 1 1 = true
  bA_ev23_1 : walkQRFlat 1250000 1250001 (540*540) 1312 1 31 extraA2 smNo5A2 (mOddMod5_23 2900) 2 1 = true
  bA_ev23_2 : walkQRFlat 1250000 1250001 (540*540) 1312 1 31 extraA2 smNo5A2 (mMod5_23 2900 &&& m1mod4 2900) 4 2 = true
  bA_ev23_3 : walkQRFlat 1250000 1250001 (540*540) 1312 1 31 extraA2 smNo5A2 (mMod5_23 2900 &&& m1mod8 2900) 8 4 = true
  bB_Ib_0 : walkQRFlat 2450000 2450001 (420*420) 1670 1 31 extraB1 smNo5B1 (mMod5_23 1750) 1 1 = true
  bB_Ib_1 : walkQRFlat 2450000 2450001 (420*420) 1670 1 31 extraB1 smNo5B1 (mMod5_23 1750 &&& mOdd 1750) 2 1 = true
  bB_Ib_2 : walkQRFlat 2450000 2450001 (420*420) 1670 1 31 extraB1 smNo5B1 (mMod5_23 1750 &&& m1mod4 1750) 4 2 = true
  bB_Ib_3 : walkQRFlat 2450000 2450001 (420*420) 1670 1 31 extraB1 smNo5B1 (mMod5_23 1750 &&& m1mod8 1750) 8 4 = true
  bB_ev_1 : walkQRFlat 2450000 2450001 (420*420) 2373 1 31 extraB1 smAllB1 (mOdd 1750) 2 1 = true
  bB_ev_2 : walkQRFlat 2450000 2450001 (420*420) 2373 1 31 extraB1 smAllB1 (m1mod4 1750) 4 2 = true
  bB_ev_3 : walkQRFlat 2450000 2450001 (420*420) 2373 1 31 extraB1 smAllB1 (m1mod8 1750) 8 4 = true
  bB_odd  : walkQRFlat 2450000 2450001 (420*420) 2966 1 31 extraB1 smAllB1 (mNot0m4 1750) 1 1 = true
  bB_2m4  : walkQRFlat 2450000 2450001 (420*420)  999 1 31 extraB1 smAllB1 (m2m4 1750) 1 1 = true
  bB_o5_5 : walkQRFlat 2450000 2450001 (420*420) 2451 1 31 extraB1 smNo5B1 (mNot0m4 1750 &&& mMod5_14 1750) 5 2 = true
  bB_o5_14 : walkQRFlat 2450000 2450001 (420*420) 2451 1 31 extraB1 smNo5B1 (mNot0m4 1750 &&& mMod5_14 1750) 1 1 = true
  bB_o5_23 : walkQRFlat 2450000 2450001 (420*420) 2451 1 31 extraB1 smNo5B1 (mNot0m4 1750 &&& mMod5_23 1750) 1 1 = true
  bB_o5_0 : walkQRFlat 2450000 2450001 (420*420) 2451 1 31 extraB1 smNo5B1 (mNot0m4 1750 &&& mMod5_0 1750) 1 1 = true
  bB_ev23_1 : walkQRFlat 2450000 2450001 (650*650) 1859 1 31 extraB2 smNo5B2 (mOddMod5_23 4200) 2 1 = true
  bB_ev23_2 : walkQRFlat 2450000 2450001 (650*650) 1859 1 31 extraB2 smNo5B2 (mMod5_23 4200 &&& m1mod4 4200) 4 2 = true
  bB_ev23_3 : walkQRFlat 2450000 2450001 (650*650) 1859 1 31 extraB2 smNo5B2 (mMod5_23 4200 &&& m1mod8 4200) 8 4 = true
  bC_Ib_0 : walkQRFlat 3650000 3650001 (505*505) 4222 2 31 extraC smNo5C (mMod5_23 2500) 1 1 = true
  bC_Ib_1 : walkQRFlat 3650000 3650001 (505*505) 4222 2 31 extraC smNo5C (mMod5_23 2500 &&& mOdd 2500) 2 1 = true
  bC_Ib_2 : walkQRFlat 3650000 3650001 (505*505) 4222 2 31 extraC smNo5C (mMod5_23 2500 &&& m1mod4 2500) 4 2 = true
  bC_Ib_3 : walkQRFlat 3650000 3650001 (505*505) 4222 2 31 extraC smNo5C (mMod5_23 2500 &&& m1mod8 2500) 8 4 = true
  bC_ev_1 : walkQRFlat 3650000 3650001 (505*505) 5309 2 31 extraC smAllC (mOdd 2500) 2 1 = true
  bC_ev_2 : walkQRFlat 3650000 3650001 (505*505) 5309 2 31 extraC smAllC (m1mod4 2500) 4 2 = true
  bC_ev_3 : walkQRFlat 3650000 3650001 (505*505) 5309 2 31 extraC smAllC (m1mod8 2500) 8 4 = true
  bC_odd  : walkQRFlat 3650000 3650001 (505*505) 7915 2 31 extraC smAllC (mNot0m4 2500) 1 1 = true
  bC_2m4  : walkQRFlat 3650000 3650001 (505*505) 2639 2 31 extraC smAllC (m2m4 2500) 1 1 = true
  bC_ev23_1 : walkQRFlat 3650000 3650001 (505*505) 2127 2 31 extraC smNo5C (mOddMod5_23 2500) 2 1 = true
  bC_ev23_2 : walkQRFlat 3650000 3650001 (505*505) 2127 2 31 extraC smNo5C (mMod5_23 2500 &&& m1mod4 2500) 4 2 = true
  bC_ev23_3 : walkQRFlat 3650000 3650001 (505*505) 2127 2 31 extraC smNo5C (mMod5_23 2500 &&& m1mod8 2500) 8 4 = true
  b0_Ib_0 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500) 1 1 = true
  b0_Ib_1 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& mOdd 5500) 2 1 = true
  b0_Ib_2 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod4 5500) 4 2 = true
  b0_Ib_3 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod8 5500) 8 4 = true
  b0_ev_1 : walkQR 10000000 10000001 (745*745) 11483 2 31 extra5500 smallAll5500 (mOdd 5500) 2 1 = true
  b0_ev_2 : walkQR 10000000 10000001 (745*745) 11483 2 31 extra5500 smallAll5500 (m1mod4 5500) 4 2 = true
  b0_ev_3 : walkQR 10000000 10000001 (745*745) 11483 2 31 extra5500 smallAll5500 (m1mod8 5500) 8 4 = true
  b0_odd : walkQR 10000000 10000001 (745*745) 17139 2 31 extra5500 smallAll5500 (mNot0m4 5500) 1 1 = true
  b0_2m4 : walkQR 10000000 10000001 (745*745) 5713 2 31 extra5500 smallAll5500 (m2m4 5500) 1 1 = true
  b0_ev23_1 : walkQR 10000000 10000001 (745*745) 4571 2 31 extra5500 smallNo55500 (mOddMod5_23 5500) 2 1 = true
  b0_ev23_2 : walkQR 10000000 10000001 (745*745) 4571 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod4 5500) 4 2 = true
  b0_ev23_3 : walkQR 10000000 10000001 (745*745) 4571 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod8 5500) 8 4 = true
  b1_Ib_0 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010) 1 1 = true
  b1_Ib_1 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& mOdd 8010) 2 1 = true
  b1_Ib_2 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod4 8010) 4 2 = true
  b1_Ib_3 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod8 8010) 8 4 = true
  b1_ev_1 : walkQR 34000000 34000001 (895*895) 16773 2 31 extra8010 smallAll8010 (mOdd 8010) 2 1 = true
  b1_ev_2 : walkQR 34000000 34000001 (895*895) 16773 2 31 extra8010 smallAll8010 (m1mod4 8010) 4 2 = true
  b1_ev_3 : walkQR 34000000 34000001 (895*895) 16773 2 31 extra8010 smallAll8010 (m1mod8 8010) 8 4 = true
  b1_odd_a : walkQR 34000000 34000001 (895*895) 24968 2 31 extra8010 smallAll8010No3 (mNot0m4 8010) 1 1 = true
  b1_odd_b : walkQR 34000000 34000001 (895*895) 24968 2 31 extra8010 smallAll8010No3 (mNot0m4 8010 &&& qrMask 8010 3) 3 2 = true
  b1_2m4_a : walkQR 34000000 34000001 (895*895) 8337 2 31 extra8010 smallAll8010No3 (m2m4 8010) 1 1 = true
  b1_2m4_b : walkQR 34000000 34000001 (895*895) 8337 2 31 extra8010 smallAll8010No3 (m2m4 8010 &&& qrMask 8010 3) 3 2 = true
  b1_ev23_1 : walkQR 34000000 34000001 (895*895) 6720 2 31 extra8010 smallNo58010 (mOddMod5_23 8010) 2 1 = true
  b1_ev23_2 : walkQR 34000000 34000001 (895*895) 6720 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod4 8010) 4 2 = true
  b1_ev23_3 : walkQR 34000000 34000001 (895*895) 6720 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod8 8010) 8 4 = true
  b2_Ib_0 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320) 1 1 = true
  b2_Ib_1 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& mOdd 9320) 2 1 = true
  b2_Ib_2 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod4 9320) 4 2 = true
  b2_Ib_3 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod8 9320) 8 4 = true
  b2_ev_1 : walkQR 160000000 160000001 (965*965) 49921 3 17 extra9320 smallAll9320 (mOdd 9320) 2 1 = true
  b2_ev_2 : walkQR 160000000 160000001 (965*965) 49921 3 17 extra9320 smallAll9320 (m1mod4 9320) 4 2 = true
  b2_ev_3 : walkQR 160000000 160000001 (965*965) 49921 3 17 extra9320 smallAll9320 (m1mod8 9320) 8 4 = true
  b2_odd : walkQR 160000000 160000001 (965*965) 57454 3 17 extra9320 smallAll9320 (mNot0m4 9320) 1 1 = true
  b2_2m4 : walkQR 160000000 160000001 (965*965) 19152 3 17 extra9320 smallAll9320 (m2m4 9320) 1 1 = true
  b2_ev23_1 : walkQR 160000000 160000001 (965*965) 15323 3 17 extra9320 smallNo59320 (mOddMod5_23 9320) 2 1 = true
  b2_ev23_2 : walkQR 160000000 160000001 (965*965) 15323 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod4 9320) 4 2 = true
  b2_ev23_3 : walkQR 160000000 160000001 (965*965) 15323 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod8 9320) 8 4 = true
private lemma map_fst_qr (D : ℕ) (L : List ℕ) : (L.map (fun q => (q, qrMask D q))).map Prod.fst = L := by
  induction L with
  | nil => rfl
  | cons a t ih => exact congrArg (a :: ·) ih

-- Helper: rhoBound b inequality when prod_b is a power of 2 (1, 2, 4, 8) and small covers all odd primes < minExtra (except maybe 5)!
private lemma rho_of_v2 {b minExtra : ℕ} {smallRaw : List ℕ}
    (hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minExtra → p ∈ smallRaw) :
    (¬ 2 ∣ b → rhoBound b ≤ 1 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p)).card) ∧
    (2 ∣ b → ¬ 4 ∣ b → rhoBound b ≤ 1 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p)).card) ∧
    (4 ∣ b → ¬ 8 ∣ b → rhoBound b ≤ 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p)).card) ∧
    (8 ∣ b → rhoBound b ≤ 4 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p)).card) := by
  have hsub : oddPF b ⊆ b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p) := by
    intro p hp
    simp only [oddPF, mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_cases hlt : p < minExtra
    · exact Or.inl (hcov p hp.1 hp.2 hlt)
    · exact Or.inr (by omega)
  have hcard : oddOmega b ≤ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p)).card :=
    card_le_card hsub
  have hpow : 2 ^ oddOmega b ≤ 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minExtra ≤ p)).card :=
    Nat.pow_le_pow_right (by decide) hcard
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h2
    have h4 : ¬ 4 ∣ b := fun h => h2 (dvd_trans (by decide) h)
    have h8 : ¬ 8 ∣ b := fun h => h2 (dvd_trans (by decide) h)
    unfold rhoBound twoFactor; simp [h8, h4, hpow]
  · intro _ h4
    have h8 : ¬ 8 ∣ b := fun h => h4 (dvd_trans (by decide) h)
    unfold rhoBound twoFactor; simp [h8, h4, hpow]
  · intro h4 h8
    unfold rhoBound twoFactor; simp [h8, h4, hpow]
  · intro h8
    unfold rhoBound twoFactor; simp [h8, hpow]

-- Helper for split-on-3 (b odd, ¬ 2 ∣ b) in Bucket 1!
private lemma rho_of_odd_no3 {b : ℕ} (h2 : ¬ 2 ∣ b) :
    (¬ 3 ∣ b → rhoBound b ≤ 1 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRawAll31No3 ∨ 31 ≤ p)).card) ∧
    (3 ∣ b → rhoBound b ≤ 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRawAll31No3 ∨ 31 ≤ p)).card) := by
  have h4 : ¬ 4 ∣ b := fun h => h2 (dvd_trans (by decide) h)
  have h8 : ¬ 8 ∣ b := fun h => h2 (dvd_trans (by decide) h)
  have htwo : twoFactor b = 1 := by unfold twoFactor; simp [h8, h4]
  constructor
  · intro h3
    apply (rho_of_v2 (b := b) (minExtra := 31) (smallRaw := smallRawAll31No3) (fun p hp hp2 hlt => ?_)).1 h2
    have hp_pr := (Nat.mem_primeFactors.mp hp).1
    have hp3 : p ≠ 3 := fun heq => h3 (heq ▸ Nat.dvd_of_mem_primeFactors hp)
    exact extra31_cov2 p hlt hp_pr hp2 hp3
  · intro h3
    unfold rhoBound; rw [htwo, one_mul, oddOmega_eq]
    by_cases hb0 : b = 0
    · subst hb0; simp [oddPF]
    have h3in : 3 ∈ oddPF b := by
      simp only [oddPF, mem_filter, Nat.mem_primeFactors]; exact ⟨⟨by decide, h3, hb0⟩, by decide⟩
    have hsub : (oddPF b).erase 3 ⊆ b.primeFactors.filter (fun p => p ∈ smallRawAll31No3 ∨ 31 ≤ p) := by
      intro p hp
      simp only [oddPF, mem_erase, mem_filter] at hp ⊢
      refine ⟨hp.2.1, ?_⟩
      by_cases hlt : p < 31
      · exact Or.inl (extra31_cov2 p hlt (Nat.mem_primeFactors.mp hp.2.1).1 hp.2.2 hp.1)
      · exact Or.inr (by omega)
    have hc1 : (oddPF b).card - 1 ≤ (b.primeFactors.filter (fun p => p ∈ smallRawAll31No3 ∨ 31 ≤ p)).card := by
      rw [← card_erase_of_mem h3in]; exact card_le_card hsub
    have hpos : 1 ≤ (oddPF b).card := Finset.card_pos.mpr ⟨3, h3in⟩
    calc 2 ^ (oddPF b).card = 2 * 2 ^ ((oddPF b).card - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRawAll31No3 ∨ 31 ≤ p)).card :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hc1)

-- Clean helper to dispatch any (D, Nhi, K10, tStop, minExtra, smallRaw, extraRaw) call!
private lemma pf_pow2_lt {k minExtra : ℕ} {smallRaw : List ℕ}
    (hmin : 3 ≤ minExtra) (hsm3 : ∀ q ∈ smallRaw, 3 ≤ q) :
    ∀ p ∈ (2 ^ k).primeFactors, p < minExtra ∧ p ∉ smallRaw := by
  intro p hp
  have hp2 : p = 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hp
    · rw [Nat.primeFactors_prime_pow hk.ne' Nat.prime_two, mem_singleton] at hp; exact hp
  subst hp2
  exact ⟨by omega, fun hm => by have := hsm3 2 hm; omega⟩

-- The 5 unified bucket tail bounds!
section BucketTailBounds
variable (hc : BucketCerts)

private lemma call_bkt31 (P : ℕ → Prop) [DecidablePred P]
    {Nhi K10 B D N b Y : ℕ} (smallRaw : List ℕ)
    (hNhi : Nhi ≤ 34000000) (hD : D ≤ 12287) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ Nhi)
    (hY : 1 ≤ Y) (hMD : N * N + 1 ≤ D * ((Y + 1) * (Y + 1))) (hK10 : 10 * (N + 1) ≤ K10 * (Y + 1))
    (hpw : (smallRaw ++ extraPrimes31).Pairwise (· < ·))
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < 31)
    (m prod_b mult : ℕ)
    (hsm_cov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∣ prod_b ∨ p ∈ smallRaw)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b)
    (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < 31 ∧ p ∉ smallRaw)
    (hrho : rhoBound b ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ 31 ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hm_pred : ∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D →
      a * b + 1 = p * p * d → m.testBit d = true)
    (hwalk : walkQR Nhi (Nhi + 1) (K10 * K10) B 2 31
      (extraPrimes31.map (fun q => (q, qrMask D q)))
      (smallRaw.map (fun q => (q, qrMask D q))) m prod_b mult = true) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  apply card_exSetPred_le_of_walkQR P (by omega) hD hb1 hbN hNNhi hY hMD hK10
    (extraPrimes31.map (fun q => (q, qrMask D q))) (smallRaw.map (fun q => (q, qrMask D q))) (by decide)
    (by rw [map_fst_qr, map_fst_qr]; exact hpw)
    (fun e he => by rw [List.mem_map] at he; obtain ⟨q, hq, rfl⟩ := he; have := hsm q hq; exact ⟨this.1, this.2.1, this.2.2, rfl⟩)
    (fun e he => by rw [List.mem_map] at he; obtain ⟨q, hq, rfl⟩ := he; have := extra31_memE q hq; exact ⟨this.1, this.2.1, rfl⟩)
    (fun p hp h31 q hq hpq => by
      rw [map_fst_qr] at hq ⊢
      have hq347 := (extra31_memE q hq).2.2
      exact extra31_covE p (by omega) hp h31)
    (fun p hp h31 hpow => by
      rw [map_fst_qr]
      have hle : p ≤ 347 := pow3_le_34M (le_trans hpow hNhi)
      exact extra31_covE p (by omega) hp h31)
    m prod_b mult
    (by simpa [map_fst_qr] using hsm_cov) hpb1 hpb_dvd (by simpa [map_fst_qr] using hpb_lt)
    (by simpa [map_fst_qr] using hrho) hm_lt hm0 hm_pred hwalk

private lemma call_bkt17 (P : ℕ → Prop) [DecidablePred P]
    {K10 B D N b Y : ℕ} (smallRaw : List ℕ)
    (hD : D ≤ 12287) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ 160000000)
    (hY : 1 ≤ Y) (hMD : N * N + 1 ≤ D * ((Y + 1) * (Y + 1))) (hK10 : 10 * (N + 1) ≤ K10 * (Y + 1))
    (hpw : (smallRaw ++ extraPrimes17).Pairwise (· < ·))
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < 17)
    (m prod_b mult : ℕ)
    (hsm_cov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 17 → p ∣ prod_b ∨ p ∈ smallRaw)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b)
    (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < 17 ∧ p ∉ smallRaw)
    (hrho : rhoBound b ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ 17 ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hm_pred : ∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D →
      a * b + 1 = p * p * d → m.testBit d = true)
    (hwalk : walkQR 160000000 160000001 (K10 * K10) B 3 17
      (extraPrimes17.map (fun q => (q, qrMask D q)))
      (smallRaw.map (fun q => (q, qrMask D q))) m prod_b mult = true) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  apply card_exSetPred_le_of_walkQR P (by decide) hD hb1 hbN hNNhi hY hMD hK10
    (extraPrimes17.map (fun q => (q, qrMask D q))) (smallRaw.map (fun q => (q, qrMask D q))) (by decide)
    (by rw [map_fst_qr, map_fst_qr]; exact hpw)
    (fun e he => by rw [List.mem_map] at he; obtain ⟨q, hq, rfl⟩ := he; have := hsm q hq; exact ⟨this.1, this.2.1, this.2.2, rfl⟩)
    (fun e he => by rw [List.mem_map] at he; obtain ⟨q, hq, rfl⟩ := he; have := extra17_memE q hq; exact ⟨this.1, this.2.1, rfl⟩)
    (fun p hp h17 q hq hpq => by
      rw [map_fst_qr] at hq ⊢
      have hq139 := (extra17_memE q hq).2.2
      exact extra17_covE p (by omega) hp h17)
    (fun p hp h17 hpow => by
      rw [map_fst_qr]
      have hle : p ≤ 139 := pow4_le_160M hpow
      exact extra17_covE p (by omega) hp h17)
    m prod_b mult
    (by simpa [map_fst_qr] using hsm_cov) hpb1 hpb_dvd (by simpa [map_fst_qr] using hpb_lt)
    (by simpa [map_fst_qr] using hrho) hm_lt hm0 hm_pred hwalk


private lemma rho_of_odd_no5 {b : ℕ} (h2 : ¬ 2 ∣ b) :
    (¬ 5 ∣ b → rhoBound b ≤ 1 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRawNo531 ∨ 31 ≤ p)).card) ∧
    (5 ∣ b → rhoBound b ≤ 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRawNo531 ∨ 31 ≤ p)).card) := by
  have h4 : ¬ 4 ∣ b := fun h => h2 (dvd_trans (by decide) h)
  have h8 : ¬ 8 ∣ b := fun h => h2 (dvd_trans (by decide) h)
  have htwo : twoFactor b = 1 := by unfold twoFactor; simp [h8, h4]
  constructor
  · intro h5
    apply (rho_of_v2 (b := b) (minExtra := 31) (smallRaw := smallRawNo531) (fun p hp hp2 hlt => ?_)).1 h2
    exact extra31_cov3 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h5 (heq ▸ Nat.dvd_of_mem_primeFactors hp))
  · intro h5
    unfold rhoBound; rw [htwo, one_mul, oddOmega_eq]
    by_cases hb0 : b = 0
    · subst hb0; simp [oddPF]
    have h5in : 5 ∈ oddPF b := by
      simp only [oddPF, mem_filter, Nat.mem_primeFactors]; exact ⟨⟨by decide, h5, hb0⟩, by decide⟩
    have hsub : (oddPF b).erase 5 ⊆ b.primeFactors.filter (fun p => p ∈ smallRawNo531 ∨ 31 ≤ p) := by
      intro p hp; simp only [oddPF, mem_erase, mem_filter] at hp ⊢
      refine ⟨hp.2.1, ?_⟩
      by_cases hlt : p < 31
      · exact Or.inl (extra31_cov3 p hlt (Nat.mem_primeFactors.mp hp.2.1).1 hp.2.2 hp.1)
      · exact Or.inr (by omega)
    have hc1 : (oddPF b).card - 1 ≤ (b.primeFactors.filter (fun p => p ∈ smallRawNo531 ∨ 31 ≤ p)).card := by
      rw [← card_erase_of_mem h5in]; exact card_le_card hsub
    have hpos : 1 ≤ (oddPF b).card := Finset.card_pos.mpr ⟨5, h5in⟩
    calc 2 ^ (oddPF b).card = 2 * 2 ^ ((oddPF b).card - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRawNo531 ∨ 31 ≤ p)).card :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) hc1)

private lemma call_flat (P : ℕ → Prop) [DecidablePred P]
    {Nhi K10 B tsMin D N b Y maxE : ℕ} (extraRaw smallRaw : List ℕ)
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ Nhi)
    (htsMin : tsMin = 1 ∨ tsMin = 2) (hY : 1 ≤ Y)
    (hMD : N * N + 1 ≤ D * ((Y + 1) * (Y + 1))) (hK10 : 10 * (N + 1) ≤ K10 * (Y + 1))
    (hpw : (smallRaw ++ extraRaw).Pairwise (· < ·))
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < 31)
    (hex_mem : ∀ p ∈ extraRaw, p.Prime ∧ 31 ≤ p ∧ p ≤ maxE)
    (hex_cov : ∀ p < maxE + 1, p.Prime → 31 ≤ p → p ∈ extraRaw)
    (hpow_le : ∀ p, p ^ (tsMin + 1) ≤ Nhi → p ≤ maxE)
    (m prod_b mult : ℕ)
    (hsm_cov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∣ prod_b ∨ p ∈ smallRaw)
    (hpb1 : 1 ≤ prod_b) (hpb_dvd : prod_b ∣ b)
    (hpb_lt : ∀ p ∈ prod_b.primeFactors, p < 31 ∧ p ∉ smallRaw)
    (hrho : rhoBound b ≤ mult * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ 31 ≤ p)).card)
    (hm_lt : m < 2 ^ 12288) (hm0 : m.testBit 0 = false)
    (hm_pred : ∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D →
      a * b + 1 = p * p * d → m.testBit d = true)
    (hwalk : walkQRFlat Nhi (Nhi + 1) (K10 * K10) B tsMin 31
      (extraRaw.map (fun q => (q, qrMask D q)))
      (smallRaw.map (fun q => (q, qrMask D q))) m prod_b mult = true) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  apply card_exSetPred_le_of_walkQRFlat P hNhi_lt hD hb1 hbN hNNhi htsMin hY hMD hK10
    (extraRaw.map (fun q => (q, qrMask D q))) (smallRaw.map (fun q => (q, qrMask D q))) (by decide)
    (by rw [map_fst_qr, map_fst_qr]; exact hpw)
    (fun e he => by rw [List.mem_map] at he; obtain ⟨q, hq, rfl⟩ := he; have := hsm q hq; exact ⟨this.1, this.2.1, this.2.2, rfl⟩)
    (fun e he => by rw [List.mem_map] at he; obtain ⟨q, hq, rfl⟩ := he; have := hex_mem q hq; exact ⟨this.1, this.2.1, rfl⟩)
    (fun p hp h31 q hq hpq => by rw [map_fst_qr] at hq ⊢; have := (hex_mem q hq).2.2; exact hex_cov p (by omega) hp h31)
    (fun p hp h31 hpow => by rw [map_fst_qr]; have := hpow_le p hpow; exact hex_cov p (by omega) hp h31)
    m prod_b mult (by simpa [map_fst_qr] using hsm_cov) hpb1 hpb_dvd (by simpa [map_fst_qr] using hpb_lt)
    (by simpa [map_fst_qr] using hrho) hm_lt hm0 hm_pred hwalk

private lemma v2_Ib_of (P : ℕ → Prop) [DecidablePred P]
    {minE D N b Y B : ℕ} (smallRaw : List ℕ) (run : ℕ → ℕ → ℕ → Prop)
    (hD : D ≤ 12287) (hY : 5 ≤ Y) (hmin3 : 3 ≤ minE)
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < minE)
    (hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∈ smallRaw)
    (hP : ∀ a, P a → (a * b + 1) % 5 = 2)
    (hrun : ∀ m pb mu,
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∣ pb ∨ p ∈ smallRaw) →
      1 ≤ pb → pb ∣ b → (∀ p ∈ pb.primeFactors, p < minE ∧ p ∉ smallRaw) →
      rhoBound b ≤ mu * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minE ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D → a * b + 1 = p * p * d → m.testBit d = true) →
      run m pb mu → ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ))
    (h0 : run (mMod5_23 D) 1 1) (h1 : run (mMod5_23 D &&& mOdd D) 2 1)
    (h2 : run (mMod5_23 D &&& m1mod4 D) 4 2) (h3 : run (mMod5_23 D &&& m1mod8 D) 8 4) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  have hc : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → ∀ pb, p ∣ pb ∨ p ∈ smallRaw := fun p hp h2 hlt _ => Or.inr (hcov p hp h2 hlt)
  have h2not : ∀ q ∈ smallRaw, 3 ≤ q := fun q hq => (hsm q hq).2.1
  by_cases h8 : 8 ∣ b
  · exact hrun _ 8 4 (fun p hp h2 hlt => hc p hp h2 hlt 8) (by decide) h8 (pf_pow2_lt (k := 3) hmin3 h2not)
      ((rho_of_v2 hcov).2.2.2 h8) (land_lt_two_pow_left (mMod5_23_lt hD)) (by rw [Nat.testBit_land, mMod5_23_zero, Bool.false_and])
      (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
        have hm := mod_of_sq_mul (by omega) hp_pr hab
        rw [Nat.testBit_land, testBit_mMod5_23 hD hd1 hdD (hm.2.2.2.2.2 (hP a hPa)), testBit_m1mod8 hD hd1 hdD (hm.2.2.1 h8)]; rfl) h3
  · by_cases h4 : 4 ∣ b
    · exact hrun _ 4 2 (fun p hp h2 hlt => hc p hp h2 hlt 4) (by decide) h4 (pf_pow2_lt (k := 2) hmin3 h2not)
        ((rho_of_v2 hcov).2.2.1 h4 h8) (land_lt_two_pow_left (mMod5_23_lt hD)) (by rw [Nat.testBit_land, mMod5_23_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab
          rw [Nat.testBit_land, testBit_mMod5_23 hD hd1 hdD (hm.2.2.2.2.2 (hP a hPa)), testBit_m1mod4 hD hd1 hdD (hm.2.1 h4)]; rfl) h2
    · by_cases h2d : 2 ∣ b
      · exact hrun _ 2 1 (fun p hp h2 hlt => hc p hp h2 hlt 2) (by decide) h2d (pf_pow2_lt (k := 1) hmin3 h2not)
          ((rho_of_v2 hcov).2.1 h2d h4) (land_lt_two_pow_left (mMod5_23_lt hD)) (by rw [Nat.testBit_land, mMod5_23_zero, Bool.false_and])
          (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
            have hm := mod_of_sq_mul (by omega) hp_pr hab
            rw [Nat.testBit_land, testBit_mMod5_23 hD hd1 hdD (hm.2.2.2.2.2 (hP a hPa)), testBit_mOdd hD hd1 hdD (hm.1 h2d)]; rfl) h1
      · exact hrun _ 1 1 (fun p hp h2 hlt => hc p hp h2 hlt 1) (by decide) (one_dvd b) (pf_pow2_lt (k := 0) hmin3 h2not)
          ((rho_of_v2 hcov).1 h2d) (mMod5_23_lt hD) (mMod5_23_zero _)
          (fun a _ hPa p hp hp_pr d hd1 hdD hab => testBit_mMod5_23 hD hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.2.2.2.2 (hP a hPa))) h0

private lemma v2_ev_of (P : ℕ → Prop) [DecidablePred P]
    {minE D N b Y B : ℕ} (smallRaw : List ℕ) (run : ℕ → ℕ → ℕ → Prop)
    (hD : D ≤ 12287) (hY : 5 ≤ Y) (hmin3 : 3 ≤ minE)
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < minE)
    (hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∈ smallRaw)
    (h2d : 2 ∣ b)
    (hrun : ∀ m pb mu,
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∣ pb ∨ p ∈ smallRaw) →
      1 ≤ pb → pb ∣ b → (∀ p ∈ pb.primeFactors, p < minE ∧ p ∉ smallRaw) →
      rhoBound b ≤ mu * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minE ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D → a * b + 1 = p * p * d → m.testBit d = true) →
      run m pb mu → ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ))
    (h1 : run (mOdd D) 2 1) (h2 : run (m1mod4 D) 4 2) (h3 : run (m1mod8 D) 8 4) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  have hc : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → ∀ pb, p ∣ pb ∨ p ∈ smallRaw := fun p hp h2 hlt _ => Or.inr (hcov p hp h2 hlt)
  have h2not : ∀ q ∈ smallRaw, 3 ≤ q := fun q hq => (hsm q hq).2.1
  by_cases h8 : 8 ∣ b
  · exact hrun _ 8 4 (fun p hp h2 hlt => hc p hp h2 hlt 8) (by decide) h8 (pf_pow2_lt (k := 3) hmin3 h2not)
      ((rho_of_v2 hcov).2.2.2 h8) (m1mod8_lt hD) (m1mod8_zero _)
      (fun a _ _ p hp hp_pr d hd1 hdD hab => testBit_m1mod8 hD hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.2.1 h8)) h3
  · by_cases h4 : 4 ∣ b
    · exact hrun _ 4 2 (fun p hp h2 hlt => hc p hp h2 hlt 4) (by decide) h4 (pf_pow2_lt (k := 2) hmin3 h2not)
        ((rho_of_v2 hcov).2.2.1 h4 h8) (m1mod4_lt hD) (m1mod4_zero _)
        (fun a _ _ p hp hp_pr d hd1 hdD hab => testBit_m1mod4 hD hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.1 h4)) h2
    · exact hrun _ 2 1 (fun p hp h2 hlt => hc p hp h2 hlt 2) (by decide) h2d (pf_pow2_lt (k := 1) hmin3 h2not)
        ((rho_of_v2 hcov).2.1 h2d h4) (mOdd_lt hD) (mOdd_zero _)
        (fun a _ _ p hp hp_pr d hd1 hdD hab => testBit_mOdd hD hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).1 h2d)) h1

private lemma v2_ev23_of (P : ℕ → Prop) [DecidablePred P]
    {minE D N b Y B : ℕ} (smallRaw : List ℕ) (run : ℕ → ℕ → ℕ → Prop)
    (hD : D ≤ 12287) (hY : 5 ≤ Y) (hmin3 : 3 ≤ minE)
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < minE)
    (hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∈ smallRaw)
    (h2d : 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 5 = 2)
    (hrun : ∀ m pb mu,
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∣ pb ∨ p ∈ smallRaw) →
      1 ≤ pb → pb ∣ b → (∀ p ∈ pb.primeFactors, p < minE ∧ p ∉ smallRaw) →
      rhoBound b ≤ mu * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minE ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D → a * b + 1 = p * p * d → m.testBit d = true) →
      run m pb mu → ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ))
    (h1 : run (mOddMod5_23 D) 2 1) (h2 : run (mMod5_23 D &&& m1mod4 D) 4 2) (h3 : run (mMod5_23 D &&& m1mod8 D) 8 4) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  have hc : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → ∀ pb, p ∣ pb ∨ p ∈ smallRaw := fun p hp h2 hlt _ => Or.inr (hcov p hp h2 hlt)
  have h2not : ∀ q ∈ smallRaw, 3 ≤ q := fun q hq => (hsm q hq).2.1
  by_cases h8 : 8 ∣ b
  · exact hrun _ 8 4 (fun p hp h2 hlt => hc p hp h2 hlt 8) (by decide) h8 (pf_pow2_lt (k := 3) hmin3 h2not)
      ((rho_of_v2 hcov).2.2.2 h8) (land_lt_two_pow_left (mMod5_23_lt hD)) (by rw [Nat.testBit_land, mMod5_23_zero, Bool.false_and])
      (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
        have hm := mod_of_sq_mul (by omega) hp_pr hab
        rw [Nat.testBit_land, testBit_mMod5_23 hD hd1 hdD (hm.2.2.2.2.2 (hP a hPa)), testBit_m1mod8 hD hd1 hdD (hm.2.2.1 h8)]; rfl) h3
  · by_cases h4 : 4 ∣ b
    · exact hrun _ 4 2 (fun p hp h2 hlt => hc p hp h2 hlt 4) (by decide) h4 (pf_pow2_lt (k := 2) hmin3 h2not)
        ((rho_of_v2 hcov).2.2.1 h4 h8) (land_lt_two_pow_left (mMod5_23_lt hD)) (by rw [Nat.testBit_land, mMod5_23_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab
          rw [Nat.testBit_land, testBit_mMod5_23 hD hd1 hdD (hm.2.2.2.2.2 (hP a hPa)), testBit_m1mod4 hD hd1 hdD (hm.2.1 h4)]; rfl) h2
    · exact hrun _ 2 1 (fun p hp h2 hlt => hc p hp h2 hlt 2) (by decide) h2d (pf_pow2_lt (k := 1) hmin3 h2not)
        ((rho_of_v2 hcov).2.1 h2d h4) (mOddMod5_23_lt hD) (mOddMod5_23_zero _)
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab
          unfold mOddMod5_23; rw [Nat.testBit_land, testBit_mOdd hD hd1 hdD (hm.1 h2d), testBit_mMod5_23 hD hd1 hdD (hm.2.2.2.2.2 (hP a hPa))]; rfl) h1

private lemma odd1_of (P : ℕ → Prop) [DecidablePred P]
    {minE D N b Y B : ℕ} (smallRaw : List ℕ) (run : ℕ → ℕ → ℕ → Prop)
    (hD : D ≤ 12287) (hY : 5 ≤ Y) (hmin3 : 3 ≤ minE)
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < minE)
    (hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∈ smallRaw)
    (h2 : ¬ 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 4 ≠ 0)
    (hrun : ∀ m pb mu,
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∣ pb ∨ p ∈ smallRaw) →
      1 ≤ pb → pb ∣ b → (∀ p ∈ pb.primeFactors, p < minE ∧ p ∉ smallRaw) →
      rhoBound b ≤ mu * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minE ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D → a * b + 1 = p * p * d → m.testBit d = true) →
      run m pb mu → ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ))
    (h0 : run (mNot0m4 D) 1 1) : ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) :=
  hrun _ 1 1 (fun p hp h2' hlt => Or.inr (hcov p hp h2' hlt)) (by decide) (one_dvd b)
    (pf_pow2_lt (k := 0) hmin3 (fun q hq => (hsm q hq).2.1)) ((rho_of_v2 hcov).1 h2)
    (mNot0m4_lt hD) (mNot0m4_zero _)
    (fun a _ hPa p hp hp_pr d hd1 hdD hab => testBit_mNot0m4 hD hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.2.2.1 (hP a hPa))) h0

private lemma odd2m4_of (P : ℕ → Prop) [DecidablePred P]
    {minE D N b Y B : ℕ} (smallRaw : List ℕ) (run : ℕ → ℕ → ℕ → Prop)
    (hD : D ≤ 12287) (hY : 5 ≤ Y) (hmin3 : 3 ≤ minE)
    (hsm : ∀ p ∈ smallRaw, p.Prime ∧ 3 ≤ p ∧ p < minE)
    (hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∈ smallRaw)
    (h2 : ¬ 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 4 = 2)
    (hrun : ∀ m pb mu,
      (∀ p ∈ b.primeFactors, p ≠ 2 → p < minE → p ∣ pb ∨ p ∈ smallRaw) →
      1 ≤ pb → pb ∣ b → (∀ p ∈ pb.primeFactors, p < minE ∧ p ∉ smallRaw) →
      rhoBound b ≤ mu * 2 ^ (b.primeFactors.filter (fun p => p ∈ smallRaw ∨ minE ≤ p)).card →
      m < 2 ^ 12288 → m.testBit 0 = false →
      (∀ a ∈ Icc 1 N, P a → ∀ p, Y + 1 ≤ p → p.Prime → ∀ d, 1 ≤ d → d ≤ D → a * b + 1 = p * p * d → m.testBit d = true) →
      run m pb mu → ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ))
    (h0 : run (m2m4 D) 1 1) : ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) :=
  hrun _ 1 1 (fun p hp h2' hlt => Or.inr (hcov p hp h2' hlt)) (by decide) (one_dvd b)
    (pf_pow2_lt (k := 0) hmin3 (fun q hq => (hsm q hq).2.1)) ((rho_of_v2 hcov).1 h2)
    (m2m4_lt hD) (m2m4_zero _)
    (fun a _ hPa p hp hp_pr d hd1 hdD hab => testBit_m2m4 hD hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.2.2.2.1 (hP a hPa))) h0

private lemma flat_odd5 (P : ℕ → Prop) [DecidablePred P]
    {Nhi K10 B D N b Y maxE : ℕ} (extraRaw : List ℕ)
    (hNhi_lt : Nhi < 3 ^ 20) (hD : D ≤ 12287) (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ Nhi)
    (hY : 5 ≤ Y) (hMD : N * N + 1 ≤ D * ((Y + 1) * (Y + 1))) (hK10 : 10 * (N + 1) ≤ K10 * (Y + 1))
    (hpw : (smallRawNo531 ++ extraRaw).Pairwise (· < ·))
    (hex_mem : ∀ p ∈ extraRaw, p.Prime ∧ 31 ≤ p ∧ p ≤ maxE)
    (hex_cov : ∀ p < maxE + 1, p.Prime → 31 ≤ p → p ∈ extraRaw)
    (hpow_le : ∀ p, p ^ 2 ≤ Nhi → p ≤ maxE)
    (h2 : ¬ 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 4 ≠ 0)
    (r5 : ℕ) (hPa5 : ∀ a, P a → a % 5 = r5)
    (h5c : walkQRFlat Nhi (Nhi + 1) (K10 * K10) B 1 31 (extraRaw.map (fun q => (q, qrMask D q))) (smallRawNo531.map (fun q => (q, qrMask D q))) (mNot0m4 D &&& mMod5_14 D) 5 2 = true)
    (h14 : walkQRFlat Nhi (Nhi + 1) (K10 * K10) B 1 31 (extraRaw.map (fun q => (q, qrMask D q))) (smallRawNo531.map (fun q => (q, qrMask D q))) (mNot0m4 D &&& mMod5_14 D) 1 1 = true)
    (h23 : walkQRFlat Nhi (Nhi + 1) (K10 * K10) B 1 31 (extraRaw.map (fun q => (q, qrMask D q))) (smallRawNo531.map (fun q => (q, qrMask D q))) (mNot0m4 D &&& mMod5_23 D) 1 1 = true)
    (h0c : walkQRFlat Nhi (Nhi + 1) (K10 * K10) B 1 31 (extraRaw.map (fun q => (q, qrMask D q))) (smallRawNo531.map (fun q => (q, qrMask D q))) (mNot0m4 D &&& mMod5_0 D) 1 1 = true) :
    ((exSetPred P N b Y).card : ℝ) ≤ (B : ℝ) := by
  have hf := call_flat (B := B) P extraRaw smallRawNo531 hNhi_lt hD hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 hpw extra31_mem3 hex_mem hex_cov hpow_le
  by_cases h5 : 5 ∣ b
  · exact hf _ 5 2
      (fun p hp hp2 hlt => if hp5 : p = 5 then Or.inl (by subst hp5; exact dvd_refl 5) else Or.inr (extra31_cov3 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 hp5))
      (by decide) h5 (fun p hp => by rw [(show Nat.Prime 5 by decide).primeFactors, mem_singleton] at hp; subst hp; exact ⟨by decide, by decide⟩)
      ((rho_of_odd_no5 h2).2 h5) (land_lt_two_pow_left (mNot0m4_lt hD)) (by rw [Nat.testBit_land, mNot0m4_zero, Bool.false_and])
      (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
        have hm := mod_of_sq_mul (by omega) hp_pr hab; have hm5 := mod5_of_sq_mul (by omega) hp_pr hab
        have hab1 : (a * b + 1) % 5 = 1 := by obtain ⟨k, rfl⟩ := h5; rw [show a * (5 * k) + 1 = 5 * (a * k) + 1 by ring]; omega
        rw [Nat.testBit_land, testBit_mNot0m4 hD hd1 hdD (hm.2.2.2.1 (hP a hPa)), testBit_mMod5_14 hD hd1 hdD (hm5.1 (Or.inl hab1))]; rfl) h5c
  · have hcov : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∣ 1 ∨ p ∈ smallRawNo531 := fun p hp hp2 hlt =>
      Or.inr (extra31_cov3 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h5 (heq ▸ Nat.dvd_of_mem_primeFactors hp)))
    have hp1 := pf_pow2_lt (k := 0) (minExtra := 31) (by decide) (fun q hq => (extra31_mem3 q hq).2.1)
    have hr1 := (rho_of_odd_no5 h2).1 h5
    set c := (r5 * (b % 5) + 1) % 5
    have hmod_all : ∀ a, P a → (a * b + 1) % 5 = c := fun a hPa => by dsimp only [c]; rw [Nat.add_mod, Nat.mul_mod, hPa5 a hPa]; conv_rhs => rw [Nat.add_mod]
    have hclt : c < 5 := Nat.mod_lt _ (by decide)
    rcases (show (c = 1 ∨ c = 4) ∨ (c = 2 ∨ c = 3) ∨ c = 0 by omega) with hc14 | hc23 | hc0
    · exact hf _ 1 1 hcov (by decide) (one_dvd b) hp1 hr1 (land_lt_two_pow_left (mNot0m4_lt hD)) (by rw [Nat.testBit_land, mNot0m4_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab; have hm5 := mod5_of_sq_mul (by omega) hp_pr hab
          rw [Nat.testBit_land, testBit_mNot0m4 hD hd1 hdD (hm.2.2.2.1 (hP a hPa)), testBit_mMod5_14 hD hd1 hdD (hm5.1 (by rw [hmod_all a hPa]; exact hc14))]; rfl) h14
    · exact hf _ 1 1 hcov (by decide) (one_dvd b) hp1 hr1 (land_lt_two_pow_left (mNot0m4_lt hD)) (by rw [Nat.testBit_land, mNot0m4_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab; have hm5 := mod5_of_sq_mul (by omega) hp_pr hab
          rw [Nat.testBit_land, testBit_mNot0m4 hD hd1 hdD (hm.2.2.2.1 (hP a hPa)), testBit_mMod5_23 hD hd1 hdD (hm5.2.1 (by rw [hmod_all a hPa]; exact hc23))]; rfl) h23
    · exact hf _ 1 1 hcov (by decide) (one_dvd b) hp1 hr1 (land_lt_two_pow_left (mNot0m4_lt hD)) (by rw [Nat.testBit_land, mNot0m4_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab; have hm5 := mod5_of_sq_mul (by omega) hp_pr hab
          rw [Nat.testBit_land, testBit_mNot0m4 hD hd1 hdD (hm.2.2.2.1 (hP a hPa)), testBit_mMod5_0 hD hd1 hdD (hm5.2.2 (by rw [hmod_all a hPa]; exact hc0))]; rfl) h0c

include hc

theorem exSet_Ib_le (P : ℕ → Prop) [DecidablePred P] {bid N b Y : ℕ}
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ bktNhi bid) (hY : 5 ≤ Y)
    (hMD : N * N + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ bktK10 bid * (Y + 1))
    (h5 : ¬ 5 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 5 = 2) :
    ((exSetPred P N b Y).card : ℝ) ≤ (bktB_Ib bid : ℝ) := by
  have hcov31 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∈ smallRawNo531 := fun p hp hp2 hlt =>
    extra31_cov3 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h5 (heq ▸ Nat.dvd_of_mem_primeFactors hp))
  have hcov17 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 17 → p ∈ smallRawNo517 := fun p hp hp2 hlt =>
    extra17_cov2 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h5 (heq ▸ Nat.dvd_of_mem_primeFactors hp))
  match bid with
  | 0 => dsimp only [bktNhi, bktD, bktK10, bktB_Ib] at hNNhi hMD hK10 ⊢; exact v2_Ib_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 hP (call_flat P exPrimesA smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exA_pw_no5 extra31_mem3 exA_memE exA_covE (fun _ hp => pow2_le_1250k hp)) hc.bA_Ib_0 hc.bA_Ib_1 hc.bA_Ib_2 hc.bA_Ib_3
  | 1 => dsimp only [bktNhi, bktD, bktK10, bktB_Ib] at hNNhi hMD hK10 ⊢; exact v2_Ib_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 hP (call_flat P exPrimesB smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exB_pw_no5 extra31_mem3 exB_memE exB_covE (fun _ hp => pow2_le_2450k hp)) hc.bB_Ib_0 hc.bB_Ib_1 hc.bB_Ib_2 hc.bB_Ib_3
  | 2 => dsimp only [bktNhi, bktD, bktK10, bktB_Ib] at hNNhi hMD hK10 ⊢; exact v2_Ib_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 hP (call_flat P extraPrimes31 smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (Or.inr rfl) (by omega) hMD hK10 extra31_pw3 extra31_mem3 extra31_memE extra31_covE (fun p hp => pow3_le_34M (le_trans hp (by decide)))) hc.bC_Ib_0 hc.bC_Ib_1 hc.bC_Ib_2 hc.bC_Ib_3
  | 3 => dsimp only [bktNhi, bktD, bktK10, bktB_Ib] at hNNhi hMD hK10 ⊢; exact v2_Ib_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 hP (call_bkt31 P smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw3 extra31_mem3) hc.b0_Ib_0 hc.b0_Ib_1 hc.b0_Ib_2 hc.b0_Ib_3
  | 4 => dsimp only [bktNhi, bktD, bktK10, bktB_Ib] at hNNhi hMD hK10 ⊢; exact v2_Ib_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 hP (call_bkt31 P smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw3 extra31_mem3) hc.b1_Ib_0 hc.b1_Ib_1 hc.b1_Ib_2 hc.b1_Ib_3
  | _ + 5 => dsimp only [bktNhi, bktD, bktK10, bktB_Ib] at hNNhi hMD hK10 ⊢; exact v2_Ib_of P smallRawNo517 _ (by decide) hY (by decide) extra17_mem2 hcov17 hP (call_bkt17 P smallRawNo517 (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra17_pw2 extra17_mem2) hc.b2_Ib_0 hc.b2_Ib_1 hc.b2_Ib_2 hc.b2_Ib_3

theorem exSet_ev_le (P : ℕ → Prop) [DecidablePred P] {bid N b Y : ℕ}
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ bktNhi bid) (hY : 5 ≤ Y)
    (hMD : N * N + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ bktK10 bid * (Y + 1)) (h2 : 2 ∣ b) :
    ((exSetPred P N b Y).card : ℝ) ≤ (bktB_ev bid : ℝ) := by
  have hcov31 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∈ smallRawAll31 := fun p hp hp2 hlt => extra31_cov1 p hlt (Nat.mem_primeFactors.mp hp).1 hp2
  have hcov17 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 17 → p ∈ smallRawAll17 := fun p hp hp2 hlt => extra17_cov1 p hlt (Nat.mem_primeFactors.mp hp).1 hp2
  match bid with
  | 0 => dsimp only [bktNhi, bktD, bktK10, bktB_ev] at hNNhi hMD hK10 ⊢; exact v2_ev_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 (call_flat P exPrimesA smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exA_pw_all extra31_mem1 exA_memE exA_covE (fun _ hp => pow2_le_1250k hp)) hc.bA_ev_1 hc.bA_ev_2 hc.bA_ev_3
  | 1 => dsimp only [bktNhi, bktD, bktK10, bktB_ev] at hNNhi hMD hK10 ⊢; exact v2_ev_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 (call_flat P exPrimesB smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exB_pw_all extra31_mem1 exB_memE exB_covE (fun _ hp => pow2_le_2450k hp)) hc.bB_ev_1 hc.bB_ev_2 hc.bB_ev_3
  | 2 => dsimp only [bktNhi, bktD, bktK10, bktB_ev] at hNNhi hMD hK10 ⊢; exact v2_ev_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 (call_flat P extraPrimes31 smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inr rfl) (by omega) hMD hK10 extra31_pw1 extra31_mem1 extra31_memE extra31_covE (fun p hp => pow3_le_34M (le_trans hp (by decide)))) hc.bC_ev_1 hc.bC_ev_2 hc.bC_ev_3
  | 3 => dsimp only [bktNhi, bktD, bktK10, bktB_ev] at hNNhi hMD hK10 ⊢; exact v2_ev_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 (call_bkt31 P smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw1 extra31_mem1) hc.b0_ev_1 hc.b0_ev_2 hc.b0_ev_3
  | 4 => dsimp only [bktNhi, bktD, bktK10, bktB_ev] at hNNhi hMD hK10 ⊢; exact v2_ev_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 (call_bkt31 P smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw1 extra31_mem1) hc.b1_ev_1 hc.b1_ev_2 hc.b1_ev_3
  | _ + 5 => dsimp only [bktNhi, bktD, bktK10, bktB_ev] at hNNhi hMD hK10 ⊢; exact v2_ev_of P smallRawAll17 _ (by decide) hY (by decide) extra17_mem1 hcov17 h2 (call_bkt17 P smallRawAll17 (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra17_pw1 extra17_mem1) hc.b2_ev_1 hc.b2_ev_2 hc.b2_ev_3

theorem exSet_odd_le (P : ℕ → Prop) [DecidablePred P] {bid N b Y : ℕ}
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ bktNhi bid) (hY : 5 ≤ Y)
    (hMD : N * N + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ bktK10 bid * (Y + 1))
    (h2 : ¬ 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 4 ≠ 0) :
    ((exSetPred P N b Y).card : ℝ) ≤ (bktB_odd bid : ℝ) := by
  have hcov31 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∈ smallRawAll31 := fun p hp hp2 hlt => extra31_cov1 p hlt (Nat.mem_primeFactors.mp hp).1 hp2
  have hcov17 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 17 → p ∈ smallRawAll17 := fun p hp hp2 hlt => extra17_cov1 p hlt (Nat.mem_primeFactors.mp hp).1 hp2
  match bid with
  | 0 => dsimp only [bktNhi, bktD, bktK10, bktB_odd] at hNNhi hMD hK10 ⊢; exact odd1_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_flat P exPrimesA smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exA_pw_all extra31_mem1 exA_memE exA_covE (fun _ hp => pow2_le_1250k hp)) hc.bA_odd
  | 1 => dsimp only [bktNhi, bktD, bktK10, bktB_odd] at hNNhi hMD hK10 ⊢; exact odd1_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_flat P exPrimesB smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exB_pw_all extra31_mem1 exB_memE exB_covE (fun _ hp => pow2_le_2450k hp)) hc.bB_odd
  | 2 => dsimp only [bktNhi, bktD, bktK10, bktB_odd] at hNNhi hMD hK10 ⊢; exact odd1_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_flat P extraPrimes31 smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inr rfl) (by omega) hMD hK10 extra31_pw1 extra31_mem1 extra31_memE extra31_covE (fun p hp => pow3_le_34M (le_trans hp (by decide)))) hc.bC_odd
  | 3 => dsimp only [bktNhi, bktD, bktK10, bktB_odd] at hNNhi hMD hK10 ⊢; exact odd1_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_bkt31 P smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw1 extra31_mem1) hc.b0_odd
  | 4 =>
    dsimp only [bktNhi, bktD, bktK10, bktB_odd] at hNNhi hMD hK10 ⊢
    by_cases h3 : 3 ∣ b
    · exact call_bkt31 P smallRawAll31No3 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw2 extra31_mem2 _ 3 2
        (fun p hp hp2 hlt => if hp3 : p = 3 then Or.inl (by subst hp3; exact dvd_refl 3) else Or.inr (extra31_cov2 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 hp3))
        (by decide) h3 (fun p hp => by rw [(show Nat.Prime 3 by decide).primeFactors, mem_singleton] at hp; subst hp; exact ⟨by decide, by decide⟩)
        ((rho_of_odd_no3 h2).2 h3) (land_lt_two_pow_left (mNot0m4_lt (by decide))) (by rw [Nat.testBit_land, mNot0m4_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab
          have hqr3 : (qrMask 8010 3).testBit d = true := by
            apply testBit_qrMask (by decide) (by decide) hdD
            obtain ⟨k, rfl⟩ := h3; rw [← hab, show a * (3 * k) + 1 = 3 * (a * k) + 1 by ring]; omega
          rw [Nat.testBit_land, testBit_mNot0m4 (by decide) hd1 hdD (hm.2.2.2.1 (hP a hPa)), hqr3]; rfl) hc.b1_odd_b
    · exact call_bkt31 P smallRawAll31No3 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw2 extra31_mem2 _ 1 1
        (fun p hp hp2 hlt => Or.inr (extra31_cov2 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h3 (heq ▸ Nat.dvd_of_mem_primeFactors hp))))
        (by decide) (one_dvd b) (pf_pow2_lt (k := 0) (by decide) (fun q hq => (extra31_mem2 q hq).2.1))
        ((rho_of_odd_no3 h2).1 h3) (mNot0m4_lt (by decide)) (mNot0m4_zero _)
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => testBit_mNot0m4 (by decide) hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.2.2.1 (hP a hPa))) hc.b1_odd_a
  | _ + 5 => dsimp only [bktNhi, bktD, bktK10, bktB_odd] at hNNhi hMD hK10 ⊢; exact odd1_of P smallRawAll17 _ (by decide) hY (by decide) extra17_mem1 hcov17 h2 hP (call_bkt17 P smallRawAll17 (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra17_pw1 extra17_mem1) hc.b2_odd

theorem exSet_2m4_le (P : ℕ → Prop) [DecidablePred P] {bid N b Y : ℕ}
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ bktNhi bid) (hY : 5 ≤ Y)
    (hMD : N * N + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ bktK10 bid * (Y + 1))
    (h2 : ¬ 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 4 = 2) :
    ((exSetPred P N b Y).card : ℝ) ≤ (bktB_2m4 bid : ℝ) := by
  have hcov31 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∈ smallRawAll31 := fun p hp hp2 hlt => extra31_cov1 p hlt (Nat.mem_primeFactors.mp hp).1 hp2
  have hcov17 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 17 → p ∈ smallRawAll17 := fun p hp hp2 hlt => extra17_cov1 p hlt (Nat.mem_primeFactors.mp hp).1 hp2
  match bid with
  | 0 => dsimp only [bktNhi, bktD, bktK10, bktB_2m4] at hNNhi hMD hK10 ⊢; exact odd2m4_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_flat P exPrimesA smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exA_pw_all extra31_mem1 exA_memE exA_covE (fun _ hp => pow2_le_1250k hp)) hc.bA_2m4
  | 1 => dsimp only [bktNhi, bktD, bktK10, bktB_2m4] at hNNhi hMD hK10 ⊢; exact odd2m4_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_flat P exPrimesB smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exB_pw_all extra31_mem1 exB_memE exB_covE (fun _ hp => pow2_le_2450k hp)) hc.bB_2m4
  | 2 => dsimp only [bktNhi, bktD, bktK10, bktB_2m4] at hNNhi hMD hK10 ⊢; exact odd2m4_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_flat P extraPrimes31 smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (Or.inr rfl) (by omega) hMD hK10 extra31_pw1 extra31_mem1 extra31_memE extra31_covE (fun p hp => pow3_le_34M (le_trans hp (by decide)))) hc.bC_2m4
  | 3 => dsimp only [bktNhi, bktD, bktK10, bktB_2m4] at hNNhi hMD hK10 ⊢; exact odd2m4_of P smallRawAll31 _ (by decide) hY (by decide) extra31_mem1 hcov31 h2 hP (call_bkt31 P smallRawAll31 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw1 extra31_mem1) hc.b0_2m4
  | 4 =>
    dsimp only [bktNhi, bktD, bktK10, bktB_2m4] at hNNhi hMD hK10 ⊢
    by_cases h3 : 3 ∣ b
    · exact call_bkt31 P smallRawAll31No3 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw2 extra31_mem2 _ 3 2
        (fun p hp hp2 hlt => if hp3 : p = 3 then Or.inl (by subst hp3; exact dvd_refl 3) else Or.inr (extra31_cov2 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 hp3))
        (by decide) h3 (fun p hp => by rw [(show Nat.Prime 3 by decide).primeFactors, mem_singleton] at hp; subst hp; exact ⟨by decide, by decide⟩)
        ((rho_of_odd_no3 h2).2 h3) (land_lt_two_pow_left (m2m4_lt (by decide))) (by rw [Nat.testBit_land, m2m4_zero, Bool.false_and])
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => by
          have hm := mod_of_sq_mul (by omega) hp_pr hab
          have hqr3 : (qrMask 8010 3).testBit d = true := by
            apply testBit_qrMask (by decide) (by decide) hdD
            obtain ⟨k, rfl⟩ := h3; rw [← hab, show a * (3 * k) + 1 = 3 * (a * k) + 1 by ring]; omega
          rw [Nat.testBit_land, testBit_m2m4 (by decide) hd1 hdD (hm.2.2.2.2.1 (hP a hPa)), hqr3]; rfl) hc.b1_2m4_b
    · exact call_bkt31 P smallRawAll31No3 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw2 extra31_mem2 _ 1 1
        (fun p hp hp2 hlt => Or.inr (extra31_cov2 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h3 (heq ▸ Nat.dvd_of_mem_primeFactors hp))))
        (by decide) (one_dvd b) (pf_pow2_lt (k := 0) (by decide) (fun q hq => (extra31_mem2 q hq).2.1))
        ((rho_of_odd_no3 h2).1 h3) (m2m4_lt (by decide)) (m2m4_zero _)
        (fun a _ hPa p hp hp_pr d hd1 hdD hab => testBit_m2m4 (by decide) hd1 hdD ((mod_of_sq_mul (by omega) hp_pr hab).2.2.2.2.1 (hP a hPa))) hc.b1_2m4_a
  | _ + 5 => dsimp only [bktNhi, bktD, bktK10, bktB_2m4] at hNNhi hMD hK10 ⊢; exact odd2m4_of P smallRawAll17 _ (by decide) hY (by decide) extra17_mem1 hcov17 h2 hP (call_bkt17 P smallRawAll17 (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra17_pw1 extra17_mem1) hc.b2_2m4

theorem exSet_odd5_le (P : ℕ → Prop) [DecidablePred P] {bid N b Y : ℕ}
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ bktNhi bid) (hY : 5 ≤ Y)
    (hMD : N * N + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ bktK10 bid * (Y + 1))
    (h2 : ¬ 2 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 4 ≠ 0)
    (r5 : ℕ) (_hr5 : r5 = 2 ∨ r5 = 3) (hPa5 : ∀ a, P a → a % 5 = r5) :
    ((exSetPred P N b Y).card : ℝ) ≤ (bktB_odd5 bid : ℝ) := by
  match bid with
  | 0 => dsimp only [bktNhi, bktD, bktK10, bktB_odd5] at hNNhi hMD hK10 ⊢; exact flat_odd5 P exPrimesA (by decide) (by decide) hb1 hbN hNNhi hY hMD hK10 exA_pw_no5 exA_memE exA_covE (fun _ hp => pow2_le_1250k hp) h2 hP r5 hPa5 hc.bA_o5_5 hc.bA_o5_14 hc.bA_o5_23 hc.bA_o5_0
  | 1 => dsimp only [bktNhi, bktD, bktK10, bktB_odd5] at hNNhi hMD hK10 ⊢; exact flat_odd5 P exPrimesB (by decide) (by decide) hb1 hbN hNNhi hY hMD hK10 exB_pw_no5 exB_memE exB_covE (fun _ hp => pow2_le_2450k hp) h2 hP r5 hPa5 hc.bB_o5_5 hc.bB_o5_14 hc.bB_o5_23 hc.bB_o5_0
  | 2 => exact exSet_odd_le hc P hb1 hbN hNNhi hY hMD hK10 h2 hP
  | 3 => exact exSet_odd_le hc P hb1 hbN hNNhi hY hMD hK10 h2 hP
  | 4 => exact exSet_odd_le hc P hb1 hbN hNNhi hY hMD hK10 h2 hP
  | _ + 5 => exact exSet_odd_le hc P hb1 hbN hNNhi hY hMD hK10 h2 hP

theorem exSet_ev23_le (P : ℕ → Prop) [DecidablePred P] {bid N b Y : ℕ}
    (hb1 : 1 ≤ b) (hbN : b ≤ N) (hNNhi : N ≤ bktNhi bid) (hY : 5 ≤ Y)
    (hMD : N * N + 1 ≤ bktD2 bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (N + 1) ≤ bktK10_2 bid * (Y + 1))
    (h2 : 2 ∣ b) (h5 : ¬ 5 ∣ b) (hP : ∀ a, P a → (a * b + 1) % 5 = 2) :
    ((exSetPred P N b Y).card : ℝ) ≤ (bktB_ev23 bid : ℝ) := by
  have hcov31 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 31 → p ∈ smallRawNo531 := fun p hp hp2 hlt =>
    extra31_cov3 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h5 (heq ▸ Nat.dvd_of_mem_primeFactors hp))
  have hcov17 : ∀ p ∈ b.primeFactors, p ≠ 2 → p < 17 → p ∈ smallRawNo517 := fun p hp hp2 hlt =>
    extra17_cov2 p hlt (Nat.mem_primeFactors.mp hp).1 hp2 (fun heq => h5 (heq ▸ Nat.dvd_of_mem_primeFactors hp))
  match bid with
  | 0 => dsimp only [bktNhi, bktD2, bktK10_2, bktB_ev23] at hNNhi hMD hK10 ⊢; exact v2_ev23_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 h2 hP (call_flat P exPrimesA smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exA_pw_no5 extra31_mem3 exA_memE exA_covE (fun _ hp => pow2_le_1250k hp)) hc.bA_ev23_1 hc.bA_ev23_2 hc.bA_ev23_3
  | 1 => dsimp only [bktNhi, bktD2, bktK10_2, bktB_ev23] at hNNhi hMD hK10 ⊢; exact v2_ev23_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 h2 hP (call_flat P exPrimesB smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (Or.inl rfl) (by omega) hMD hK10 exB_pw_no5 extra31_mem3 exB_memE exB_covE (fun _ hp => pow2_le_2450k hp)) hc.bB_ev23_1 hc.bB_ev23_2 hc.bB_ev23_3
  | 2 => dsimp only [bktNhi, bktD2, bktK10_2, bktB_ev23] at hNNhi hMD hK10 ⊢; exact v2_ev23_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 h2 hP (call_flat P extraPrimes31 smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (Or.inr rfl) (by omega) hMD hK10 extra31_pw3 extra31_mem3 extra31_memE extra31_covE (fun p hp => pow3_le_34M (le_trans hp (by decide)))) hc.bC_ev23_1 hc.bC_ev23_2 hc.bC_ev23_3
  | 3 => dsimp only [bktNhi, bktD2, bktK10_2, bktB_ev23] at hNNhi hMD hK10 ⊢; exact v2_ev23_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 h2 hP (call_bkt31 P smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw3 extra31_mem3) hc.b0_ev23_1 hc.b0_ev23_2 hc.b0_ev23_3
  | 4 => dsimp only [bktNhi, bktD2, bktK10_2, bktB_ev23] at hNNhi hMD hK10 ⊢; exact v2_ev23_of P smallRawNo531 _ (by decide) hY (by decide) extra31_mem3 hcov31 h2 hP (call_bkt31 P smallRawNo531 (by decide) (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra31_pw3 extra31_mem3) hc.b1_ev23_1 hc.b1_ev23_2 hc.b1_ev23_3
  | _ + 5 => dsimp only [bktNhi, bktD2, bktK10_2, bktB_ev23] at hNNhi hMD hK10 ⊢; exact v2_ev23_of P smallRawNo517 _ (by decide) hY (by decide) extra17_mem2 hcov17 h2 hP (call_bkt17 P smallRawNo517 (by decide) hb1 hbN hNNhi (by omega) hMD hK10 extra17_pw2 extra17_mem2) hc.b2_ev23_1 hc.b2_ev23_2 hc.b2_ev23_3

end BucketTailBounds

end QRPrune

namespace QRPrune

set_option maxHeartbeats 80000000 in
private theorem cert_bA_Ib :
    (forcePairList extraA1 fun ex => forcePairList smNo5A1 fun sm =>
      (forceNat (mMod5_23 1080) fun m0 => walkQRFlat 1250000 1250001 (330*330) 1083 1 31 ex sm m0 1 1) &&
      (forceNat (mMod5_23 1080 &&& mOdd 1080) fun m1 => walkQRFlat 1250000 1250001 (330*330) 1083 1 31 ex sm m1 2 1) &&
      (forceNat (mMod5_23 1080 &&& m1mod4 1080) fun m2 => walkQRFlat 1250000 1250001 (330*330) 1083 1 31 ex sm m2 4 2) &&
      (forceNat (mMod5_23 1080 &&& m1mod8 1080) fun m3 => walkQRFlat 1250000 1250001 (330*330) 1083 1 31 ex sm m3 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bA_ev :
    (forcePairList extraA1 fun ex => forcePairList smAllA1 fun sm =>
      (forceNat (mOdd 1080) fun m1 => walkQRFlat 1250000 1250001 (330*330) 1557 1 31 ex sm m1 2 1) &&
      (forceNat (m1mod4 1080) fun m2 => walkQRFlat 1250000 1250001 (330*330) 1557 1 31 ex sm m2 4 2) &&
      (forceNat (m1mod8 1080) fun m3 => walkQRFlat 1250000 1250001 (330*330) 1557 1 31 ex sm m3 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bA_odd :
    (forcePairList extraA1 fun ex => forcePairList smAllA1 fun sm =>
      (forceNat (mNot0m4 1080) fun m0 => walkQRFlat 1250000 1250001 (330*330) 1835 1 31 ex sm m0 1 1) &&
      (forceNat (m2m4 1080) fun m1 => walkQRFlat 1250000 1250001 (330*330) 630 1 31 ex sm m1 1 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bA_o5_a :
    (forcePairList extraA1 fun ex => forcePairList smNo5A1 fun sm =>
      (forceNat (mNot0m4 1080 &&& mMod5_14 1080) fun m0 => walkQRFlat 1250000 1250001 (330*330) 1533 1 31 ex sm m0 5 2) &&
      (forceNat (mNot0m4 1080 &&& mMod5_14 1080) fun m1 => walkQRFlat 1250000 1250001 (330*330) 1533 1 31 ex sm m1 1 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bA_o5_b :
    (forcePairList extraA1 fun ex => forcePairList smNo5A1 fun sm =>
      (forceNat (mNot0m4 1080 &&& mMod5_23 1080) fun m0 => walkQRFlat 1250000 1250001 (330*330) 1533 1 31 ex sm m0 1 1) &&
      (forceNat (mNot0m4 1080 &&& mMod5_0 1080) fun m1 => walkQRFlat 1250000 1250001 (330*330) 1533 1 31 ex sm m1 1 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bA_ev23 :
    (forcePairList extraA2 fun ex => forcePairList smNo5A2 fun sm =>
      (forceNat (mOddMod5_23 2900) fun m1 => walkQRFlat 1250000 1250001 (540*540) 1312 1 31 ex sm m1 2 1) &&
      (forceNat (mMod5_23 2900 &&& m1mod4 2900) fun m2 => walkQRFlat 1250000 1250001 (540*540) 1312 1 31 ex sm m2 4 2) &&
      (forceNat (mMod5_23 2900 &&& m1mod8 2900) fun m3 => walkQRFlat 1250000 1250001 (540*540) 1312 1 31 ex sm m3 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_Ib_a :
    (forcePairList extraB1 fun ex => forcePairList smNo5B1 fun sm =>
      (forceNat (mMod5_23 1750) fun m0 => walkQRFlat 2450000 2450001 (420*420) 1670 1 31 ex sm m0 1 1) &&
      (forceNat (mMod5_23 1750 &&& mOdd 1750) fun m1 => walkQRFlat 2450000 2450001 (420*420) 1670 1 31 ex sm m1 2 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_Ib_b :
    (forcePairList extraB1 fun ex => forcePairList smNo5B1 fun sm =>
      (forceNat (mMod5_23 1750 &&& m1mod4 1750) fun m2 => walkQRFlat 2450000 2450001 (420*420) 1670 1 31 ex sm m2 4 2) &&
      (forceNat (mMod5_23 1750 &&& m1mod8 1750) fun m3 => walkQRFlat 2450000 2450001 (420*420) 1670 1 31 ex sm m3 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_ev :
    (forcePairList extraB1 fun ex => forcePairList smAllB1 fun sm =>
      (forceNat (mOdd 1750) fun m1 => walkQRFlat 2450000 2450001 (420*420) 2373 1 31 ex sm m1 2 1) &&
      (forceNat (m1mod4 1750) fun m2 => walkQRFlat 2450000 2450001 (420*420) 2373 1 31 ex sm m2 4 2) &&
      (forceNat (m1mod8 1750) fun m3 => walkQRFlat 2450000 2450001 (420*420) 2373 1 31 ex sm m3 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_odd :
    (forcePairList extraB1 fun ex => forcePairList smAllB1 fun sm =>
      forceNat (mNot0m4 1750) fun m0 => walkQRFlat 2450000 2450001 (420*420) 2966 1 31 ex sm m0 1 1) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_2m4 :
    (forcePairList extraB1 fun ex => forcePairList smAllB1 fun sm =>
      forceNat (m2m4 1750) fun m0 => walkQRFlat 2450000 2450001 (420*420) 999 1 31 ex sm m0 1 1) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_o5_a :
    (forcePairList extraB1 fun ex => forcePairList smNo5B1 fun sm =>
      (forceNat (mNot0m4 1750 &&& mMod5_14 1750) fun m0 => walkQRFlat 2450000 2450001 (420*420) 2451 1 31 ex sm m0 5 2) &&
      (forceNat (mNot0m4 1750 &&& mMod5_14 1750) fun m1 => walkQRFlat 2450000 2450001 (420*420) 2451 1 31 ex sm m1 1 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_o5_b :
    (forcePairList extraB1 fun ex => forcePairList smNo5B1 fun sm =>
      (forceNat (mNot0m4 1750 &&& mMod5_23 1750) fun m0 => walkQRFlat 2450000 2450001 (420*420) 2451 1 31 ex sm m0 1 1) &&
      (forceNat (mNot0m4 1750 &&& mMod5_0 1750) fun m1 => walkQRFlat 2450000 2450001 (420*420) 2451 1 31 ex sm m1 1 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bB_ev23 :
    (forcePairList extraB2 fun ex => forcePairList smNo5B2 fun sm =>
      (forceNat (mOddMod5_23 4200) fun m1 => walkQRFlat 2450000 2450001 (650*650) 1859 1 31 ex sm m1 2 1) &&
      (forceNat (mMod5_23 4200 &&& m1mod4 4200) fun m2 => walkQRFlat 2450000 2450001 (650*650) 1859 1 31 ex sm m2 4 2) &&
      (forceNat (mMod5_23 4200 &&& m1mod8 4200) fun m3 => walkQRFlat 2450000 2450001 (650*650) 1859 1 31 ex sm m3 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bC_no5 :
    (forcePairList extraC fun ex => forcePairList smNo5C fun sm =>
      (forceNat (mMod5_23 2500) fun m0 => walkQRFlat 3650000 3650001 (505*505) 4222 2 31 ex sm m0 1 1) &&
      (forceNat (mMod5_23 2500 &&& mOdd 2500) fun m1 => walkQRFlat 3650000 3650001 (505*505) 4222 2 31 ex sm m1 2 1) &&
      (forceNat (mMod5_23 2500 &&& m1mod4 2500) fun m2 => walkQRFlat 3650000 3650001 (505*505) 4222 2 31 ex sm m2 4 2) &&
      (forceNat (mMod5_23 2500 &&& m1mod8 2500) fun m3 => walkQRFlat 3650000 3650001 (505*505) 4222 2 31 ex sm m3 8 4) &&
      (forceNat (mOddMod5_23 2500) fun m4 => walkQRFlat 3650000 3650001 (505*505) 2127 2 31 ex sm m4 2 1) &&
      (forceNat (mMod5_23 2500 &&& m1mod4 2500) fun m5 => walkQRFlat 3650000 3650001 (505*505) 2127 2 31 ex sm m5 4 2) &&
      (forceNat (mMod5_23 2500 &&& m1mod8 2500) fun m6 => walkQRFlat 3650000 3650001 (505*505) 2127 2 31 ex sm m6 8 4)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_bC_all :
    (forcePairList extraC fun ex => forcePairList smAllC fun sm =>
      (forceNat (mOdd 2500) fun m1 => walkQRFlat 3650000 3650001 (505*505) 5309 2 31 ex sm m1 2 1) &&
      (forceNat (m1mod4 2500) fun m2 => walkQRFlat 3650000 3650001 (505*505) 5309 2 31 ex sm m2 4 2) &&
      (forceNat (m1mod8 2500) fun m3 => walkQRFlat 3650000 3650001 (505*505) 5309 2 31 ex sm m3 8 4) &&
      (forceNat (mNot0m4 2500) fun m4 => walkQRFlat 3650000 3650001 (505*505) 7915 2 31 ex sm m4 1 1) &&
      (forceNat (m2m4 2500) fun m5 => walkQRFlat 3650000 3650001 (505*505) 2639 2 31 ex sm m5 1 1)) = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_Ib_0 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_Ib_1 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& mOdd 5500) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_Ib_2 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod4 5500) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_Ib_3 : walkQR 10000000 10000001 (745*745) 9142 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod8 5500) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_ev_1 : walkQR 10000000 10000001 (745*745) 11483 2 31 extra5500 smallAll5500 (mOdd 5500) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_ev_2 : walkQR 10000000 10000001 (745*745) 11483 2 31 extra5500 smallAll5500 (m1mod4 5500) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_ev_3 : walkQR 10000000 10000001 (745*745) 11483 2 31 extra5500 smallAll5500 (m1mod8 5500) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_odd : walkQR 10000000 10000001 (745*745) 17139 2 31 extra5500 smallAll5500 (mNot0m4 5500) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_2m4 : walkQR 10000000 10000001 (745*745) 5713 2 31 extra5500 smallAll5500 (m2m4 5500) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_ev23_1 : walkQR 10000000 10000001 (745*745) 4571 2 31 extra5500 smallNo55500 (mOddMod5_23 5500) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_ev23_2 : walkQR 10000000 10000001 (745*745) 4571 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod4 5500) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b0_ev23_3 : walkQR 10000000 10000001 (745*745) 4571 2 31 extra5500 smallNo55500 (mMod5_23 5500 &&& m1mod8 5500) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_Ib_0 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_Ib_1 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& mOdd 8010) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_Ib_2 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod4 8010) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_Ib_3 : walkQR 34000000 34000001 (895*895) 13331 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod8 8010) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_ev_1 : walkQR 34000000 34000001 (895*895) 16773 2 31 extra8010 smallAll8010 (mOdd 8010) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_ev_2 : walkQR 34000000 34000001 (895*895) 16773 2 31 extra8010 smallAll8010 (m1mod4 8010) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_ev_3 : walkQR 34000000 34000001 (895*895) 16773 2 31 extra8010 smallAll8010 (m1mod8 8010) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_odd_a : walkQR 34000000 34000001 (895*895) 24968 2 31 extra8010 smallAll8010No3 (mNot0m4 8010) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_odd_b : walkQR 34000000 34000001 (895*895) 24968 2 31 extra8010 smallAll8010No3 (mNot0m4 8010 &&& qrMask 8010 3) 3 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_2m4_a : walkQR 34000000 34000001 (895*895) 8337 2 31 extra8010 smallAll8010No3 (m2m4 8010) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_2m4_b : walkQR 34000000 34000001 (895*895) 8337 2 31 extra8010 smallAll8010No3 (m2m4 8010 &&& qrMask 8010 3) 3 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_ev23_1 : walkQR 34000000 34000001 (895*895) 6720 2 31 extra8010 smallNo58010 (mOddMod5_23 8010) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_ev23_2 : walkQR 34000000 34000001 (895*895) 6720 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod4 8010) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b1_ev23_3 : walkQR 34000000 34000001 (895*895) 6720 2 31 extra8010 smallNo58010 (mMod5_23 8010 &&& m1mod8 8010) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_Ib_0 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_Ib_1 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& mOdd 9320) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_Ib_2 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod4 9320) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_Ib_3 : walkQR 160000000 160000001 (965*965) 30644 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod8 9320) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_ev_1 : walkQR 160000000 160000001 (965*965) 49921 3 17 extra9320 smallAll9320 (mOdd 9320) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_ev_2 : walkQR 160000000 160000001 (965*965) 49921 3 17 extra9320 smallAll9320 (m1mod4 9320) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_ev_3 : walkQR 160000000 160000001 (965*965) 49921 3 17 extra9320 smallAll9320 (m1mod8 9320) 8 4 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_odd : walkQR 160000000 160000001 (965*965) 57454 3 17 extra9320 smallAll9320 (mNot0m4 9320) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_2m4 : walkQR 160000000 160000001 (965*965) 19152 3 17 extra9320 smallAll9320 (m2m4 9320) 1 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_ev23_1 : walkQR 160000000 160000001 (965*965) 15323 3 17 extra9320 smallNo59320 (mOddMod5_23 9320) 2 1 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_ev23_2 : walkQR 160000000 160000001 (965*965) 15323 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod4 9320) 4 2 = true := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_b2_ev23_3 : walkQR 160000000 160000001 (965*965) 15323 3 17 extra9320 smallNo59320 (mMod5_23 9320 &&& m1mod8 9320) 8 4 = true := by decide +kernel

private lemma unpack_fpl2 {L1 L2 : List (ℕ × ℕ)} {f : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool}
    (h : (forcePairList L1 fun ex => forcePairList L2 fun sm => f ex sm) = true) :
    f L1 L2 = true := by
  simpa only [forcePairList_eq] using h

theorem bucketCerts : BucketCerts := by
  have hA_Ib := unpack_fpl2 cert_bA_Ib; simp only [forceNat_eq, Bool.and_eq_true] at hA_Ib
  have hA_ev := unpack_fpl2 cert_bA_ev; simp only [forceNat_eq, Bool.and_eq_true] at hA_ev
  have hA_odd := unpack_fpl2 cert_bA_odd; simp only [forceNat_eq, Bool.and_eq_true] at hA_odd
  have hA_o5a := unpack_fpl2 cert_bA_o5_a; simp only [forceNat_eq, Bool.and_eq_true] at hA_o5a
  have hA_o5b := unpack_fpl2 cert_bA_o5_b; simp only [forceNat_eq, Bool.and_eq_true] at hA_o5b
  have hA_ev23 := unpack_fpl2 cert_bA_ev23; simp only [forceNat_eq, Bool.and_eq_true] at hA_ev23
  have hB_Iba := unpack_fpl2 cert_bB_Ib_a; simp only [forceNat_eq, Bool.and_eq_true] at hB_Iba
  have hB_Ibb := unpack_fpl2 cert_bB_Ib_b; simp only [forceNat_eq, Bool.and_eq_true] at hB_Ibb
  have hB_ev := unpack_fpl2 cert_bB_ev; simp only [forceNat_eq, Bool.and_eq_true] at hB_ev
  have hB_odd := unpack_fpl2 cert_bB_odd; simp only [forceNat_eq] at hB_odd
  have hB_2m4 := unpack_fpl2 cert_bB_2m4; simp only [forceNat_eq] at hB_2m4
  have hB_o5a := unpack_fpl2 cert_bB_o5_a; simp only [forceNat_eq, Bool.and_eq_true] at hB_o5a
  have hB_o5b := unpack_fpl2 cert_bB_o5_b; simp only [forceNat_eq, Bool.and_eq_true] at hB_o5b
  have hB_ev23 := unpack_fpl2 cert_bB_ev23; simp only [forceNat_eq, Bool.and_eq_true] at hB_ev23
  have hC_no5 := unpack_fpl2 cert_bC_no5; simp only [forceNat_eq, Bool.and_eq_true] at hC_no5
  have hC_all := unpack_fpl2 cert_bC_all; simp only [forceNat_eq, Bool.and_eq_true] at hC_all
  exact {
    bA_Ib_0 := hA_Ib.1.1.1, bA_Ib_1 := hA_Ib.1.1.2, bA_Ib_2 := hA_Ib.1.2, bA_Ib_3 := hA_Ib.2,
    bA_ev_1 := hA_ev.1.1, bA_ev_2 := hA_ev.1.2, bA_ev_3 := hA_ev.2,
    bA_odd := hA_odd.1, bA_2m4 := hA_odd.2,
    bA_o5_5 := hA_o5a.1, bA_o5_14 := hA_o5a.2, bA_o5_23 := hA_o5b.1, bA_o5_0 := hA_o5b.2,
    bA_ev23_1 := hA_ev23.1.1, bA_ev23_2 := hA_ev23.1.2, bA_ev23_3 := hA_ev23.2,
    bB_Ib_0 := hB_Iba.1, bB_Ib_1 := hB_Iba.2, bB_Ib_2 := hB_Ibb.1, bB_Ib_3 := hB_Ibb.2,
    bB_ev_1 := hB_ev.1.1, bB_ev_2 := hB_ev.1.2, bB_ev_3 := hB_ev.2,
    bB_odd := hB_odd, bB_2m4 := hB_2m4,
    bB_o5_5 := hB_o5a.1, bB_o5_14 := hB_o5a.2, bB_o5_23 := hB_o5b.1, bB_o5_0 := hB_o5b.2,
    bB_ev23_1 := hB_ev23.1.1, bB_ev23_2 := hB_ev23.1.2, bB_ev23_3 := hB_ev23.2,
    bC_Ib_0 := hC_no5.1.1.1.1.1.1, bC_Ib_1 := hC_no5.1.1.1.1.1.2, bC_Ib_2 := hC_no5.1.1.1.1.2, bC_Ib_3 := hC_no5.1.1.1.2,
    bC_ev_1 := hC_all.1.1.1.1, bC_ev_2 := hC_all.1.1.1.2, bC_ev_3 := hC_all.1.1.2,
    bC_odd := hC_all.1.2, bC_2m4 := hC_all.2,
    bC_ev23_1 := hC_no5.1.1.2, bC_ev23_2 := hC_no5.1.2, bC_ev23_3 := hC_no5.2,
    b0_Ib_0 := cert_b0_Ib_0, b0_Ib_1 := cert_b0_Ib_1, b0_Ib_2 := cert_b0_Ib_2, b0_Ib_3 := cert_b0_Ib_3,
    b0_ev_1 := cert_b0_ev_1, b0_ev_2 := cert_b0_ev_2, b0_ev_3 := cert_b0_ev_3,
    b0_odd := cert_b0_odd, b0_2m4 := cert_b0_2m4,
    b0_ev23_1 := cert_b0_ev23_1, b0_ev23_2 := cert_b0_ev23_2, b0_ev23_3 := cert_b0_ev23_3,
    b1_Ib_0 := cert_b1_Ib_0, b1_Ib_1 := cert_b1_Ib_1, b1_Ib_2 := cert_b1_Ib_2, b1_Ib_3 := cert_b1_Ib_3,
    b1_ev_1 := cert_b1_ev_1, b1_ev_2 := cert_b1_ev_2, b1_ev_3 := cert_b1_ev_3,
    b1_odd_a := cert_b1_odd_a, b1_odd_b := cert_b1_odd_b, b1_2m4_a := cert_b1_2m4_a, b1_2m4_b := cert_b1_2m4_b,
    b1_ev23_1 := cert_b1_ev23_1, b1_ev23_2 := cert_b1_ev23_2, b1_ev23_3 := cert_b1_ev23_3,
    b2_Ib_0 := cert_b2_Ib_0, b2_Ib_1 := cert_b2_Ib_1, b2_Ib_2 := cert_b2_Ib_2, b2_Ib_3 := cert_b2_Ib_3,
    b2_ev_1 := cert_b2_ev_1, b2_ev_2 := cert_b2_ev_2, b2_ev_3 := cert_b2_ev_3,
    b2_odd := cert_b2_odd, b2_2m4 := cert_b2_2m4,
    b2_ev23_1 := cert_b2_ev23_1, b2_ev23_2 := cert_b2_ev23_2, b2_ev23_3 := cert_b2_ev23_3
  }

end QRPrune

namespace PrimeTab90

open Finset

-- =========================================================================
-- Part 2A: Fast odd-stepping prime & Chebyshev theta table up to PM = 90000
-- =========================================================================

def forceNat {α : Type} (n : Nat) (f : Nat → α) : α :=
  match n with | 0 => f 0 | k + 1 => f (Nat.add k 1)

lemma forceNat_eq {α : Type} (n : Nat) (f : Nat → α) : forceNat n f = f n := by
  cases n <;> rfl

def KS : Nat := 1000000000000000000000000000000
def ceilK (p : Nat) : Nat := (KS + p * p - 1) / (p * p)

def smallP293 : List Nat :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181,
   191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
   281, 283, 293]

def noDivBy (n : Nat) : List Nat → Bool
  | [] => true
  | p :: ps =>
    if Nat.blt n (p * p) then true
    else if Nat.beq (n % p) 0 then false
    else noDivBy n ps

def isPrimeOdd (n : Nat) : Bool :=
  if Nat.blt n 3 then false
  else if Nat.beq (n % 3) 0 then Nat.beq n 3
  else if Nat.beq (n % 5) 0 then Nat.beq n 5
  else if Nat.beq (n % 7) 0 then Nat.beq n 7
  else noDivBy n smallP293

def isPrimeFast (n : Nat) : Bool :=
  if Nat.beq (n % 2) 0 then Nat.beq n 2 else isPrimeOdd n

def isU1Fast (n : Nat) : Bool :=
  isPrimeFast n && Nat.beq (n % 4) 1 && Nat.ble 13 n

def log2Fast (p : Nat) : Nat :=
  if Nat.blt p 256 then
    if Nat.blt p 16 then
      (if Nat.blt p 4 then (if Nat.blt p 2 then 0 else 1) else (if Nat.blt p 8 then 2 else 3))
    else
      (if Nat.blt p 64 then (if Nat.blt p 32 then 4 else 5) else (if Nat.blt p 128 then 6 else 7))
  else
    if Nat.blt p 4096 then
      (if Nat.blt p 1024 then (if Nat.blt p 512 then 8 else 9) else (if Nat.blt p 2048 then 10 else 11))
    else
      (if Nat.blt p 16384 then (if Nat.blt p 8192 then 12 else 13)
       else (if Nat.blt p 32768 then 14 else (if Nat.blt p 65536 then 15 else 16)))

def logLoScaled (p : Nat) : Nat :=
  if Nat.blt p 4 then 0
  else forceNat (log2Fast p) fun k => k * 693147 + ((64 * (p - (1 <<< k))) / p) * 15625

structure PSt where
  cp : Nat
  cu : Nat
  fp : Nat
  fu : Nat
  th : Nat
  deriving BEq, DecidableEq

def forcePSt {α : Type} (s : PSt) (f : PSt → α) : α :=
  match s with | ⟨cp, cu, fp, fu, th⟩ => f ⟨cp, cu, fp, fu, th⟩

lemma forcePSt_eq {α : Type} (s : PSt) (f : PSt → α) : forcePSt s f = f s := by
  cases s; rfl

def stepOdd (n : Nat) (s : PSt) : PSt :=
  if isPrimeOdd n then
    match s with
    | ⟨cp, cu, fp, fu, th⟩ =>
      forceNat (ceilK n) fun c =>
      forceNat (cp + 1) fun cp' =>
      forceNat (fp + c) fun fp' =>
      forceNat (th + logLoScaled n) fun th' =>
      if Nat.beq (n % 4) 1 && Nat.ble 13 n then
        forceNat (cu + 1) fun cu' =>
        forceNat (fu + c) fun fu' =>
        ⟨cp', cu', fp', fu', th'⟩
      else ⟨cp', cu, fp', fu, th'⟩
  else s

def stepSt (n : Nat) (s : PSt) : PSt :=
  if Nat.beq (n % 2) 0 then
    if Nat.beq n 2 then
      match s with | ⟨cp, cu, fp, fu, th⟩ => ⟨cp + 1, cu, fp + ceilK 2, fu, th⟩
    else s
  else stepOdd n s

def advanceEven : Nat → Nat → PSt → PSt
  | 0, _, s => s
  | k + 1, n, s =>
    forceNat (n + 1) fun n1 =>
    forcePSt (stepOdd n1 s) fun s' =>
    forceNat (n + 2) fun n2 =>
    advanceEven k n2 s'

def advanceFrom (lo hi : Nat) (s : PSt) : PSt :=
  if Nat.ble hi lo then s
  else if Nat.beq (lo % 2) 1 then
    forceNat (lo + 1) fun lo1 =>
    forceNat ((hi - lo1) / 2) fun half =>
    forcePSt (advanceEven half lo1 s) fun s1 =>
    if Nat.beq ((hi - lo1) % 2) 1 then stepOdd hi s1 else s1
  else
    forceNat ((hi - lo) / 2) fun half =>
    forcePSt (advanceEven half lo s) fun s1 =>
    if Nat.beq ((hi - lo) % 2) 1 then stepOdd hi s1 else s1

def evalChunk : List Nat → Nat → PSt → List (Nat × PSt)
  | [], _, _ => []
  | x :: xs, n, s =>
    forcePSt (advanceFrom n x s) fun s' =>
    (x, s') :: evalChunk xs x s'

def stAt : Nat → PSt
  | 0 => ⟨0, 0, 0, 0, 0⟩
  | n + 1 => stepSt (n + 1) (stAt n)

def lookD (tab : List (Nat × PSt)) (x : Nat) : PSt :=
  match tab.find? (fun e => e.1 == x) with
  | some e => e.2
  | none => stAt x

def expChunk0 : List (Nat × PSt) := [(17, ⟨7, 2, 439161104562104945804291441356, 9377367375770356872299911960, 11000933⟩), (29, ⟨10, 3, 445010607474932733300153414560, 10566428017863103602383146205, 20209322⟩), (53, ⟨16, 6, 448726059373927121408573117128, 12247770781408912968226219872, 42076210⟩), (150, ⟨35, 15, 451141255301694234732265375981, 13295530748487312946946315809, 127371887⟩), (180, ⟨41, 17, 451363799325388678960530776198, 13369512755000052895038350592, 157749686⟩), (200, ⟨46, 20, 451499600418268035271234293801, 13452650431011593660122936438, 183634831⟩), (250, ⟨53, 23, 451633790284650617058486579236, 13507356752191015433892164106, 220630284⟩), (1049, ⟨176, 84, 452128022324520878156179645928, 13754693412573487794448496650, 995290611⟩), (1119, ⟨187, 90, 452137367036020073504298305182, 13759739412966253684525701814, 1072068031⟩), (1265, ⟨205, 100, 452150013555036733655725313378, 13766700460636691084100452141, 1199256366⟩), (1415, ⟨223, 109, 452160267261827770042970269055, 13771772234596684821834719813, 1327975951⟩), (1484, ⟨235, 113, 452165980550840726208767145417, 13773678500345711530349929653, 1414575466⟩), (1566, ⟨246, 117, 452170736098970676821181166249, 13775409554748384196179029787, 1494306011⟩), (1582, ⟨249, 117, 452171949613854178376761256974, 13775409554748384196179029787, 1516131671⟩), (1733, ⟨270, 130, 452179638809572248818385141558, 13780148465089404597280307365, 1669505041⟩), (1789, ⟨278, 134, 452182201826441469103743073245, 13781432926757838384761559494, 1728269301⟩), (1911, ⟨292, 140, 452186252700530107667488214132, 13783155817912774236947875544, 1831497381⟩), (2000, ⟨303, 146, 452189106009569515775438624162, 13784719359983660551765345707, 1912946676⟩), (2110, ⟨317, 152, 452192428087423909252460618197, 13786138998939882342629939226, 2018516807⟩), (2214, ⟨330, 159, 452195228194930559686268259492, 13787654783917288061556090745, 2118152453⟩), (2409, ⟨357, 174, 452200269044609462430643013889, 13790454039312369353809774380, 2326907737⟩), (2450, ⟨363, 177, 452201285796859498412393458710, 13790961424222503983252675688, 2373546064⟩), (2702, ⟨393, 191, 452205753517416860226568509783, 13793040964570496134412794228, 2608347074⟩), (2757, ⟨402, 196, 452206962897162913340514860834, 13793708473818247880099208400, 2679140502⟩), (2984, ⟨429, 210, 452210245099294279884959390907, 13795412848782469624042233075, 2892520786⟩), (3115, ⟨443, 217, 452211752875394506350994186818, 13796162993985124304728662211, 3003749799⟩), (3406, ⟨478, 233, 452215042909308233585512945125, 13797677080428641720906371785, 3283361394⟩), (3742, ⟨522, 255, 452218485698786708253290849523, 13799404941406306331422869941, 3637266417⟩), (3899, ⟨539, 265, 452219648687211483960492657591, 13800087859113818869653864499, 3774650531⟩), (4405, ⟨599, 294, 452223160526292153004139727351, 13801759949172052464934914075, 4269262696⟩), (4691, ⟨634, 310, 452224850810323299900992897485, 13802536273233747451358536568, 4563571936⟩), (5292, ⟨701, 343, 452227547111080117795931983953, 13803862188309188085240736508, 5132315249⟩), (5831, ⟨765, 374, 452229619585902312237974603168, 13804863001449922602342748298, 5680949020⟩), (6634, ⟨855, 419, 452231954503749303189730823117, 13806025408730796210024412734, 6459516530⟩), (7746, ⟨982, 483, 452234426176267675787038314630, 13807271380748559092921189630, 7569356933⟩), (8247, ⟨1035, 512, 452235253426659169535324867211, 13807726607670972675456087880, 8037003579⟩), (10000, ⟨1229, 608, 452237604339950325970565054317, 13808895351499221636680411994, 9802917188⟩)]
def expChunk1 : List (Nat × PSt) := [(10955, ⟨1330, 655, 452238527905927489728978265134, 13809325157863833102537141075, 10734112949⟩), (12650, ⟨1511, 747, 452239827636660194148398969949, 13809981742401104458427828088, 12419228465⟩), (14143, ⟨1664, 822, 452240684096178365403017197662, 13810402156768093490471838847, 13855944723⟩), (17889, ⟨2049, 1009, 452242211037850941242657237857, 13811146913587970153869897544, 17540924361⟩), (20000, ⟨2262, 1124, 452242807186092735905225738029, 13811468870362547399576279751, 19634779340⟩)]
def expChunk2 : List (Nat × PSt) := [(20500, ⟨2313, 1150, 452242931675051823393628827311, 13811532349695463000404628861, 20138951923⟩), (22000, ⟨2464, 1222, 452243266202226836103375163754, 13811691489141387875482154633, 21637670931⟩), (23300, ⟨2598, 1287, 452243527736822136972683427458, 13811818091396851528119027168, 22973842828⟩), (24800, ⟨2743, 1362, 452243779051767218972671304418, 13811948281639269346898690488, 24425978113⟩), (25000, ⟨2762, 1371, 452243809678903153502783192399, 13811962801309882202459522505, 24616667715⟩), (28000, ⟨3055, 1521, 452244228162873603180160069297, 13812177746858107022774692637, 27569487959⟩), (30000, ⟨3245, 1610, 452244454756841274272283228171, 13812283822125372122401777899, 29494243354⟩)]
def expChunk3 : List (Nat × PSt) := [(31000, ⟨3340, 1662, 452244556934078983100163485590, 13812339672654082290363798627, 30459425739⟩), (32000, ⟨3432, 1704, 452244649893522422634924298505, 13812382104454142623416730678, 31395558450⟩), (33500, ⟨3586, 1780, 452244793730671646475381370526, 13812453124519234534478745212, 32980385635⟩), (34000, ⟨3638, 1809, 452244839431350892912240337672, 13812478622967483959590098414, 33522102795⟩), (38000, ⟨4017, 1994, 452245132535334954496474405698, 13812621384551727736926734645, 37493362240⟩), (38100, ⟨4023, 1996, 452245136679478455228419225435, 13812622765157433961573311621, 37556495470⟩), (38300, ⟨4042, 2007, 452245149693757933174963304850, 13812630302258019156489043501, 37756682990⟩), (40000, ⟨4203, 2084, 452245254727414275174883776072, 13812680625428356264611599351, 39455664245⟩)]
def expChunk4 : List (Nat × PSt) := [(44000, ⟨4579, 2273, 452245468372708952458842302261, 13812787795152778065399596379, 43444497700⟩), (46000, ⟨4761, 2366, 452245558388225209765696478509, 13812833770415614264493301819, 45384789010⟩), (47900, ⟨4935, 2453, 452245637320898160157528357029, 13812873163242535879297937971, 47245027680⟩), (50000, ⟨5133, 2548, 452245719942365446801073107524, 13812912857032269209818243378, 49367518020⟩)]
def expChunk5 : List (Nat × PSt) := [(54000, ⟨5500, 2736, 452245855844935209336026817664, 13812982362302663761933992149, 53316229755⟩), (58600, ⟨5929, 2954, 452245991312771583683730434456, 13813051251189778868374052242, 57952552575⟩), (60000, ⟨6057, 3017, 452246027736153459143499447204, 13813069188268532905766485731, 59339504190⟩)]
def expChunk6 : List (Nat × PSt) := [(60200, ⟨6076, 3029, 452246032997010559480889880446, 13813072512222791076507007045, 59545660460⟩), (64000, ⟨6413, 3194, 452246120358994146737226173309, 13813115288316477222237701952, 63206143545⟩), (70000, ⟨6935, 3448, 452246236964195293126746435380, 13813172080434592275306013329, 68977766326⟩)]
def expChunk7 : List (Nat × PSt) := [(72000, ⟨7128, 3548, 452246275256808238235792434330, 13813191927180493241518948563, 71131641762⟩), (73200, ⟨7234, 3603, 452246295369519106404544843142, 13813202359157812987092940909, 72316687824⟩), (78000, ⟨7662, 3811, 452246370280109375185028787202, 13813238779444580907246222381, 77116889730⟩), (78500, ⟨7702, 3830, 452246376814296999850761860457, 13813241884527320780914919147, 77566753810⟩), (80000, ⟨7837, 3902, 452246398299672082759802102365, 13813253344584662065544015492, 79086341955⟩)]
def expChunk8 : List (Nat × PSt) := [(84000, ⟨8190, 4082, 452246450872218125567851589944, 13813280135925767603881344623, 83068986211⟩), (90000, ⟨8713, 4347, 452246520040977721788647079107, 13813315153851548691070237582, 88994334057⟩)]

def tab90 : List (Nat × PSt) :=
  (0, ⟨0, 0, 0, 0, 0⟩) :: (2, ⟨1, 0, 250000000000000000000000000000, 0, 0⟩) ::
  (expChunk0 ++ expChunk1 ++ expChunk2 ++ expChunk3 ++ expChunk4 ++ expChunk5 ++ expChunk6 ++ expChunk7 ++ expChunk8)

def gcdF : Nat → Nat → Nat → Nat
  | 0, a, _ => a
  | f + 1, a, b => cond (Nat.beq b 0) a (gcdF f b (a % b))

def selL : List (Nat × Int) := [(1, 10000), (3, -8986), (5, -8180), (7, -7586), (11, -7108), (13, -6800), (15, 7031), (17, -6198), (19, -6157), (21, 6563), (23, -5566), (29, -5514), (31, -5502), (33, 6493), (35, 6076), (37, -4996), (39, 5642), (41, -4983), (43, -4977), (47, -4967), (51, 4427), (53, -4247), (55, 5729), (57, 4398), (59, -4239), (61, -4236), (65, 5642), (67, -4230), (69, 4356), (71, -4226), (73, -4225), (77, 5347), (79, -4220), (83, -4218), (85, 3689), (87, 4316), (89, -2809), (91, 3511), (93, 4306), (95, 3665), (97, -2807), (101, -2806), (103, -2805), (105, -6076), (107, -2804), (109, -2804), (111, 4282), (113, -2803), (115, 3630), (119, 3443), (123, 4271), (127, -2800), (129, 4266), (131, -2799), (133, 3421), (137, -2798), (139, -2798), (141, 4257), (143, 3310), (145, 3596), (149, -2797), (151, -2796), (155, 3588), (157, -2796), (159, 4247), (161, 3388), (163, -2795), (165, -5729), (167, -2795), (173, -2794), (177, 4239), (179, -2793), (181, -2793), (183, 4236), (185, 3569), (187, 3247), (191, -2792), (193, -2792), (195, -5642), (197, -2792), (199, -2792), (201, 4230), (203, 3357), (205, 3559), (209, 3225), (211, -2791), (213, 4226), (215, 3555), (217, 3349), (219, 4225), (221, 3197), (223, -2790), (227, -2790), (229, -2790), (231, -5347), (233, -2790), (235, 3548), (237, 4220), (239, -2789), (241, -2789), (247, 3176), (249, 4218)]
def selD (i : Nat) : Nat := (selL.getD i (1, 0)).1
def selW (i : Nat) : Int := (selL.getD i (1, 0)).2

def selTermC (i j : Nat) : Int :=
  let d1 := selD i
  let d2 := selD j
  let num : Int := selW i * selW j * (gcdF 250 d1 d2 : Int)
  let den : Int := (400000000 * d1 * d2 : Nat)
  (num * (100000000000000000000 : Int) + den - 1) / den

def selSumRow (f : Nat → Nat → Int) (i : Nat) : Nat → Int
  | 0 => 0
  | j + 1 => selSumRow f i j + f i j

def selSum2D (f : Nat → Nat → Int) : Nat → Nat → Int
  | 0, _ => 0
  | i + 1, m => selSum2D f i m + selSumRow f i m

structure Tab90Certs : Prop where
  c0 : evalChunk [17, 29, 53, 150, 180, 200, 250, 1049, 1119, 1265, 1415, 1484, 1566, 1582, 1733, 1789, 1911, 2000, 2110, 2214, 2409, 2450, 2702, 2757, 2984, 3115, 3406, 3742, 3899, 4405, 4691, 5292, 5831, 6634, 7746, 8247, 10000] 2 ⟨1, 0, 250000000000000000000000000000, 0, 0⟩ = expChunk0
  c1 : evalChunk [10955, 12650, 14143, 17889, 20000] 10000 ⟨1229, 608, 452237604339950325970565054317, 13808895351499221636680411994, 9802917188⟩ = expChunk1
  c2 : evalChunk [20500, 22000, 23300, 24800, 25000, 28000, 30000] 20000 ⟨2262, 1124, 452242807186092735905225738029, 13811468870362547399576279751, 19634779340⟩ = expChunk2
  c3 : evalChunk [31000, 32000, 33500, 34000, 38000, 38100, 38300, 40000] 30000 ⟨3245, 1610, 452244454756841274272283228171, 13812283822125372122401777899, 29494243354⟩ = expChunk3
  c4 : evalChunk [44000, 46000, 47900, 50000] 40000 ⟨4203, 2084, 452245254727414275174883776072, 13812680625428356264611599351, 39455664245⟩ = expChunk4
  c5 : evalChunk [54000, 58600, 60000] 50000 ⟨5133, 2548, 452245719942365446801073107524, 13812912857032269209818243378, 49367518020⟩ = expChunk5
  c6 : evalChunk [60200, 64000, 70000] 60000 ⟨6057, 3017, 452246027736153459143499447204, 13813069188268532905766485731, 59339504190⟩ = expChunk6
  c7 : evalChunk [72000, 73200, 78000, 78500, 80000] 70000 ⟨6935, 3448, 452246236964195293126746435380, 13813172080434592275306013329, 68977766326⟩ = expChunk7
  c8 : evalChunk [84000, 90000] 80000 ⟨7837, 3902, 452246398299672082759802102365, 13813253344584662065544015492, 79086341955⟩ = expChunk8
  sel_main : selSum2D selTermC 102 102 ≤ 69446 * (100000000000000 : Int)
  sel_err : selSum2D (fun i j => (Int.natAbs (selW i * selW j) : Int)) 102 102 + 23 * 100000000 ≤ 1860 * 100000000

-- =========================================================================
-- Part 2B: Soundness of isPrimeFast, logLoScaled, stAt, tab90, theta(90000)
-- =========================================================================

def IsU1 (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p
instance : DecidablePred IsU1 := fun _ => inferInstanceAs (Decidable (_ ∧ _))

private lemma smallP293_ge2 : ∀ q ∈ smallP293, 2 ≤ q := by decide +kernel
private lemma smallP293_sorted : smallP293.Pairwise (· < ·) := by decide +kernel
private lemma smallP293_complete : ∀ q < 301, q.Prime → 11 ≤ q → q ∈ smallP293 := by decide +kernel

lemma noDivBy_true_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ L : List ℕ, (∀ q ∈ L, 2 ≤ q) → noDivBy n L = true := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons p ps ih =>
    intro hL
    simp only [noDivBy, Nat.blt_eq, Nat.beq_eq]
    split_ifs with hlt hd
    · rfl
    · exfalso
      have hp2 : 2 ≤ p := hL p (List.mem_cons_self ..)
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      rcases hn.eq_one_or_self_of_dvd p hdvd with rfl | rfl
      · omega
      · have h2n := hn.two_le; nlinarith
    · exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))

lemma isPrimeOdd_of_prime {n : ℕ} (hn : n.Prime) (hodd : n % 2 = 1) : isPrimeOdd n = true := by
  unfold isPrimeOdd
  simp only [Nat.blt_eq, Nat.beq_eq]
  have hn3 : 3 ≤ n := by have := hn.two_le; omega
  split_ifs with h1 h3 h5 h7
  · omega
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hn).mp (Nat.dvd_of_mod_eq_zero h3)
    exact Nat.beq_eq.mpr this.symm
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hn).mp (Nat.dvd_of_mod_eq_zero h5)
    exact Nat.beq_eq.mpr this.symm
  · have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hn).mp (Nat.dvd_of_mod_eq_zero h7)
    exact Nat.beq_eq.mpr this.symm
  · exact noDivBy_true_of_prime hn smallP293 smallP293_ge2

lemma isPrimeFast_of_prime {n : ℕ} (hn : n.Prime) : isPrimeFast n = true := by
  unfold isPrimeFast
  simp only [Nat.beq_eq]
  split_ifs with h2
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hn).mp (Nat.dvd_of_mod_eq_zero h2)
    exact Nat.beq_eq.mpr this.symm
  · exact isPrimeOdd_of_prime hn (by omega)

lemma isU1Fast_of_isU1 {n : ℕ} (hn : IsU1 n) : isU1Fast n = true := by
  unfold isU1Fast
  simp [isPrimeFast_of_prime hn.1, Nat.ble_eq, hn.2.1, hn.2.2]

lemma isPrimeFast_of_isU1Fast {n : ℕ} (h : isU1Fast n = true) : isPrimeFast n = true := by
  unfold isU1Fast at h; simp only [Bool.and_eq_true] at h; exact h.1.1

lemma noDivBy_not_dvd {n : ℕ} :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → noDivBy n L = true →
      ∀ q ∈ L, q * q ≤ n → ¬ q ∣ n := by
  intro L
  induction L with
  | nil => intro _ _ q hq; simp at hq
  | cons p ps ih =>
    intro hpw hnd q hq hq2
    rw [List.pairwise_cons] at hpw
    simp only [noDivBy, Nat.blt_eq, Nat.beq_eq] at hnd
    have hge : p * p ≤ n := by
      rcases List.mem_cons.mp hq with rfl | hqps
      · exact hq2
      · have hpq : p < q := hpw.1 q hqps
        have : p * p ≤ q * q := Nat.mul_le_mul hpq.le hpq.le
        omega
    have hnotlt : ¬ n < p * p := by omega
    rw [if_neg hnotlt] at hnd
    by_cases h0 : n % p = 0
    · rw [if_pos h0] at hnd; cases hnd
    · rw [if_neg h0] at hnd
      rcases List.mem_cons.mp hq with rfl | hqps
      · intro hdvd; exact h0 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih hpw.2 hnd q hqps hq2

lemma prime_of_isPrimeFast {n : ℕ} (hn : n ≤ 90000) (h : isPrimeFast n = true) : n.Prime := by
  unfold isPrimeFast at h
  simp only [Nat.beq_eq] at h
  by_cases h2 : n % 2 = 0
  · rw [if_pos h2] at h; have heq : n = 2 := Nat.beq_eq.mp h; subst heq; exact Nat.prime_two
  · rw [if_neg h2] at h
    unfold isPrimeOdd at h
    simp only [Nat.blt_eq, Nat.beq_eq] at h
    by_cases hlt3 : n < 3
    · rw [if_pos hlt3] at h; cases h
    · rw [if_neg hlt3] at h
      by_cases h3 : n % 3 = 0
      · rw [if_pos h3] at h; have heq : n = 3 := Nat.beq_eq.mp h; subst heq; decide
      · rw [if_neg h3] at h
        by_cases h5 : n % 5 = 0
        · rw [if_pos h5] at h; have heq : n = 5 := Nat.beq_eq.mp h; subst heq; decide
        · rw [if_neg h5] at h
          by_cases h7 : n % 7 = 0
          · rw [if_pos h7] at h; have heq : n = 7 := Nat.beq_eq.mp h; subst heq; decide
          · rw [if_neg h7] at h
            by_contra hnp
            have hn1 : n ≠ 1 := by omega
            set q := n.minFac
            have hq_pr : q.Prime := Nat.minFac_prime hn1
            have hq_dvd : q ∣ n := Nat.minFac_dvd n
            have hq_sq : q * q ≤ n := by
              simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
            have hq301 : q < 301 := by nlinarith
            have hq2 : q ≠ 2 := fun heq => h2 (Nat.mod_eq_zero_of_dvd (heq ▸ hq_dvd))
            have hq3 : q ≠ 3 := fun heq => h3 (Nat.mod_eq_zero_of_dvd (heq ▸ hq_dvd))
            have hq5 : q ≠ 5 := fun heq => h5 (Nat.mod_eq_zero_of_dvd (heq ▸ hq_dvd))
            have hq7 : q ≠ 7 := fun heq => h7 (Nat.mod_eq_zero_of_dvd (heq ▸ hq_dvd))
            have hq11 : 11 ≤ q := by
              by_contra hlt11; push Not at hlt11
              interval_cases q <;> first | omega | (exfalso; norm_num at hq_pr)
            have hqmem : q ∈ smallP293 := smallP293_complete q hq301 hq_pr hq11
            exact noDivBy_not_dvd smallP293_sorted h q hqmem hq_sq hq_dvd

lemma log2Fast_spec {p : ℕ} (hp4 : 4 ≤ p) (hp90 : p ≤ 90000) :
    2 ^ log2Fast p ≤ p ∧ p < 2 ^ (log2Fast p + 1) ∧ 2 ≤ log2Fast p := by
  unfold log2Fast
  simp only [Nat.blt_eq]
  repeat (split_ifs <;> try omega)

lemma logLoScaled_le_log_of_prime {p : ℕ} (hp : p.Prime) (hp90 : p ≤ 90000) :
    ((logLoScaled p : ℕ) : ℝ) / 1000000 ≤ Real.log p := by
  unfold logLoScaled
  simp only [Nat.blt_eq]
  split_ifs with hlt4
  · simp only [Nat.cast_zero, zero_div]
    exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  · rw [forceNat_eq]
    have hp4 : 4 ≤ p := by omega
    obtain ⟨h2k_le, _, hk2⟩ := log2Fast_spec hp4 hp90
    set k := log2Fast p
    have hsh : (1 <<< k) = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hsh]
    have hpR : (0 : ℝ) < p := by positivity
    have h2kR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hr_le : (((64 * (p - 2 ^ k)) / p : ℕ) : ℝ) ≤ 64 * (1 - (2 : ℝ) ^ k / p) := by
      have h1 : (((64 * (p - 2 ^ k)) / p : ℕ) : ℝ) ≤ ((64 * (p - 2 ^ k) : ℕ) : ℝ) / p :=
        Nat.cast_div_le
      have h2 : ((64 * (p - 2 ^ k) : ℕ) : ℝ) = 64 * ((p : ℝ) - (2 : ℝ) ^ k) := by
        push_cast [Nat.cast_sub h2k_le]; ring
      rw [h2] at h1
      have h3 : 64 * ((p : ℝ) - (2 : ℝ) ^ k) / p = 64 * (1 - (2 : ℝ) ^ k / p) := by field_simp
      linarith
    have hsplit : Real.log p = k * Real.log 2 + Real.log (p / (2 : ℝ) ^ k) := by
      rw [Real.log_div hpR.ne' h2kR.ne', Real.log_pow]; ring
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hpR h2kR)
    rw [inv_div] at hlog
    have hl2 := Real.log_two_gt_d9
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    push_cast
    rw [hsplit]
    nlinarith

def accP (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun n => isPrimeFast n = true)
def accU (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter (fun n => isU1Fast n = true)

private lemma Ioc_succ (n : ℕ) : Ioc 0 (n + 1) = insert (n + 1) (Ioc 0 n) := by
  ext x; simp only [mem_Ioc, mem_insert]; omega

lemma stepSt_eq (n : ℕ) (s : PSt) :
    stepSt n s =
      if isPrimeFast n then
        if isU1Fast n then ⟨s.cp + 1, s.cu + 1, s.fp + ceilK n, s.fu + ceilK n, s.th + logLoScaled n⟩
        else ⟨s.cp + 1, s.cu, s.fp + ceilK n, s.fu, s.th + logLoScaled n⟩
      else s := by
  cases s with
  | mk cp cu fp fu th =>
    unfold stepSt isU1Fast
    by_cases h2 : Nat.beq (n % 2) 0 = true
    · have hpf : isPrimeFast n = Nat.beq n 2 := by unfold isPrimeFast; rw [if_pos h2]
      rw [if_pos h2, hpf]
      by_cases hn2 : Nat.beq n 2 = true
      · have hneq2 : n = 2 := Nat.beq_eq.mp hn2
        subst hneq2; simp [logLoScaled]
      · simp [hn2]
    · have hpf : isPrimeFast n = isPrimeOdd n := by unfold isPrimeFast; rw [if_neg h2]
      rw [if_neg h2, hpf]
      unfold stepOdd
      cases hpo : isPrimeOdd n
      · simp
      · simp only [ite_true, Bool.true_and, forceNat_eq]

theorem stAt_spec (n : ℕ) :
    (stAt n).cp = (accP 0 n).card ∧ (stAt n).cu = (accU 0 n).card ∧
    (stAt n).fp = ∑ p ∈ accP 0 n, ceilK p ∧ (stAt n).fu = ∑ p ∈ accU 0 n, ceilK p ∧
    (stAt n).th = ∑ p ∈ accP 0 n, logLoScaled p := by
  induction n with
  | zero => simp [stAt, accP, accU]
  | succ n ih =>
    have hnot : n + 1 ∉ Ioc 0 n := by simp
    have hP : accP 0 (n + 1) = if isPrimeFast (n + 1) = true then insert (n + 1) (accP 0 n)
        else accP 0 n := by
      unfold accP; rw [Ioc_succ, filter_insert]
    have hU : accU 0 (n + 1) = if isU1Fast (n + 1) = true then insert (n + 1) (accU 0 n)
        else accU 0 n := by
      unfold accU; rw [Ioc_succ, filter_insert]
    have hnP : n + 1 ∉ accP 0 n := fun h => hnot (mem_filter.mp h).1
    have hnU : n + 1 ∉ accU 0 n := fun h => hnot (mem_filter.mp h).1
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [stAt, stepSt_eq]
    cases hp : isPrimeFast (n + 1) with
    | true =>
      cases hu : isU1Fast (n + 1) with
      | true =>
        simp only [ite_true, hP, hp, hU, hu, card_insert_of_notMem hnP,
          card_insert_of_notMem hnU, sum_insert hnP, sum_insert hnU]
        refine ⟨by rw [h1], by rw [h2], by rw [h3]; ring, by rw [h4]; ring, by rw [h5]; ring⟩
      | false =>
        simp only [ite_true, Bool.false_eq_true, ite_false, hP, hp, hU, hu,
          card_insert_of_notMem hnP, sum_insert hnP]
        refine ⟨by rw [h1], h2, by rw [h3]; ring, h4, by rw [h5]; ring⟩
    | false =>
      have hu : isU1Fast (n + 1) = false := by
        cases h : isU1Fast (n + 1)
        · rfl
        · rw [isPrimeFast_of_isU1Fast h] at hp; exact absurd hp (by simp)
      simp only [Bool.false_eq_true, ite_false, hP, hp, hU, hu]
      exact ⟨h1, h2, h3, h4, h5⟩

lemma stepSt_even_gt2 {m : ℕ} (hm2 : 2 < m) (heven : m % 2 = 0) (s : PSt) : stepSt m s = s := by
  unfold stepSt
  simp only [Nat.beq_eq, heven, ↓reduceIte]
  have : m ≠ 2 := by omega
  simp [this]

lemma stepSt_odd {m : ℕ} (hodd : m % 2 = 1) (s : PSt) : stepSt m s = stepOdd m s := by
  unfold stepSt
  simp only [Nat.beq_eq, hodd]
  rfl

lemma advanceEven_stAt : ∀ k n, 2 ≤ n → n % 2 = 0 →
    advanceEven k n (stAt n) = stAt (n + 2 * k) := by
  intro k
  induction k with
  | zero => intro n _ _; simp [advanceEven]
  | succ k ih =>
    intro n hn2 heven
    unfold advanceEven
    rw [forceNat_eq, forcePSt_eq, forceNat_eq]
    have h1 : stepOdd (n + 1) (stAt n) = stAt (n + 1) := by
      show stepOdd (n + 1) (stAt n) = stepSt (n + 1) (stAt n)
      rw [stepSt_odd (by omega)]
    have h2 : stAt (n + 2) = stAt (n + 1) := by
      show stepSt (n + 2) (stAt (n + 1)) = stAt (n + 1)
      exact stepSt_even_gt2 (by omega) (by omega) _
    rw [h1, ← h2, ih (n + 2) (by omega) (by omega)]
    congr 1; omega

lemma advanceFrom_stAt {lo hi : ℕ} (hlo : 2 ≤ lo) (hle : lo ≤ hi) :
    advanceFrom lo hi (stAt lo) = stAt hi := by
  unfold advanceFrom
  simp only [Nat.ble_eq, Nat.beq_eq]
  by_cases h1 : hi ≤ lo
  · rw [if_pos h1, show lo = hi by omega]
  · rw [if_neg h1]
    by_cases hodd : lo % 2 = 1
    · rw [if_pos hodd, forceNat_eq, forceNat_eq, forcePSt_eq]
      have hst1 : stAt (lo + 1) = stAt lo := by
        show stepSt (lo + 1) (stAt lo) = stAt lo
        exact stepSt_even_gt2 (by omega) (by omega) _
      rw [← hst1, advanceEven_stAt _ (lo + 1) (by omega) (by omega)]
      by_cases hrem : (hi - (lo + 1)) % 2 = 1
      · rw [if_pos hrem, ← stepSt_odd (by omega),
          show lo + 1 + 2 * ((hi - (lo + 1)) / 2) = hi - 1 by omega]
        conv_lhs => rw [show hi = (hi - 1) + 1 by omega]
        conv_rhs => rw [show hi = (hi - 1) + 1 by omega]
        rfl
      · rw [if_neg hrem]; congr 1; omega
    · rw [if_neg hodd, forceNat_eq, forcePSt_eq, advanceEven_stAt _ lo hlo (by omega)]
      by_cases hrem : (hi - lo) % 2 = 1
      · rw [if_pos hrem, ← stepSt_odd (by omega),
          show lo + 2 * ((hi - lo) / 2) = hi - 1 by omega]
        conv_lhs => rw [show hi = (hi - 1) + 1 by omega]
        conv_rhs => rw [show hi = (hi - 1) + 1 by omega]
        rfl
      · rw [if_neg hrem]; congr 1; omega

lemma evalChunk_sound : ∀ xs n, 2 ≤ n → (n :: xs).Pairwise (· ≤ ·) →
    ∀ e ∈ evalChunk xs n (stAt n), e.2 = stAt e.1 := by
  intro xs
  induction xs with
  | nil => intro n _ _ e he; simp [evalChunk] at he
  | cons x xs ih =>
    intro n hn hpw e he
    rw [List.pairwise_cons] at hpw
    have hnx : n ≤ x := hpw.1 x (List.mem_cons_self ..)
    simp only [evalChunk, forcePSt_eq, List.mem_cons] at he
    rw [advanceFrom_stAt hn hnx] at he
    rcases he with rfl | he
    · rfl
    · exact ih x (le_trans hn hnx) hpw.2 e he

lemma stAt_2_eq : stAt 2 = ⟨1, 0, 250000000000000000000000000000, 0, 0⟩ := by decide

lemma tab90_sound (hc : Tab90Certs) : ∀ e ∈ tab90, e.2 = stAt e.1 := by
  have h0 : ∀ e ∈ expChunk0, e.2 = stAt e.1 := by
    rw [← hc.c0, ← stAt_2_eq]
    exact evalChunk_sound _ 2 (by decide) (by decide)
  have h10k : stAt 10000 = ⟨1229, 608, 452237604339950325970565054317, 13808895351499221636680411994, 9802917188⟩ :=
    (h0 (10000, _) (by unfold expChunk0; simp)).symm
  have h1 : ∀ e ∈ expChunk1, e.2 = stAt e.1 := by
    rw [← hc.c1, ← h10k]
    exact evalChunk_sound _ 10000 (by decide) (by decide)
  have h20k : stAt 20000 = ⟨2262, 1124, 452242807186092735905225738029, 13811468870362547399576279751, 19634779340⟩ :=
    (h1 (20000, _) (by unfold expChunk1; simp)).symm
  have h2 : ∀ e ∈ expChunk2, e.2 = stAt e.1 := by
    rw [← hc.c2, ← h20k]
    exact evalChunk_sound _ 20000 (by decide) (by decide)
  have h30k : stAt 30000 = ⟨3245, 1610, 452244454756841274272283228171, 13812283822125372122401777899, 29494243354⟩ :=
    (h2 (30000, _) (by unfold expChunk2; simp)).symm
  have h3 : ∀ e ∈ expChunk3, e.2 = stAt e.1 := by
    rw [← hc.c3, ← h30k]
    exact evalChunk_sound _ 30000 (by decide) (by decide)
  have h40k : stAt 40000 = ⟨4203, 2084, 452245254727414275174883776072, 13812680625428356264611599351, 39455664245⟩ :=
    (h3 (40000, _) (by unfold expChunk3; simp)).symm
  have h4 : ∀ e ∈ expChunk4, e.2 = stAt e.1 := by
    rw [← hc.c4, ← h40k]
    exact evalChunk_sound _ 40000 (by decide) (by decide)
  have h50k : stAt 50000 = ⟨5133, 2548, 452245719942365446801073107524, 13812912857032269209818243378, 49367518020⟩ :=
    (h4 (50000, _) (by unfold expChunk4; simp)).symm
  have h5 : ∀ e ∈ expChunk5, e.2 = stAt e.1 := by
    rw [← hc.c5, ← h50k]
    exact evalChunk_sound _ 50000 (by decide) (by decide)
  have h60k : stAt 60000 = ⟨6057, 3017, 452246027736153459143499447204, 13813069188268532905766485731, 59339504190⟩ :=
    (h5 (60000, _) (by unfold expChunk5; simp)).symm
  have h6 : ∀ e ∈ expChunk6, e.2 = stAt e.1 := by
    rw [← hc.c6, ← h60k]
    exact evalChunk_sound _ 60000 (by decide) (by decide)
  have h70k : stAt 70000 = ⟨6935, 3448, 452246236964195293126746435380, 13813172080434592275306013329, 68977766326⟩ :=
    (h6 (70000, _) (by unfold expChunk6; simp)).symm
  have h7 : ∀ e ∈ expChunk7, e.2 = stAt e.1 := by
    rw [← hc.c7, ← h70k]
    exact evalChunk_sound _ 70000 (by decide) (by decide)
  have h80k : stAt 80000 = ⟨7837, 3902, 452246398299672082759802102365, 13813253344584662065544015492, 79086341955⟩ :=
    (h7 (80000, _) (by unfold expChunk7; simp)).symm
  have h8 : ∀ e ∈ expChunk8, e.2 = stAt e.1 := by
    rw [← hc.c8, ← h80k]
    exact evalChunk_sound _ 80000 (by decide) (by decide)
  intro e he
  unfold tab90 at he
  simp only [List.mem_cons, List.mem_append] at he
  rcases he with rfl | rfl | (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · rfl
  · exact stAt_2_eq.symm
  · exact h0 e h
  · exact h1 e h
  · exact h2 e h
  · exact h3 e h
  · exact h4 e h
  · exact h5 e h
  · exact h6 e h
  · exact h7 e h
  · exact h8 e h

lemma lookD_eq {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1) (x : ℕ) :
    lookD tab x = stAt x := by
  unfold lookD
  split
  · rename_i e he
    have hmem := List.mem_of_find?_eq_some he
    have hx := List.find?_some he
    simp only [beq_iff_eq] at hx
    rw [htab e hmem, hx]
  · rfl

lemma theta_PM_ge (hc : Tab90Certs) : (88994 : ℝ) ≤ Chebyshev.theta 90000 := by
  have h90 : stAt 90000 = ⟨8713, 4347, 452246520040977721788647079107, 13813315153851548691070237582, 88994334057⟩ := by
    have h := tab90_sound hc (90000, ⟨8713, 4347, 452246520040977721788647079107, 13813315153851548691070237582, 88994334057⟩)
      (by unfold tab90 expChunk8; simp)
    exact h.symm
  have hth_eq : (stAt 90000).th = ∑ p ∈ accP 0 90000, logLoScaled p := (stAt_spec 90000).2.2.2.2
  have hset : accP 0 90000 = Nat.primesLE 90000 := by
    ext p
    simp only [accP, mem_filter, mem_Ioc, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hp90⟩, hpf⟩
      exact ⟨hp90, prime_of_isPrimeFast hp90 hpf⟩
    · rintro ⟨hp90, hpr⟩
      exact ⟨⟨hpr.pos, hp90⟩, isPrimeFast_of_prime hpr⟩
  rw [hset] at hth_eq
  rw [show (90000 : ℝ) = ((90000 : ℕ) : ℝ) by norm_num, Chebyshev.theta_eq_sum_primesLE_log 90000]
  have hsum_le : (((∑ p ∈ Nat.primesLE 90000, logLoScaled p : ℕ) : ℝ) / 1000000) ≤
      ∑ p ∈ Nat.primesLE 90000, Real.log p := by
    rw [Nat.cast_sum, sum_div]
    apply sum_le_sum; intro p hp
    rw [Nat.mem_primesLE] at hp
    exact logLoScaled_le_log_of_prime hp.2 hp.1
  have hval : (stAt 90000).th = 88994334057 := by rw [h90]
  rw [← hth_eq, hval] at hsum_le
  linarith

-- =========================================================================
-- Part 2C: Upgraded Chebyshev summation-by-parts (PM = 90000, theta >= 88994)
--          + Selberg upper sieve + S2 / cP / cU bounds
-- =========================================================================

def PM : Nat := 90000

def logLoF (x : Nat) : Rat :=
  let k := Nat.log2 x
  let r := (64 * (x - 2 ^ k)) / x
  (k : Rat) * (693147 / 1000000) + (r : Rat) / 64

def piStep (hi : Nat) (st : Nat × Rat × Rat) (nd : Nat × Nat) : Nat × Rat × Rat :=
  let x := st.1
  let w := st.2.1
  let B := st.2.2
  let x' := max x ((hi * nd.1) / nd.2)
  let w' := max w (logLoF x')
  (x', w', B + ((13863 / 10000 : Rat) * x' - 88994) * (1 / w - 1 / w'))

def piFracs : List (Nat × Nat) :=
  [(1, 1024), (1, 512), (1, 256), (1, 128), (1, 64), (1, 32), (2, 32), (3, 32), (4, 32),
   (5, 32), (6, 32), (7, 32), (8, 32), (9, 32), (10, 32), (11, 32), (12, 32), (13, 32),
   (14, 32), (15, 32), (16, 32), (17, 32), (18, 32), (19, 32), (20, 32), (21, 32), (22, 32),
   (23, 32), (24, 32), (25, 32), (26, 32), (27, 32), (28, 32), (29, 32), (30, 32), (31, 32),
   (1, 1)]

def piAfterPM (hi : Nat) : Rat :=
  if hi ≤ PM then 0
  else
    let stf := piFracs.foldl (piStep hi) (PM, logLoF PM, 0)
    stf.2.2 + ((13863 / 10000 : Rat) * hi - 88994) / stf.2.1

def s2P (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).fp - (lookD tab lo).fp : Nat) : Rat) / KS
  else if lo ≤ PM then (((lookD tab PM).fp - (lookD tab lo).fp : Nat) : Rat) / KS + 1 / PM
  else 1 / lo

def s2U (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).fu - (lookD tab lo).fu : Nat) : Rat) / KS
  else if lo ≤ PM then (((lookD tab PM).fu - (lookD tab lo).fu : Nat) : Rat) / KS + 1 / PM
  else 1 / lo

def cP (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).cp - (lookD tab lo).cp : Nat) : Rat)
  else if lo ≤ PM then (((lookD tab PM).cp - (lookD tab lo).cp : Nat) : Rat) + piAfterPM hi
  else piAfterPM hi

def cU (tab : List (Nat × PSt)) (lo hi : Nat) : Rat :=
  if hi ≤ PM then (((lookD tab hi).cu - (lookD tab lo).cu : Nat) : Rat)
  else if lo ≤ PM then
    min ((((lookD tab PM).cu - (lookD tab lo).cu : Nat) : Rat) + piAfterPM hi)
      ((69446 / 1000000 : Rat) * hi + 1860)
  else min (piAfterPM hi) ((69446 / 1000000 : Rat) * hi + 1860)

noncomputable def S2 (P : Finset ℕ) : ℝ := ∑ p ∈ P, 1 / ((p : ℝ) * p)
def primesIn (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter Nat.Prime
def u1In (lo hi : ℕ) : Finset ℕ := (Ioc lo hi).filter IsU1

lemma S2_nonneg (P : Finset ℕ) : 0 ≤ S2 P := sum_nonneg (fun _ _ => by positivity)
lemma S2_mono {P Q : Finset ℕ} (h : P ⊆ Q) : S2 P ≤ S2 Q :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
lemma S2_union_le (A B : Finset ℕ) : S2 (A ∪ B) ≤ S2 A + S2 B := by
  unfold S2
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := fun p => 1 / ((p : ℝ) * p))
  have : 0 ≤ ∑ p ∈ A ∩ B, 1 / ((p : ℝ) * p) := sum_nonneg (fun _ _ => by positivity)
  linarith

lemma primesIn_sub_accP (lo hi : ℕ) : primesIn lo hi ⊆ accP lo hi := fun p hp => by
  simp only [primesIn, accP, mem_filter] at hp ⊢; exact ⟨hp.1, isPrimeFast_of_prime hp.2⟩

lemma u1In_sub_accU (lo hi : ℕ) : u1In lo hi ⊆ accU lo hi := fun p hp => by
  simp only [u1In, accU, mem_filter] at hp ⊢; exact ⟨hp.1, isU1Fast_of_isU1 hp.2⟩

private lemma Ioc_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : Ioc a c = Ioc a b ∪ Ioc b c := by
  ext x; simp only [mem_Ioc, mem_union]; omega
private lemma Ioc_disj (a b c : ℕ) : Disjoint (Ioc a b) (Ioc b c) := by
  rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
private lemma filter_split {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → Bool) :
    (Ioc a c).filter (fun n => f n = true) =
      (Ioc a b).filter (fun n => f n = true) ∪ (Ioc b c).filter (fun n => f n = true) := by
  rw [Ioc_split hab hbc, filter_union]
private lemma filter_disj (a b c : ℕ) (f : ℕ → Bool) :
    Disjoint ((Ioc a b).filter (fun n => f n = true)) ((Ioc b c).filter (fun n => f n = true)) :=
  disjoint_filter_filter (Ioc_disj a b c)

lemma inv_sq_le_ceilK {p : ℕ} (hp : 1 ≤ p) : 1 / ((p : ℝ) * p) ≤ (ceilK p : ℝ) / KS := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have h : KS ≤ ceilK p * (p * p) := by
    unfold ceilK
    have h1 := Nat.lt_div_mul_add (a := KS + p * p - 1) hpp
    have hK : 1 ≤ KS := by unfold KS; norm_num
    generalize (KS + p * p - 1) / (p * p) * (p * p) = y at h1 ⊢
    omega
  have hR : (KS : ℝ) ≤ (ceilK p : ℝ) * ((p : ℝ) * p) := by exact_mod_cast h
  have hK : (0 : ℝ) < KS := by unfold KS; positivity
  have hp' : (0 : ℝ) < (p : ℝ) * p := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    nlinarith
  rw [div_le_div_iff₀ hp' hK]; linarith

lemma S2_accP_le (lo hi : ℕ) : S2 (accP lo hi) ≤ (((stAt hi).fp - (stAt lo).fp : ℕ) : ℝ) / KS := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isPrimeFast
    have hdisj := filter_disj 0 lo hi isPrimeFast
    have hfp : (stAt hi).fp = (stAt lo).fp + ∑ p ∈ accP lo hi, ceilK p := by
      rw [(stAt_spec hi).2.2.1, (stAt_spec lo).2.2.1]
      unfold accP; rw [hsplit, sum_union hdisj]
    rw [hfp, Nat.add_sub_cancel_left, Nat.cast_sum, sum_div]
    unfold S2; apply sum_le_sum; intro p hp
    exact inv_sq_le_ceilK (by simp only [accP, mem_filter, mem_Ioc] at hp; omega)
  · have : accP lo hi = ∅ := by
      unfold accP; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; unfold S2; simp only [sum_empty]; positivity

lemma S2_accU_le (lo hi : ℕ) : S2 (accU lo hi) ≤ (((stAt hi).fu - (stAt lo).fu : ℕ) : ℝ) / KS := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isU1Fast
    have hdisj := filter_disj 0 lo hi isU1Fast
    have hfu : (stAt hi).fu = (stAt lo).fu + ∑ p ∈ accU lo hi, ceilK p := by
      rw [(stAt_spec hi).2.2.2.1, (stAt_spec lo).2.2.2.1]
      unfold accU; rw [hsplit, sum_union hdisj]
    rw [hfu, Nat.add_sub_cancel_left, Nat.cast_sum, sum_div]
    unfold S2; apply sum_le_sum; intro p hp
    exact inv_sq_le_ceilK (by simp only [accU, mem_filter, mem_Ioc] at hp; omega)
  · have : accU lo hi = ∅ := by
      unfold accU; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; unfold S2; simp only [sum_empty]; positivity

lemma card_accP_le (lo hi : ℕ) : (accP lo hi).card ≤ (stAt hi).cp - (stAt lo).cp := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isPrimeFast
    have hdisj := filter_disj 0 lo hi isPrimeFast
    have : (stAt hi).cp = (stAt lo).cp + (accP lo hi).card := by
      rw [(stAt_spec hi).1, (stAt_spec lo).1]; unfold accP; rw [hsplit, card_union_of_disjoint hdisj]
    omega
  · have : accP lo hi = ∅ := by
      unfold accP; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; simp

lemma card_accU_le (lo hi : ℕ) : (accU lo hi).card ≤ (stAt hi).cu - (stAt lo).cu := by
  by_cases h : lo ≤ hi
  · have hsplit := filter_split (Nat.zero_le lo) h isU1Fast
    have hdisj := filter_disj 0 lo hi isU1Fast
    have : (stAt hi).cu = (stAt lo).cu + (accU lo hi).card := by
      rw [(stAt_spec hi).2.1, (stAt_spec lo).2.1]; unfold accU; rw [hsplit, card_union_of_disjoint hdisj]
    omega
  · have : accU lo hi = ∅ := by
      unfold accU; rw [filter_eq_empty_iff]; intro x hx; simp only [mem_Ioc] at hx; omega
    rw [this]; simp

lemma sum_inv_sq_Ioc_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ n ∈ Ioc a b, 1 / ((n : ℝ) * n) ≤ 1 / a - 1 / max a b := by
  induction b with
  | zero => rw [show Ioc a 0 = ∅ by ext; simp]; simp
  | succ b ih =>
    by_cases hab : b < a
    · have : Ioc a (b + 1) = ∅ := by ext x; simp only [mem_Ioc, notMem_empty, iff_false]; omega
      rw [this, max_eq_left (by omega)]; simp
    · push Not at hab
      have hins : Ioc a (b + 1) = insert (b + 1) (Ioc a b) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      rw [hins, sum_insert (by simp), max_eq_right (by omega)]
      rw [max_eq_right hab] at ih
      have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
      have key : 1 / (((b + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) ≤ 1 / (b : ℝ) - 1 / ((b + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

lemma S2_tail_le {a : ℕ} (ha : 1 ≤ a) (P : Finset ℕ) (b : ℕ) (hP : P ⊆ Ioc a b) : S2 P ≤ 1 / a := by
  have h1 := sum_le_sum_of_subset_of_nonneg hP (fun p _ _ => by positivity : ∀ p ∈ Ioc a b,
    p ∉ P → (0 : ℝ) ≤ 1 / ((p : ℝ) * p))
  have h2 := sum_inv_sq_Ioc_le ha b
  have : (0 : ℝ) ≤ 1 / max (a : ℝ) b := by positivity
  unfold S2; push_cast at h2; linarith

lemma card_mod_eq_le (N Q r : ℕ) : ((Icc 1 N).filter (fun a => a % Q = r)).card ≤ N / Q + 1 := by
  calc ((Icc 1 N).filter (fun a => a % Q = r)).card
      ≤ (range (N / Q + 1)).card := by
        apply card_le_card_of_injOn (fun a => a / Q)
        · intro a ha
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha
          simp only [coe_range, Set.mem_Iio]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2)
        · intro a ha a' ha' h
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ha'
          simp only at h
          rw [← Nat.div_add_mod a Q, ← Nat.div_add_mod a' Q, h, ha.2, ha'.2]
    _ = N / Q + 1 := card_range _

lemma card_mod_eq_ge (N Q r : ℕ) (hQ : 0 < Q) (hr : r < Q) :
    N / Q ≤ ((Icc 1 N).filter (fun a => a % Q = r)).card := by
  let f : ℕ → ℕ := fun i => if r = 0 then (i + 1) * Q else i * Q + r
  calc N / Q = (range (N / Q)).card := (card_range _).symm
    _ ≤ ((Icc 1 N).filter (fun a => a % Q = r)).card := by
      apply card_le_card_of_injOn f
      · intro i hi
        simp only [coe_range, Set.mem_Iio] at hi
        have hiQ : (i + 1) * Q ≤ N := by
          calc (i + 1) * Q ≤ N / Q * Q := Nat.mul_le_mul_right Q hi
            _ ≤ N := Nat.div_mul_le_self N Q
        simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc, f]
        split_ifs with h0
        · refine ⟨⟨by nlinarith, hiQ⟩, ?_⟩; rw [h0]; exact Nat.mul_mod_left _ _
        · refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro i _ j _ hij
        simp only [f] at hij
        split_ifs at hij with h0
        · exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_right hQ hij)
        · have : i * Q = j * Q := by omega
          exact Nat.eq_of_mul_eq_mul_right hQ this

lemma card_mod_eq_real (N Q r : ℕ) (hQ : 0 < Q) (hr : r < Q) :
    |(((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) - (N : ℝ) / Q| ≤ 1 := by
  have h1 := card_mod_eq_le N Q r
  have h2 := card_mod_eq_ge N Q r hQ hr
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e1 : ((N / Q : ℕ) : ℝ) ≤ (N : ℝ) / Q := Nat.cast_div_le
  have e2 : (N : ℝ) / Q < ((N / Q : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hQ']
    exact_mod_cast (by nlinarith [Nat.div_add_mod N Q, Nat.mod_lt N hQ] : N < (N / Q + 1) * Q)
  rw [abs_le]
  constructor
  · have : ((N / Q : ℕ) : ℝ) ≤ (((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) := by exact_mod_cast h2
    linarith
  · have : (((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) ≤ ((N / Q : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith

lemma card_mod_mem_le (N Q : ℕ) (R : Finset ℕ) :
    ((Icc 1 N).filter (fun a => a % Q ∈ R)).card ≤ R.card * (N / Q + 1) := by
  calc ((Icc 1 N).filter (fun a => a % Q ∈ R)).card
      ≤ (R.biUnion (fun r => (Icc 1 N).filter (fun a => a % Q = r))).card := by
        apply card_le_card; intro a ha; simp only [mem_filter, mem_biUnion] at ha ⊢
        exact ⟨a % Q, ha.2, ha.1, rfl⟩
    _ ≤ ∑ r ∈ R, ((Icc 1 N).filter (fun a => a % Q = r)).card := card_biUnion_le
    _ ≤ ∑ _r ∈ R, (N / Q + 1) := sum_le_sum (fun r _ => card_mod_eq_le N Q r)
    _ = R.card * (N / Q + 1) := by simp

lemma crt_class {m n a c : ℕ} (h : Nat.Coprime m n) (ha : a < m) (hc : c < n) :
    ∃ t < m * n, ∀ x, x % (m * n) = t ↔ x % m = a ∧ x % n = c := by
  obtain ⟨k, hk1, hk2⟩ := Nat.chineseRemainder h a c
  have hmn : 0 < m * n := Nat.mul_pos (by omega) (by omega)
  refine ⟨k % (m * n), Nat.mod_lt _ hmn, fun x => ?_⟩
  have e : x % (m * n) = k % (m * n) ↔ x ≡ k [MOD m] ∧ x ≡ k [MOD n] :=
    (Nat.modEq_and_modEq_iff_modEq_mul h).symm
  rw [e]
  unfold Nat.ModEq at hk1 hk2 ⊢
  rw [hk1, hk2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc]

section ExtraPrimeBounds
open Real Chebyshev

lemma logLoF_spec {x : ℕ} (hx : 4 ≤ x) :
    0 < ((logLoF x : ℚ) : ℝ) ∧ ((logLoF x : ℚ) : ℝ) ≤ Real.log x := by
  unfold logLoF
  set k := Nat.log2 x with hk_def
  have hk2 : 2 ≤ k := by
    by_contra hlt
    have hpow : 2 ^ (k + 1) ≤ 4 := by
      have : k + 1 ≤ 2 := by omega
      exact le_trans (Nat.pow_le_pow_right (by norm_num) this) (by norm_num)
    have hself : x < 2 ^ (k + 1) := by rw [hk_def]; exact Nat.lt_log2_self
    omega
  have h2k_le : 2 ^ k ≤ x := by rw [hk_def]; exact Nat.log2_self_le (by omega)
  have hxR : (0 : ℝ) < x := by positivity
  have h2kR : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hr_le : (((64 * (x - 2 ^ k)) / x : ℕ) : ℝ) ≤ 64 * (1 - (2 : ℝ) ^ k / x) := by
    have h1 : (((64 * (x - 2 ^ k)) / x : ℕ) : ℝ) ≤ ((64 * (x - 2 ^ k) : ℕ) : ℝ) / x :=
      Nat.cast_div_le
    have h2 : ((64 * (x - 2 ^ k) : ℕ) : ℝ) = 64 * ((x : ℝ) - (2 : ℝ) ^ k) := by
      push_cast [Nat.cast_sub h2k_le]; ring
    rw [h2] at h1
    have h3 : 64 * ((x : ℝ) - (2 : ℝ) ^ k) / x = 64 * (1 - (2 : ℝ) ^ k / x) := by field_simp
    linarith
  have hsplit : Real.log x = k * Real.log 2 + Real.log (x / (2 : ℝ) ^ k) := by
    rw [Real.log_div hxR.ne' h2kR.ne', Real.log_pow]; ring
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hxR h2kR)
  rw [inv_div] at hlog
  have hl2 := Real.log_two_gt_d9
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hr0 : (0 : ℝ) ≤ (((64 * (x - 2 ^ k)) / x : ℕ) : ℝ) := by positivity
  push_cast
  refine ⟨by linarith, ?_⟩
  rw [hsplit]
  nlinarith

def piInvPM (st : Nat × Rat × Rat) : Prop :=
  PM ≤ st.1 ∧ 0 < (st.2.1 : ℝ) ∧ (st.2.1 : ℝ) ≤ Real.log st.1 ∧
    ((Nat.primesLE st.1).card : ℝ) - ((Nat.primesLE PM).card : ℝ) -
      (θ st.1 - θ PM) / (st.2.1 : ℝ) ≤ (st.2.2 : ℝ)

lemma log4_le_const : Real.log 4 ≤ 13863 / 10000 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have := Real.log_two_lt_d9; push_cast; linarith

lemma piStep_preservesPM (hc : Tab90Certs) (hi : ℕ) (st : ℕ × ℚ × ℚ) (nd : ℕ × ℕ) (h : piInvPM st) :
    piInvPM (piStep hi st nd) ∧ st.1 ≤ (piStep hi st nd).1 := by
  rcases st with ⟨x, w, B⟩
  dsimp only [piInvPM] at h
  rcases h with ⟨hxPM, hwpos, hwlog, hB⟩
  dsimp only [piStep, piInvPM]
  set x' := max x ((hi * nd.1) / nd.2)
  set w' := max w (logLoF x')
  have hxx' : x ≤ x' := le_max_left _ _
  have hx'PM : PM ≤ x' := hxPM.trans hxx'
  have hx4 : 4 ≤ x := le_trans (by unfold PM; norm_num) hxPM
  have hx'4 : 4 ≤ x' := hx4.trans hxx'
  have hww' : (w : ℝ) ≤ (w' : ℝ) := by exact_mod_cast le_max_left w (logLoF x')
  have hw'pos : 0 < (w' : ℝ) := lt_of_lt_of_le hwpos hww'
  have hxpos : (0 : ℝ) < x := by positivity
  have hlog_mono : Real.log x ≤ Real.log x' := Real.log_le_log hxpos (by exact_mod_cast hxx')
  have hw'log : (w' : ℝ) ≤ Real.log x' := by
    have hlf := (logLoF_spec hx'4).2
    rw [show (w' : ℝ) = max (w : ℝ) ((logLoF x' : ℚ) : ℝ) from Rat.cast_max w (logLoF x')]
    exact max_le (hwlog.trans hlog_mono) hlf
  have hsub : Nat.primesLE x ⊆ Nat.primesLE x' := Nat.primesLE_mono hxx'
  have hcard : ((Nat.primesLE x').card : ℝ) - ((Nat.primesLE x).card : ℝ) =
      (((Nat.primesLE x' \ Nat.primesLE x).card : ℕ) : ℝ) := by
    have hc := card_sdiff_add_card_eq_card hsub
    have hcR : (((Nat.primesLE x' \ Nat.primesLE x).card : ℕ) : ℝ) + ((Nat.primesLE x).card : ℝ) =
        ((Nat.primesLE x').card : ℝ) := by exact_mod_cast hc
    linarith
  have htheta_diff : θ x' - θ x = ∑ p ∈ Nat.primesLE x' \ Nat.primesLE x, Real.log p := by
    rw [theta_eq_sum_primesLE_log x', theta_eq_sum_primesLE_log x]
    have hs := sum_sdiff_eq_sub hsub (f := fun p : ℕ => Real.log p)
    linarith
  have hstep_primes : (((Nat.primesLE x' \ Nat.primesLE x).card : ℕ) : ℝ) ≤ (θ x' - θ x) / (w : ℝ) := by
    rw [le_div_iff₀ hwpos, htheta_diff]
    calc (((Nat.primesLE x' \ Nat.primesLE x).card : ℕ) : ℝ) * (w : ℝ)
        = ∑ _p ∈ Nat.primesLE x' \ Nat.primesLE x, (w : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Nat.primesLE x' \ Nat.primesLE x, Real.log p := by
          apply sum_le_sum; intro p hp
          rw [mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
          have hxp : x ≤ p := by by_contra hlt; exact hp.2 ⟨by omega, hp.1.2⟩
          exact hwlog.trans (Real.log_le_log hxpos (by exact_mod_cast hxp))
  have hinv_diff : 0 ≤ 1 / (w : ℝ) - 1 / (w' : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hwpos hww')
  have htheta_PM : (88994 : ℝ) ≤ θ PM := theta_PM_ge hc
  have htheta_ub : θ x' - θ PM ≤ (13863 / 10000 : ℝ) * x' - 88994 := by
    have h1 : θ x' ≤ Real.log 4 * x' := theta_le_log4_mul_x (by positivity)
    have h2 : Real.log 4 * x' ≤ (13863 / 10000 : ℝ) * x' :=
      mul_le_mul_of_nonneg_right log4_le_const (by positivity)
    linarith
  have hprod : (θ x' - θ PM) * (1 / (w : ℝ) - 1 / (w' : ℝ)) ≤
      ((13863 / 10000 : ℝ) * x' - 88994) * (1 / (w : ℝ) - 1 / (w' : ℝ)) :=
    mul_le_mul_of_nonneg_right htheta_ub hinv_diff
  have hid : ((Nat.primesLE x').card : ℝ) - ((Nat.primesLE PM).card : ℝ) - (θ x' - θ PM) / (w' : ℝ) =
      (((Nat.primesLE x').card : ℝ) - ((Nat.primesLE x).card : ℝ) - (θ x' - θ x) / (w : ℝ)) +
      (((Nat.primesLE x).card : ℝ) - ((Nat.primesLE PM).card : ℝ) - (θ x - θ PM) / (w : ℝ)) +
      (θ x' - θ PM) * (1 / (w : ℝ) - 1 / (w' : ℝ)) := by ring
  refine ⟨⟨hx'PM, hw'pos, hw'log, ?_⟩, hxx'⟩
  push_cast
  linarith

lemma foldl_piStep_specPM (hc : Tab90Certs) (hi : ℕ) :
    ∀ (l : List (ℕ × ℕ)) (st : ℕ × ℚ × ℚ),
      piInvPM st → st.1 ≤ hi → (∀ nd ∈ l, nd.1 ≤ nd.2) →
      piInvPM (l.foldl (piStep hi) st) ∧ (l.foldl (piStep hi) st).1 ≤ hi := by
  intro l
  induction l with
  | nil => intro st h1 h2 _; exact ⟨h1, h2⟩
  | cons nd rest ih =>
    intro st hinv hle hnd
    have h1 := piStep_preservesPM hc hi st nd hinv
    have hnd0 := hnd nd (List.mem_cons_self ..)
    have hdiv : (hi * nd.1) / nd.2 ≤ hi := by
      rcases Nat.eq_zero_or_pos nd.2 with hz | _
      · rw [hz, Nat.div_zero]; exact Nat.zero_le _
      · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right hi hnd0)
    have hle' : (piStep hi st nd).1 ≤ hi := max_le hle hdiv
    exact ih _ h1.1 hle' (fun x hx => hnd x (List.mem_cons_of_mem _ hx))

theorem card_primesIn_PM_le (hc : Tab90Certs) (hi : ℕ) :
    ((primesIn PM hi).card : ℝ) ≤ ((piAfterPM hi : ℚ) : ℝ) := by
  unfold piAfterPM
  split_ifs with hle
  · have hemp : primesIn PM hi = ∅ := by
      unfold primesIn; rw [filter_eq_empty_iff]; intro x hx; rw [mem_Ioc] at hx; omega
    rw [hemp]; simp
  · push Not at hle
    have hPM4 : 4 ≤ PM := by unfold PM; norm_num
    have hinv0 : piInvPM (PM, logLoF PM, 0) := by
      dsimp only [piInvPM]
      obtain ⟨hp, hl⟩ := logLoF_spec hPM4
      refine ⟨le_rfl, hp, hl, ?_⟩
      rw [sub_self, sub_self, zero_div, sub_zero, Rat.cast_zero]
    set init := piFracs.take 36
    have hfr_eq : piFracs = init ++ [(1, 1)] := by decide
    have hinit_nd : ∀ nd ∈ init, nd.1 ≤ nd.2 := by decide
    rw [hfr_eq, List.foldl_append]
    set st1 := init.foldl (piStep hi) (PM, logLoF PM, 0)
    obtain ⟨hinv1, hle1⟩ := foldl_piStep_specPM hc hi init (PM, logLoF PM, 0) hinv0 hle.le hinit_nd
    dsimp only [List.foldl]
    have hlast := (piStep_preservesPM hc hi st1 (1, 1) hinv1).1
    have hxf : (piStep hi st1 (1, 1)).1 = hi := by
      dsimp [piStep]; rw [Nat.mul_one, Nat.div_one]; exact max_eq_right hle1
    dsimp only [piInvPM] at hlast
    rw [hxf] at hlast
    rcases hlast with ⟨_, hwf_pos, _, hBf⟩
    have hsub_sdiff : primesIn PM hi ⊆ Nat.primesLE hi \ Nat.primesLE PM := by
      intro p hp
      simp only [primesIn, mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE] at hp ⊢
      exact ⟨⟨hp.1.2, hp.2⟩, fun h => by omega⟩
    have hcard_le : ((primesIn PM hi).card : ℝ) ≤
        ((Nat.primesLE hi).card : ℝ) - ((Nat.primesLE PM).card : ℝ) := by
      have h1 : (primesIn PM hi).card ≤ (Nat.primesLE hi \ Nat.primesLE PM).card :=
        card_le_card hsub_sdiff
      have h2 := card_sdiff_add_card_eq_card (Nat.primesLE_mono hle.le)
      have h1R : ((primesIn PM hi).card : ℝ) ≤
          (((Nat.primesLE hi \ Nat.primesLE PM).card : ℕ) : ℝ) := by exact_mod_cast h1
      have h2R : (((Nat.primesLE hi \ Nat.primesLE PM).card : ℕ) : ℝ) + ((Nat.primesLE PM).card : ℝ) =
          ((Nat.primesLE hi).card : ℝ) := by exact_mod_cast h2
      linarith
    have hth_hi : (θ hi - θ PM) / ((piStep hi st1 (1, 1)).2.1 : ℝ) ≤
        ((13863 / 10000 : ℝ) * hi - 88994) / ((piStep hi st1 (1, 1)).2.1 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hwf_pos.le
      have h0 : (88994 : ℝ) ≤ θ PM := theta_PM_ge hc
      have h1 : θ hi ≤ Real.log 4 * hi := theta_le_log4_mul_x (by positivity)
      have h2 : Real.log 4 * hi ≤ (13863 / 10000 : ℝ) * hi :=
        mul_le_mul_of_nonneg_right log4_le_const (by positivity)
      linarith
    push_cast
    linarith

lemma gcdF_eq : ∀ f a b, b < f → gcdF f a b = Nat.gcd a b := by
  intro f
  induction f with
  | zero => intro a b hb; omega
  | succ f ih =>
    intro a b hb
    unfold gcdF
    cases h0 : Nat.beq b 0
    · rw [cond_false]
      have hb0 : b ≠ 0 := fun h => by subst h; simp at h0
      have hmod : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
      rw [ih b (a % b) (by omega), Nat.gcd_comm b (a % b), ← Nat.gcd_rec b a, Nat.gcd_comm]
    · rw [cond_true]
      have hb0 : b = 0 := Nat.beq_eq.mp h0
      subst hb0; simp

lemma sel_props : selD 0 = 1 ∧ selW 0 = 10000 ∧
    ∀ i < 102, 1 ≤ selD i ∧ selD i < 250 ∧ selD i % 2 = 1 ∧ (0 < i → 1 < selD i) := by
  decide +kernel

lemma u1_250_card : ((range 251).filter (fun n => isU1Fast n = true)).card ≤ 23 := by
  decide +kernel

lemma selSumRow_eq (f : ℕ → ℕ → ℤ) (i m : ℕ) :
    ((selSumRow f i m : ℤ) : ℝ) = ∑ j ∈ range m, ((f i j : ℤ) : ℝ) := by
  induction m with
  | zero => simp [selSumRow]
  | succ m ih => rw [selSumRow, Int.cast_add, ih, sum_range_succ]

lemma selSum2D_eq (f : ℕ → ℕ → ℤ) (n m : ℕ) :
    ((selSum2D f n m : ℤ) : ℝ) = ∑ i ∈ range n, ∑ j ∈ range m, ((f i j : ℤ) : ℝ) := by
  induction n with
  | zero => simp [selSum2D]
  | succ n ih => rw [selSum2D, Int.cast_add, ih, selSumRow_eq, sum_range_succ]

lemma int_div_ceil_bound (num den K : ℤ) (hden : 0 < den) (hK : 0 < K) :
    (num : ℝ) / (den : ℝ) ≤ (((num * K + den - 1) / den : ℤ) : ℝ) / (K : ℝ) := by
  have hmod_lt : (num * K + den - 1) % den < den := Int.emod_lt_of_pos _ hden
  have hdiv := Int.mul_ediv_add_emod (num * K + den - 1) den
  have hleZ : num * K ≤ ((num * K + den - 1) / den) * den := by nlinarith
  have hleR : (num : ℝ) * (K : ℝ) ≤ (((num * K + den - 1) / den : ℤ) : ℝ) * (den : ℝ) := by
    exact_mod_cast hleZ
  have hdenR : (0 : ℝ) < den := by exact_mod_cast hden
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  rw [div_le_div_iff₀ hdenR hKR]
  linarith

lemma selberg_pair_bound (hi i j : ℕ) (hi102 : i < 102) (hj102 : j < 102) :
    ((selW i * selW j : ℤ) : ℝ) *
        ((((Icc 1 hi).filter (fun n => n % 4 = 1 ∧ selD i ∣ n ∧ selD j ∣ n)).card : ℕ) : ℝ) ≤
      (hi : ℝ) * (100000000 : ℝ) * (((selTermC i j : ℤ) : ℝ) / (100000000000000000000 : ℝ)) +
        ((Int.natAbs (selW i * selW j) : ℤ) : ℝ) := by
  obtain ⟨_, _, hprops⟩ := sel_props
  obtain ⟨hd1_pos, hd1_lt, hd1_odd, _⟩ := hprops i hi102
  obtain ⟨hd2_pos, hd2_lt, hd2_odd, _⟩ := hprops j hj102
  set d1 := selD i
  set d2 := selD j
  set L := Nat.lcm d1 d2
  have hL_pos : 0 < L := Nat.lcm_pos hd1_pos hd2_pos
  have hcop4prod : Nat.Coprime 4 (d1 * d2) := by
    change Nat.Coprime (2 ^ 2) (d1 * d2)
    apply Nat.Coprime.pow_left 2
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    have hm : (d1 * d2) % 2 = 0 := Nat.mod_eq_zero_of_dvd h2
    rw [Nat.mul_mod, hd1_odd, hd2_odd] at hm
    norm_num at hm
  have hcop4L : Nat.Coprime 4 L :=
    Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul d1 d2) hcop4prod
  obtain ⟨t, ht_lt, hcrt⟩ := crt_class hcop4L (a := 1) (c := 0) (by norm_num) hL_pos
  have hset_eq : (Icc 1 hi).filter (fun n => n % 4 = 1 ∧ d1 ∣ n ∧ d2 ∣ n) =
      (Icc 1 hi).filter (fun n => n % (4 * L) = t) := by
    apply filter_congr; intro n _
    rw [hcrt n, ← Nat.lcm_dvd_iff, Nat.dvd_iff_mod_eq_zero]
  rw [hset_eq]
  set C : ℝ := ((((Icc 1 hi).filter (fun n => n % (4 * L) = t)).card : ℕ) : ℝ)
  have hmod := card_mod_eq_real hi (4 * L) t (by omega) ht_lt
  set w : ℝ := ((selW i * selW j : ℤ) : ℝ)
  have hw_abs : |w| = ((Int.natAbs (selW i * selW j) : ℤ) : ℝ) := by
    dsimp [w]; rw [← Int.cast_abs, Int.abs_eq_natAbs]
  have hwC : w * C ≤ w * ((hi : ℝ) / ((4 * L : ℕ) : ℝ)) + |w| := by
    have hdiff : |w * (C - (hi : ℝ) / ((4 * L : ℕ) : ℝ))| ≤ |w| * 1 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmod (abs_nonneg w)
    have hle := le_abs_self (w * (C - (hi : ℝ) / ((4 * L : ℕ) : ℝ)))
    linarith
  have hgcd_lcm : (Nat.gcd d1 d2 : ℝ) * (L : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
    exact_mod_cast Nat.gcd_mul_lcm d1 d2
  have hgcdF : gcdF 250 d1 d2 = Nat.gcd d1 d2 := gcdF_eq 250 d1 d2 hd2_lt
  have hL_ne : (L : ℝ) ≠ 0 := by positivity
  have hd12_pos : (0 : ℝ) < (d1 : ℝ) * (d2 : ℝ) := by positivity
  have hmain_eq : w * ((hi : ℝ) / ((4 * L : ℕ) : ℝ)) =
      (hi : ℝ) * (100000000 : ℝ) *
        (((selW i * selW j * (gcdF 250 d1 d2 : ℤ) : ℤ) : ℝ) /
          (((400000000 * d1 * d2 : ℕ) : ℤ) : ℝ)) := by
    dsimp [w]; rw [hgcdF]; push_cast
    have hd1_ne : (d1 : ℝ) ≠ 0 := by positivity
    have hd2_ne : (d2 : ℝ) ≠ 0 := by positivity
    field_simp
    linear_combination (400000000 : ℝ) * (hi : ℝ) * ((selW i : ℝ) * (selW j : ℝ)) * hgcd_lcm.symm
  have hceil := int_div_ceil_bound
    (selW i * selW j * (gcdF 250 d1 d2 : ℤ))
    ((400000000 * d1 * d2 : ℕ) : ℤ)
    (100000000000000000000 : ℤ)
    (by exact_mod_cast (show 0 < 400000000 * d1 * d2 by positivity))
    (by norm_num)
  have hprod_le : (hi : ℝ) * (100000000 : ℝ) *
        (((selW i * selW j * (gcdF 250 d1 d2 : ℤ) : ℤ) : ℝ) /
          (((400000000 * d1 * d2 : ℕ) : ℤ) : ℝ)) ≤
      (hi : ℝ) * (100000000 : ℝ) * (((selTermC i j : ℤ) : ℝ) / (100000000000000000000 : ℝ)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [selTermC, d1, d2] using hceil
  linarith

theorem card_u1In_selberg_le (hc : Tab90Certs) (lo hi : ℕ) :
    ((u1In lo hi).card : ℝ) ≤ (69446 / 1000000 : ℝ) * hi + 1860 := by
  have hsub0 : u1In lo hi ⊆ u1In 0 hi := by
    intro p hp; simp only [u1In, mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have h0_le : ((u1In lo hi).card : ℝ) ≤ ((u1In 0 hi).card : ℝ) := by
    exact_mod_cast card_le_card hsub0
  have hsplit := card_filter_add_card_filter_not (s := u1In 0 hi) (fun p => 250 < p)
  set Ubig := (u1In 0 hi).filter (fun p => 250 < p)
  set Usmall := (u1In 0 hi).filter (fun p => ¬ 250 < p)
  have hsmall_le : (Usmall.card : ℝ) ≤ 23 := by
    have hsubS : Usmall ⊆ (range 251).filter (fun n => isU1Fast n = true) := by
      intro p hp
      simp only [Usmall, u1In, mem_filter, mem_Ioc, mem_range] at hp ⊢
      exact ⟨by omega, isU1Fast_of_isU1 hp.1.2⟩
    have hc := (card_le_card hsubS).trans u1_250_card
    exact_mod_cast hc
  set S4 := (Icc 1 hi).filter (fun n => n % 4 = 1)
  have hUbig_sub : Ubig ⊆ S4 := by
    intro p hp
    simp only [Ubig, u1In, S4, mem_filter, mem_Ioc, mem_Icc] at hp ⊢
    exact ⟨⟨by omega, hp.1.1.2⟩, hp.1.2.2.1⟩
  let g : ℕ → ℝ := fun n => ∑ i ∈ range 102, if selD i ∣ n then ((selW i : ℤ) : ℝ) else 0
  have hg_prime : ∀ p ∈ Ubig, g p = 10000 := by
    intro p hp
    simp only [Ubig, u1In, mem_filter] at hp
    have hp_prime : p.Prime := hp.1.2.1
    have hp_gt : 250 < p := hp.2
    obtain ⟨hd0, hw0, hprops⟩ := sel_props
    have h0_in : (0 : ℕ) ∈ range 102 := by simp
    dsimp only [g]
    rw [← Finset.add_sum_erase _ _ h0_in]
    have hterm0 : (if selD 0 ∣ p then ((selW 0 : ℤ) : ℝ) else 0) = 10000 := by
      rw [hd0, hw0, if_pos (one_dvd p)]; norm_num
    have hrest : ∑ i ∈ (range 102).erase 0, (if selD i ∣ p then ((selW i : ℤ) : ℝ) else 0) = 0 := by
      apply sum_eq_zero; intro i hi_mem
      rw [mem_erase, mem_range] at hi_mem
      obtain ⟨_, hd_lt, _, hd_gt1⟩ := hprops i hi_mem.2
      have hd_gt1' := hd_gt1 (Nat.pos_of_ne_zero hi_mem.1)
      have hndvd : ¬ selD i ∣ p := by
        intro hdvd
        rcases hp_prime.eq_one_or_self_of_dvd _ hdvd with h1 | hself <;> omega
      rw [if_neg hndvd]
    linarith
  have hsum_sq_lb : (100000000 : ℝ) * (Ubig.card : ℝ) ≤ ∑ n ∈ S4, (g n) ^ 2 := by
    calc (100000000 : ℝ) * (Ubig.card : ℝ)
        = ∑ _p ∈ Ubig, (100000000 : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ = ∑ p ∈ Ubig, (g p) ^ 2 := by
          apply sum_congr rfl; intro p hp; rw [hg_prime p hp]; norm_num
      _ ≤ ∑ n ∈ S4, (g n) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hUbig_sub (fun n _ _ => sq_nonneg (g n))
  have hsum_sq_eq : ∑ n ∈ S4, (g n) ^ 2 =
      ∑ i ∈ range 102, ∑ j ∈ range 102,
        ((selW i * selW j : ℤ) : ℝ) *
          ((((Icc 1 hi).filter (fun n => n % 4 = 1 ∧ selD i ∣ n ∧ selD j ∣ n)).card : ℕ) : ℝ) := by
    have hexp : ∀ n, (g n) ^ 2 = ∑ i ∈ range 102, ∑ j ∈ range 102,
        if selD i ∣ n ∧ selD j ∣ n then ((selW i * selW j : ℤ) : ℝ) else 0 := by
      intro n; dsimp [g]; rw [sq, sum_mul]
      apply sum_congr rfl; intro i _; rw [mul_sum]
      apply sum_congr rfl; intro j _
      by_cases h1 : selD i ∣ n <;> by_cases h2 : selD j ∣ n <;> simp [h1, h2, Int.cast_mul]
    simp_rw [hexp]; rw [sum_comm]
    apply sum_congr rfl; intro i _; rw [sum_comm]
    apply sum_congr rfl; intro j _
    rw [← sum_filter, filter_filter]; simp [mul_comm]
  have hsum_ub : ∑ i ∈ range 102, ∑ j ∈ range 102,
        ((selW i * selW j : ℤ) : ℝ) *
          ((((Icc 1 hi).filter (fun n => n % 4 = 1 ∧ selD i ∣ n ∧ selD j ∣ n)).card : ℕ) : ℝ) ≤
      (hi : ℝ) * (100000000 : ℝ) *
          (((selSum2D selTermC 102 102 : ℤ) : ℝ) / (100000000000000000000 : ℝ)) +
        ((selSum2D (fun i j => (Int.natAbs (selW i * selW j) : ℤ)) 102 102 : ℤ) : ℝ) := by
    have hpt : ∀ i ∈ range 102, ∑ j ∈ range 102,
          ((selW i * selW j : ℤ) : ℝ) *
            ((((Icc 1 hi).filter (fun n => n % 4 = 1 ∧ selD i ∣ n ∧ selD j ∣ n)).card : ℕ) : ℝ) ≤
        ∑ j ∈ range 102,
          ((hi : ℝ) * (100000000 : ℝ) * (((selTermC i j : ℤ) : ℝ) / (100000000000000000000 : ℝ)) +
            ((Int.natAbs (selW i * selW j) : ℤ) : ℝ)) := by
      intro i hi_m; apply sum_le_sum; intro j hj_m
      exact selberg_pair_bound hi i j (mem_range.mp hi_m) (mem_range.mp hj_m)
    calc _ ≤ ∑ i ∈ range 102, ∑ j ∈ range 102,
          ((hi : ℝ) * (100000000 : ℝ) * (((selTermC i j : ℤ) : ℝ) / (100000000000000000000 : ℝ)) +
            ((Int.natAbs (selW i * selW j) : ℤ) : ℝ)) := sum_le_sum hpt
      _ = (hi : ℝ) * (100000000 : ℝ) *
            ((∑ i ∈ range 102, ∑ j ∈ range 102, ((selTermC i j : ℤ) : ℝ)) / (100000000000000000000 : ℝ)) +
          ∑ i ∈ range 102, ∑ j ∈ range 102, ((Int.natAbs (selW i * selW j) : ℤ) : ℝ) := by
          simp_rw [sum_add_distrib, ← mul_sum, ← sum_div]
      _ = _ := by rw [← selSum2D_eq, ← selSum2D_eq]
  have hmR : ((selSum2D selTermC 102 102 : ℤ) : ℝ) ≤ 69446 * (100000000000000 : ℝ) := by
    exact_mod_cast hc.sel_main
  have heR : ((selSum2D (fun i j => (Int.natAbs (selW i * selW j) : ℤ)) 102 102 : ℤ) : ℝ) +
      23 * 100000000 ≤ 1860 * 100000000 := by
    exact_mod_cast hc.sel_err
  have hsplitR : ((u1In 0 hi).card : ℝ) = (Ubig.card : ℝ) + (Usmall.card : ℝ) := by
    exact_mod_cast hsplit.symm
  have hhi0 : (0 : ℝ) ≤ hi := by positivity
  have hmain_scale : (hi : ℝ) * (100000000 : ℝ) *
      (((selSum2D selTermC 102 102 : ℤ) : ℝ) / (100000000000000000000 : ℝ)) ≤
      (100000000 : ℝ) * ((69446 / 1000000 : ℝ) * hi) := by
    have hdiv_le : (((selSum2D selTermC 102 102 : ℤ) : ℝ) / (100000000000000000000 : ℝ)) ≤
        69446 / 1000000 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hdiv_le (show (0 : ℝ) ≤ (hi : ℝ) * 100000000 by positivity)
    linarith
  linarith

end ExtraPrimeBounds

lemma PM_pos : (1 : ℕ) ≤ PM := by unfold PM; norm_num

section TabBounds
variable {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1)
include htab

theorem S2_primesIn_le (lo hi : ℕ) : S2 (primesIn lo hi) ≤ ((s2P tab lo hi : ℚ) : ℝ) := by
  unfold s2P
  simp only [lookD_eq htab]
  split_ifs with h1 h2
  · push_cast; exact (S2_mono (primesIn_sub_accP lo hi)).trans (S2_accP_le lo hi)
  · push_cast
    have hsub : primesIn lo hi ⊆ accP lo PM ∪ primesIn PM hi := by
      intro p hp; simp only [primesIn, accP, mem_filter, mem_Ioc, mem_union] at hp ⊢
      by_cases hpM : p ≤ PM
      · left; exact ⟨⟨hp.1.1, hpM⟩, isPrimeFast_of_prime hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have e1 := S2_mono hsub
    have e2 := S2_union_le (accP lo PM) (primesIn PM hi)
    have e3 := S2_accP_le lo PM
    have e4 := S2_tail_le PM_pos (primesIn PM hi) hi (filter_subset _ _)
    linarith
  · push_cast
    exact S2_tail_le (show 1 ≤ lo by have := PM_pos; unfold PM at *; omega) (primesIn lo hi) hi
      (filter_subset _ _)

theorem S2_u1In_le (lo hi : ℕ) : S2 (u1In lo hi) ≤ ((s2U tab lo hi : ℚ) : ℝ) := by
  unfold s2U
  simp only [lookD_eq htab]
  split_ifs with h1 h2
  · push_cast; exact (S2_mono (u1In_sub_accU lo hi)).trans (S2_accU_le lo hi)
  · push_cast
    have hsub : u1In lo hi ⊆ accU lo PM ∪ u1In PM hi := by
      intro p hp; simp only [u1In, accU, mem_filter, mem_Ioc, mem_union] at hp ⊢
      by_cases hpM : p ≤ PM
      · left; exact ⟨⟨hp.1.1, hpM⟩, isU1Fast_of_isU1 hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have e1 := S2_mono hsub
    have e2 := S2_union_le (accU lo PM) (u1In PM hi)
    have e3 := S2_accU_le lo PM
    have e4 := S2_tail_le PM_pos (u1In PM hi) hi (filter_subset _ _)
    linarith
  · push_cast
    exact S2_tail_le (show 1 ≤ lo by have := PM_pos; unfold PM at *; omega) (u1In lo hi) hi
      (filter_subset _ _)

theorem card_primesIn_le (hc : Tab90Certs) (lo hi : ℕ) : ((primesIn lo hi).card : ℝ) ≤ ((cP tab lo hi : ℚ) : ℝ) := by
  unfold cP
  simp only [lookD_eq htab]
  split_ifs with h1 h2
  · push_cast; exact_mod_cast (card_le_card (primesIn_sub_accP lo hi)).trans (card_accP_le lo hi)
  · push_cast
    have hsub : primesIn lo hi ⊆ accP lo PM ∪ primesIn PM hi := by
      intro p hp; simp only [primesIn, accP, mem_filter, mem_Ioc, mem_union] at hp ⊢
      by_cases hpM : p ≤ PM
      · left; exact ⟨⟨hp.1.1, hpM⟩, isPrimeFast_of_prime hp.2⟩
      · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hcu : ((primesIn lo hi).card : ℝ) ≤ ((accP lo PM).card : ℝ) + ((primesIn PM hi).card : ℝ) := by
      exact_mod_cast (card_le_card hsub).trans (Finset.card_union_le _ _)
    have hacc : ((accP lo PM).card : ℝ) ≤ (((stAt PM).cp - (stAt lo).cp : ℕ) : ℝ) := by
      exact_mod_cast card_accP_le lo PM
    have hpm := card_primesIn_PM_le hc hi
    linarith
  · have hsub : primesIn lo hi ⊆ primesIn PM hi := by
      intro p hp; simp only [primesIn, mem_filter, mem_Ioc] at hp ⊢
      exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    exact (by exact_mod_cast card_le_card hsub : ((primesIn lo hi).card : ℝ) ≤ _).trans
      (card_primesIn_PM_le hc hi)

theorem card_u1In_le (hc : Tab90Certs) (lo hi : ℕ) : ((u1In lo hi).card : ℝ) ≤ ((cU tab lo hi : ℚ) : ℝ) := by
  unfold cU
  simp only [lookD_eq htab]
  split_ifs with h1 h2
  · push_cast; exact_mod_cast (card_le_card (u1In_sub_accU lo hi)).trans (card_accU_le lo hi)
  · rw [Rat.cast_min]
    apply le_min
    · push_cast
      have hsub : u1In lo hi ⊆ accU lo PM ∪ primesIn PM hi := by
        intro p hp; simp only [u1In, accU, primesIn, mem_filter, mem_Ioc, mem_union] at hp ⊢
        by_cases hpM : p ≤ PM
        · left; exact ⟨⟨hp.1.1, hpM⟩, isU1Fast_of_isU1 hp.2⟩
        · right; exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
      have hcu : ((u1In lo hi).card : ℝ) ≤ ((accU lo PM).card : ℝ) + ((primesIn PM hi).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans (Finset.card_union_le _ _)
      have hacc : ((accU lo PM).card : ℝ) ≤ (((stAt PM).cu - (stAt lo).cu : ℕ) : ℝ) := by
        exact_mod_cast card_accU_le lo PM
      have hpm := card_primesIn_PM_le hc hi
      linarith
    · push_cast; exact card_u1In_selberg_le hc lo hi
  · rw [Rat.cast_min]
    apply le_min
    · have hsub : u1In lo hi ⊆ primesIn PM hi := by
        intro p hp; simp only [u1In, primesIn, mem_filter, mem_Ioc] at hp ⊢
        exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
      exact (by exact_mod_cast card_le_card hsub : ((u1In lo hi).card : ℝ) ≤ _).trans
        (card_primesIn_PM_le hc hi)
    · push_cast; exact card_u1In_selberg_le hc lo hi

end TabBounds

-- =========================================================================
-- Part 2D: Admissible mod-168 Pell tail bound
-- =========================================================================

def log3Go (n : Nat) : Nat → Nat → Nat
  | 0, k => k
  | f + 1, k => if 3 ^ (k + 1) ≤ n then log3Go n f (k + 1) else k

def log3C (n : Nat) : Nat := log3Go n 30 0

def pellAdmM (M : Nat) : Nat := min M (36 * (M / 168 + 1))

theorem pell_growth {m x₁ y₁ x₂ y₂ : ℕ} (h₁ : x₁ ^ 2 + 1 = m * y₁ ^ 2)
    (h₂ : x₂ ^ 2 + 1 = m * y₂ ^ 2) (hlt : x₁ < x₂) : 3 * x₁ ≤ x₂ := by
  have H₁ : (x₁ : ℤ) ^ 2 + 1 = m * (y₁ : ℤ) ^ 2 := by exact_mod_cast h₁
  have H₂ : (x₂ : ℤ) ^ 2 + 1 = m * (y₂ : ℤ) ^ 2 := by exact_mod_cast h₂
  have hlt' : (x₁ : ℤ) < x₂ := by exact_mod_cast hlt
  have hx₁ : (0 : ℤ) ≤ x₁ := by positivity
  have hx₂ : (0 : ℤ) ≤ x₂ := by positivity
  have hy₁ : (0 : ℤ) ≤ y₁ := by positivity
  have hy₂ : (0 : ℤ) ≤ y₂ := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  set a : ℤ := m * y₁ * y₂ - x₁ * x₂ with ha
  set c : ℤ := x₂ * y₁ - x₁ * y₂ with hc
  have hnorm : a ^ 2 - m * c ^ 2 = 1 := by
    rw [ha, hc]; linear_combination ((x₂ : ℤ) ^ 2 - m * (y₂ : ℤ) ^ 2) * H₁ - H₂
  have hx₂eq : (x₂ : ℤ) = a * x₁ + m * c * y₁ := by
    rw [ha, hc]; linear_combination (x₂ : ℤ) * H₁
  have hsq : ((x₁ : ℤ) * y₂) ^ 2 < ((x₂ : ℤ) * y₁) ^ 2 := by
    have hyy : (y₁ : ℤ) ^ 2 < (y₂ : ℤ) ^ 2 := by nlinarith
    have : ((x₂ : ℤ) * y₁) ^ 2 - ((x₁ : ℤ) * y₂) ^ 2 = (y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2 := by
      linear_combination (y₁ : ℤ) ^ 2 * H₂ - (y₂ : ℤ) ^ 2 * H₁
    linarith
  have hc1 : 1 ≤ c := by
    have : (x₁ : ℤ) * y₂ < x₂ * y₁ := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    rw [hc]; linarith
  have ha1 : 1 ≤ a := by
    have hsq' : ((x₁ : ℤ) * x₂) ^ 2 < ((m : ℤ) * y₁ * y₂) ^ 2 := by
      have : ((m : ℤ) * y₁ * y₂) ^ 2 = ((x₁ : ℤ) ^ 2 + 1) * ((x₂ : ℤ) ^ 2 + 1) := by
        rw [H₁, H₂]; ring
      rw [this]; nlinarith [sq_nonneg ((x₁ : ℤ)), sq_nonneg ((x₂ : ℤ))]
    have : (x₁ : ℤ) * x₂ < m * y₁ * y₂ := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq'
    rw [ha]; linarith
  have hm1 : (1 : ℤ) ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simp at h₁
    · exact_mod_cast hpos
  have ha2 : 2 ≤ a := by
    by_contra hlt2; have : a = 1 := by omega
    rw [this] at hnorm; nlinarith
  have hmy : (x₁ : ℤ) ≤ m * y₁ := by
    have : ((x₁ : ℤ)) ^ 2 < ((m : ℤ) * y₁) ^ 2 := by
      have : (m : ℤ) * y₁ ^ 2 ≤ (m * y₁) ^ 2 := by nlinarith
      nlinarith
    exact (lt_of_pow_lt_pow_left₀ 2 (by positivity) this).le
  have : (3 : ℤ) * x₁ ≤ x₂ := by rw [hx₂eq]; nlinarith
  exact_mod_cast this

def pellSet (m N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun x => ∃ y ∈ range (x + 1), x ^ 2 + 1 = m * y ^ 2)

lemma mem_pellSet {m N x : ℕ} :
    x ∈ pellSet m N ↔ 1 ≤ x ∧ x ≤ N ∧ ∃ y, x ^ 2 + 1 = m * y ^ 2 := by
  unfold pellSet; simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨⟨h1, h2⟩, y, -, hy⟩; exact ⟨h1, h2, y, hy⟩
  · rintro ⟨h1, h2, y, hy⟩; refine ⟨⟨h1, h2⟩, y, ?_, hy⟩
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0; simp at hy
    · by_contra hge; push Not at hge
      have : (x + 1) ^ 2 ≤ m * y ^ 2 := by
        calc (x + 1) ^ 2 ≤ y ^ 2 := Nat.pow_le_pow_left hge 2
          _ ≤ m * y ^ 2 := Nat.le_mul_of_pos_left _ hm
      nlinarith

def admB (m : ℕ) : Bool :=
  (m % 8 == 1 || m % 8 == 2 || m % 8 == 5) && m % 3 != 0 && m % 7 != 0

private lemma sq_add_one_mod_k (n k : ℕ) : (n ^ 2 + 1) % k = ((n % k) ^ 2 + 1) % k := by
  rw [Nat.add_mod, Nat.pow_mod]; conv_rhs => rw [Nat.add_mod]

lemma admB_of_eq {n p m : ℕ} (h : n ^ 2 + 1 = m * p ^ 2) : admB m = true := by
  have h4 : (n ^ 2 + 1) % 4 ≠ 0 := by
    rw [sq_add_one_mod_k]; have := Nat.mod_lt n (show 0 < 4 by norm_num)
    interval_cases (n % 4) <;> decide
  have h3 : (n ^ 2 + 1) % 3 ≠ 0 := by
    rw [sq_add_one_mod_k]; have := Nat.mod_lt n (show 0 < 3 by norm_num)
    interval_cases (n % 3) <;> decide
  have h7 : (n ^ 2 + 1) % 7 ≠ 0 := by
    rw [sq_add_one_mod_k]; have := Nat.mod_lt n (show 0 < 7 by norm_num)
    interval_cases (n % 7) <;> decide
  have hp : p % 2 = 1 := by
    by_contra hp; have : p % 2 = 0 := by omega
    have h4' : 4 ∣ n ^ 2 + 1 := by
      rw [h]; obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero this
      exact ⟨m * k ^ 2, by rw [hk]; ring⟩
    exact h4 (Nat.mod_eq_zero_of_dvd h4')
  have hp8 : p ^ 2 % 8 = 1 := by
    have : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    rw [Nat.pow_mod]; rcases this with h | h | h | h <;> rw [h]
  have hn8 : (n ^ 2 + 1) % 8 = 1 ∨ (n ^ 2 + 1) % 8 = 2 ∨ (n ^ 2 + 1) % 8 = 5 := by
    rw [sq_add_one_mod_k]; have := Nat.mod_lt n (show 0 < 8 by norm_num)
    interval_cases (n % 8) <;> simp
  have hm8 : m % 8 = (n ^ 2 + 1) % 8 := by
    rw [h, Nat.mul_mod, hp8, mul_one, Nat.mod_mod]
  have hdiv : ∀ l, m % l = 0 → (n ^ 2 + 1) % l = 0 := by
    intro l hl; rw [h]; exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hl) _)
  unfold admB
  have e3 : m % 3 ≠ 0 := fun hz => h3 (hdiv 3 hz)
  have e7 : m % 7 ≠ 0 := fun hz => h7 (hdiv 7 hz)
  rcases hn8 with h1 | h1 | h1 <;> rw [h1] at hm8 <;> simp [hm8, e3, e7]

def R168 : Finset ℕ :=
  (range 168).filter (fun r => (r % 8 == 1 || r % 8 == 2 || r % 8 == 5) && r % 3 != 0 && r % 7 != 0)

lemma R168_card : R168.card = 36 := by decide

lemma mod168_mem_R168_of_admB {m : ℕ} (h : admB m = true) : m % 168 ∈ R168 := by
  unfold admB at h
  simp only [R168, mem_filter, mem_range, Nat.mod_lt _ (show 0 < 168 by norm_num), true_and]
  have h8 : (m % 168) % 8 = m % 8 := Nat.mod_mod_of_dvd m (by norm_num)
  have h3 : (m % 168) % 3 = m % 3 := Nat.mod_mod_of_dvd m (by norm_num)
  have h7 : (m % 168) % 7 = m % 7 := Nat.mod_mod_of_dvd m (by norm_num)
  rw [h8, h3, h7]; exact h

lemma log3Go_ge (n : ℕ) : ∀ f k, k ≤ log3Go n f k := by
  intro f; induction f with
  | zero => intro k; simp [log3Go]
  | succ f ih =>
    intro k; simp only [log3Go]; split_ifs
    · exact (Nat.le_succ k).trans (ih (k + 1))
    · exact le_rfl

lemma log3Go_reach (n m : ℕ) (hm : 3 ^ m ≤ n) : ∀ f k, k ≤ m → m ≤ k + f → m ≤ log3Go n f k := by
  intro f; induction f with
  | zero => intro k hk hkf; simp only [log3Go]; omega
  | succ f ih =>
    intro k hk hkf; simp only [log3Go]
    rcases Nat.lt_or_ge k m with hlt | hge
    · have : 3 ^ (k + 1) ≤ n := (Nat.pow_le_pow_right (by norm_num) hlt).trans hm
      simp only [this, ↓reduceIte]; exact ih (k + 1) hlt (by omega)
    · split_ifs
      · exact (show m ≤ k + 1 by omega).trans (log3Go_ge n f (k + 1))
      · omega

lemma log_le_log3C {N Nhi : ℕ} (h : N ≤ Nhi) (hNhi : Nhi ≤ 160000000) : Nat.log 3 N ≤ log3C Nhi := by
  have hmono : Nat.log 3 N ≤ Nat.log 3 Nhi := Nat.log_mono_right h
  refine hmono.trans ?_
  rcases Nat.eq_zero_or_pos Nhi with h0 | hpos
  · subst h0; simp
  have hm : 3 ^ Nat.log 3 Nhi ≤ Nhi := Nat.pow_log_le_self 3 (by omega)
  have hle30 : Nat.log 3 Nhi ≤ 30 := by
    by_contra hgt; push Not at hgt
    have : 3 ^ 31 ≤ 3 ^ Nat.log 3 Nhi := Nat.pow_le_pow_right (by norm_num) hgt
    norm_num at this; omega
  exact log3Go_reach Nhi _ hm 30 0 (Nat.zero_le _) (by omega)

lemma pellAdmM_mono {a b : ℕ} (h : a ≤ b) : pellAdmM a ≤ pellAdmM b := by
  unfold pellAdmM
  exact min_le_min h (Nat.mul_le_mul_left 36 (Nat.add_le_add_right (Nat.div_le_div_right h) 1))

def pellC2 (N Y : ℕ) : ℕ :=
  pellAdmM ((N * N + 1) / ((Y + 1) * (Y + 1))) +
    pellAdmM ((N * N + 9) / (9 * (Y + 1) * (Y + 1))) * log3C (N / max 1 Y)

lemma card_pellSet_ge_le (m Y : ℕ) (hY : 1 ≤ Y) :
    ∀ N, ((pellSet m N).filter (fun x => Y ≤ x)).card ≤ Nat.log 3 (N / Y) + 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rcases Nat.lt_or_ge N (3 * Y) with hN | hN
    · have : ((pellSet m N).filter (fun x => Y ≤ x)).card ≤ 1 := by
        rw [card_le_one]; intro x hx x' hx'
        rw [mem_filter, mem_pellSet] at hx hx'
        obtain ⟨⟨_, _, y, hy⟩, _⟩ := hx; obtain ⟨⟨_, _, y', hy'⟩, _⟩ := hx'
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := pell_growth hy hy' hlt; omega
        · have := pell_growth hy' hy hlt; omega
      omega
    · have hsplit : (pellSet m N).filter (fun x => Y ≤ x) ⊆
          (pellSet m (N / 3)).filter (fun x => Y ≤ x) ∪
          (pellSet m N).filter (fun x => N / 3 < x) := by
        intro x hx; rw [mem_filter] at hx
        by_cases h : N / 3 < x
        · exact mem_union_right _ (mem_filter.mpr ⟨hx.1, h⟩)
        · apply mem_union_left; rcases hx with ⟨hxP, hxY⟩
          rw [mem_pellSet] at hxP; rw [mem_filter, mem_pellSet]
          exact ⟨⟨hxP.1, by omega, hxP.2.2⟩, hxY⟩
      have hone : ((pellSet m N).filter (fun x => N / 3 < x)).card ≤ 1 := by
        rw [card_le_one]; intro x hx x' hx'
        rw [mem_filter, mem_pellSet] at hx hx'
        obtain ⟨⟨_, _, y, hy⟩, _⟩ := hx; obtain ⟨⟨_, _, y', hy'⟩, _⟩ := hx'
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := pell_growth hy hy' hlt; omega
        · have := pell_growth hy' hy hlt; omega
      have hih := ih (N / 3) (by omega)
      have hdiv_eq : (N / 3) / Y = (N / Y) / 3 := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
      have h3NY : 3 ≤ N / Y := (Nat.le_div_iff_mul_le hY).mpr (by omega)
      have hlog : Nat.log 3 ((N / 3) / Y) + 1 = Nat.log 3 (N / Y) := by
        rw [hdiv_eq, Nat.log_div_base]
        have : 1 ≤ Nat.log 3 (N / Y) := Nat.log_pos (by norm_num) h3NY
        omega
      calc ((pellSet m N).filter (fun x => Y ≤ x)).card
          ≤ ((pellSet m (N / 3)).filter (fun x => Y ≤ x)).card +
              ((pellSet m N).filter (fun x => N / 3 < x)).card :=
            (card_le_card hsplit).trans (Finset.card_union_le _ _)
        _ ≤ Nat.log 3 ((N / 3) / Y) + 1 + 1 := by omega
        _ = Nat.log 3 (N / Y) + 1 := by omega

lemma card_pellSetAbove_le_one {m N Y : ℕ}
    (hm_gt : (N ^ 2 + 9) / (9 * (Y + 1) ^ 2) < m) :
    ((pellSet m N).filter (fun x => ∃ p ∈ Icc (Y + 1) (N + 1), x ^ 2 + 1 = m * p ^ 2)).card ≤ 1 := by
  rw [card_le_one]; intro x hx x' hx'
  simp only [mem_filter, mem_Icc, mem_pellSet] at hx hx'
  obtain ⟨⟨_, hxN, _, _⟩, p, ⟨hp, _⟩, heq⟩ := hx
  obtain ⟨⟨_, hx'N, _, _⟩, p', ⟨hp', _⟩, heq'⟩ := hx'
  by_contra hne
  have hlt_sq : ∀ a b pa pb, a < b → b ≤ N → Y + 1 ≤ pa →
      a ^ 2 + 1 = m * pa ^ 2 → b ^ 2 + 1 = m * pb ^ 2 → False := by
    intro a b pa pb hab hbN hpa ha hb
    have hg := pell_growth ha hb hab
    have h1 : 9 * m * (Y + 1) ^ 2 ≤ 9 * (a ^ 2 + 1) := by
      rw [ha, mul_assoc]; exact Nat.mul_le_mul_left 9 (Nat.mul_le_mul_left m (Nat.pow_le_pow_left hpa 2))
    have h2 : 9 * a ^ 2 ≤ N ^ 2 := by nlinarith
    have h3 : 9 * m * (Y + 1) ^ 2 ≤ N ^ 2 + 9 := by omega
    have hdiv : m ≤ (N ^ 2 + 9) / (9 * (Y + 1) ^ 2) :=
      (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact hlt_sq x x' p p' hlt hx'N hp heq heq'
  · exact hlt_sq x' x p' p hlt hxN hp' heq' heq

theorem pellTail_2tier_le {N Nhi Y : ℕ} (hNNhi : N ≤ Nhi) (hNhi : Nhi ≤ 160000000) (hY : 1 ≤ Y) :
    ((Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1)).card ≤
      pellC2 Nhi Y := by
  set M := (N ^ 2 + 1) / (Y + 1) ^ 2
  set M1 := (N ^ 2 + 9) / (9 * (Y + 1) ^ 2)
  set A := (Icc 1 M).filter (fun m => m % 168 ∈ R168)
  set A1 := (Icc 1 M1).filter (fun m => m % 168 ∈ R168)
  let F : ℕ → Finset ℕ := fun m =>
    (pellSet m N).filter (fun x => ∃ p ∈ Icc (Y + 1) (N + 1), x ^ 2 + 1 = m * p ^ 2)
  have hsub : (Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1) ⊆
      A.biUnion F := by
    intro n hn; simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, p, ⟨hp1, hp2⟩, ⟨m, hm⟩⟩ := hn
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h
      · subst h0; simp at hm
      · exact h
    have hmM : m ≤ M := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      have h1 : (Y + 1) ^ 2 ≤ p * p := by nlinarith
      have h2 : n ^ 2 + 1 ≤ N ^ 2 + 1 := by nlinarith
      calc m * (Y + 1) ^ 2 ≤ m * (p * p) := Nat.mul_le_mul_left _ h1
        _ = n ^ 2 + 1 := by rw [hm]; ring
        _ ≤ N ^ 2 + 1 := h2
    have heq : n ^ 2 + 1 = m * p ^ 2 := by rw [hm]; ring
    simp only [A, F, mem_biUnion, mem_filter, mem_Icc]
    exact ⟨m, ⟨⟨hm1, hmM⟩, mod168_mem_R168_of_admB (admB_of_eq heq)⟩,
      mem_pellSet.mpr ⟨hn1, hnN, p, heq⟩, p, ⟨hp1, hp2⟩, heq⟩
  have hF_le : ∀ m ∈ A, (F m).card ≤ 1 + if m ≤ M1 then Nat.log 3 (N / Y) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp (mem_filter.mp hm).1).1
    split_ifs with hle
    · have hsubY : F m ⊆ (pellSet m N).filter (fun x => Y ≤ x) := by
        intro x hx; simp only [F, mem_filter, mem_Icc] at hx ⊢
        obtain ⟨hxP, p, ⟨hp1, _⟩, heq⟩ := hx
        refine ⟨hxP, ?_⟩
        have : (Y + 1) ^ 2 ≤ x ^ 2 + 1 := by
          calc (Y + 1) ^ 2 = 1 * (Y + 1) ^ 2 := (one_mul _).symm
            _ ≤ m * p ^ 2 := Nat.mul_le_mul hm1 (Nat.pow_le_pow_left hp1 2)
            _ = x ^ 2 + 1 := heq.symm
        nlinarith
      have hc := (card_le_card hsubY).trans (card_pellSet_ge_le m Y hY N)
      omega
    · push Not at hle
      exact (card_pellSetAbove_le_one hle).trans (by omega)
  have hA_le : A.card ≤ pellAdmM M := by
    have hA_M : A.card ≤ M := (card_filter_le _ _).trans (by simp)
    have hA_168 : A.card ≤ 36 * (M / 168 + 1) := by
      rw [← R168_card]; exact card_mod_mem_le M 168 R168
    exact le_min hA_M hA_168
  have hA1_le : A1.card ≤ pellAdmM M1 := by
    have hA1_M : A1.card ≤ M1 := (card_filter_le _ _).trans (by simp)
    have hA1_168 : A1.card ≤ 36 * (M1 / 168 + 1) := by
      rw [← R168_card]; exact card_mod_mem_le M1 168 R168
    exact le_min hA1_M hA1_168
  have hfilt_sub : A.filter (fun m => m ≤ M1) ⊆ A1 := by
    intro m hm; simp only [A, A1, mem_filter, mem_Icc] at hm ⊢
    exact ⟨⟨hm.1.1.1, hm.2⟩, hm.1.2⟩
  have hsum_ite : ∑ m ∈ A, (1 + if m ≤ M1 then Nat.log 3 (N / Y) else 0) ≤
      A.card + A1.card * Nat.log 3 (N / Y) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, sum_ite, sum_const_zero, add_zero,
      sum_const, smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card hfilt_sub)) _
  have hM_le : M ≤ (Nhi * Nhi + 1) / ((Y + 1) * (Y + 1)) := by
    dsimp only [M]; rw [sq, sq]; exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hNNhi hNNhi) 1)
  have hM1_le : M1 ≤ (Nhi * Nhi + 9) / (9 * (Y + 1) * (Y + 1)) := by
    dsimp only [M1]; rw [sq, sq, ← mul_assoc]
    exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul hNNhi hNNhi) 9)
  have hlog_le : Nat.log 3 (N / Y) ≤ log3C (Nhi / max 1 Y) := by
    have hmax : max 1 Y = Y := max_eq_right hY
    rw [hmax]
    exact log_le_log3C (Nat.div_le_div_right hNNhi) ((Nat.div_le_self Nhi Y).trans hNhi)
  calc ((Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1)).card
      ≤ (A.biUnion F).card := card_le_card hsub
    _ ≤ ∑ m ∈ A, (F m).card := card_biUnion_le
    _ ≤ ∑ m ∈ A, (1 + if m ≤ M1 then Nat.log 3 (N / Y) else 0) := sum_le_sum hF_le
    _ ≤ A.card + A1.card * Nat.log 3 (N / Y) := hsum_ite
    _ ≤ pellAdmM M + pellAdmM M1 * Nat.log 3 (N / Y) :=
        Nat.add_le_add hA_le (Nat.mul_le_mul_right _ hA1_le)
    _ ≤ pellC2 Nhi Y := by
        unfold pellC2
        exact Nat.add_le_add (pellAdmM_mono hM_le) (Nat.mul_le_mul (pellAdmM_mono hM1_le) hlog_le)

end PrimeTab90

namespace PrimeTab90

set_option maxHeartbeats 80000000 in
private theorem cert_c0 : evalChunk [17, 29, 53, 150, 180, 200, 250, 1049, 1119, 1265, 1415, 1484, 1566, 1582, 1733, 1789, 1911, 2000, 2110, 2214, 2409, 2450, 2702, 2757, 2984, 3115, 3406, 3742, 3899, 4405, 4691, 5292, 5831, 6634, 7746, 8247, 10000] 2 ⟨1, 0, 250000000000000000000000000000, 0, 0⟩ = expChunk0 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c1 : evalChunk [10955, 12650, 14143, 17889, 20000] 10000 ⟨1229, 608, 452237604339950325970565054317, 13808895351499221636680411994, 9802917188⟩ = expChunk1 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c2 : evalChunk [20500, 22000, 23300, 24800, 25000, 28000, 30000] 20000 ⟨2262, 1124, 452242807186092735905225738029, 13811468870362547399576279751, 19634779340⟩ = expChunk2 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c3 : evalChunk [31000, 32000, 33500, 34000, 38000, 38100, 38300, 40000] 30000 ⟨3245, 1610, 452244454756841274272283228171, 13812283822125372122401777899, 29494243354⟩ = expChunk3 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c4 : evalChunk [44000, 46000, 47900, 50000] 40000 ⟨4203, 2084, 452245254727414275174883776072, 13812680625428356264611599351, 39455664245⟩ = expChunk4 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c5 : evalChunk [54000, 58600, 60000] 50000 ⟨5133, 2548, 452245719942365446801073107524, 13812912857032269209818243378, 49367518020⟩ = expChunk5 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c6 : evalChunk [60200, 64000, 70000] 60000 ⟨6057, 3017, 452246027736153459143499447204, 13813069188268532905766485731, 59339504190⟩ = expChunk6 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c7 : evalChunk [72000, 73200, 78000, 78500, 80000] 70000 ⟨6935, 3448, 452246236964195293126746435380, 13813172080434592275306013329, 68977766326⟩ = expChunk7 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_c8 : evalChunk [84000, 90000] 80000 ⟨7837, 3902, 452246398299672082759802102365, 13813253344584662065544015492, 79086341955⟩ = expChunk8 := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_sel_main : selSum2D selTermC 102 102 ≤ 69446 * (100000000000000 : Int) := by decide +kernel

set_option maxHeartbeats 80000000 in
private theorem cert_sel_err : selSum2D (fun i j => (Int.natAbs (selW i * selW j) : Int)) 102 102 + 23 * 100000000 ≤ 1860 * 100000000 := by decide +kernel

theorem tab90Certs : Tab90Certs :=
  ⟨cert_c0, cert_c1, cert_c2, cert_c3, cert_c4, cert_c5, cert_c6, cert_c7, cert_c8, cert_sel_main, cert_sel_err⟩

end PrimeTab90

namespace Erdos848Mid

open Finset QRPrune PrimeTab90

-- =========================================================================
-- Part 3A: Basic counting definitions & modular arithmetic
-- =========================================================================

def c7 (N : ℕ) : ℕ := (N + 18) / 25
def C7set (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun n => n % 25 = 7)

lemma C7set_card (N : ℕ) : (C7set N).card = c7 N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    have hIcc : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    unfold C7set at ih ⊢
    rw [hIcc, filter_insert]
    unfold c7 at ih ⊢
    split_ifs with h
    · rw [card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

lemma c7_ge_real (N : ℕ) : ((N : ℝ) - 6) / 25 ≤ (c7 N : ℝ) := by
  have h : N ≤ 25 * c7 N + 6 := by unfold c7; omega
  have hR : (N : ℝ) ≤ 25 * (c7 N : ℝ) + 6 := by exact_mod_cast h
  linarith

def IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
instance : DecidablePred IsStar := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def badCount (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (b : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a * b + 1))).card

def classCount (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ := ((Icc 1 N).filter P).card

def vCount (N : ℕ) (P : ℕ → Prop) [DecidablePred P] : ℕ :=
  ((Icc 1 N).filter (fun x => P x ∧ ¬ Squarefree (x * x + 1))).card

def lemCCount (N b : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun x => IsStar x ∧ ¬ Squarefree (x * x + 1) ∧ ¬ Squarefree (x * b + 1))).card

def Witness (N b : ℕ) : Prop := b ∈ Icc 1 N ∧ ¬ Squarefree (b * b + 1)

lemma mod_mul_add_one (a b m : ℕ) : (a * b + 1) % m = ((a % m) * (b % m) + 1) % m := by
  rw [Nat.add_mod, Nat.mul_mod]; conv_rhs => rw [Nat.add_mod]

lemma F2_seven (a b : ℕ) (ha : a % 25 = 7) : 25 ∣ a * b + 1 ↔ b % 25 = 7 := by
  rw [Nat.dvd_iff_mod_eq_zero, mod_mul_add_one, ha]
  have h := Nat.mod_lt b (by norm_num : 25 > 0)
  interval_cases (b % 25) <;> simp

lemma F2_eighteen (a b : ℕ) (ha : a % 25 = 18) : 25 ∣ a * b + 1 ↔ b % 25 = 18 := by
  rw [Nat.dvd_iff_mod_eq_zero, mod_mul_add_one, ha]
  have h := Nat.mod_lt b (by norm_num : 25 > 0)
  interval_cases (b % 25) <;> simp

lemma F3 (a b : ℕ) (ha : a % 25 = 7) (hb : b % 25 = 18) : ¬ 25 ∣ a * b + 1 := by
  rw [F2_seven a b ha, hb]; norm_num

lemma F4_even (a b : ℕ) (h : a % 2 = 0 ∨ b % 2 = 0) : ¬ 2 ∣ a * b + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, mod_mul_add_one]
  rcases h with h | h <;> simp [h]

lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) : ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h; push Not at h; exact h

lemma not_sq_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (hpb : p ∣ b) : ¬ p * p ∣ a * b + 1 := by
  intro h
  have h1 : p ∣ a * b + 1 := dvd_trans (Dvd.intro p rfl) h
  have h2 : p ∣ a * b := dvd_mul_of_dvd_right hpb a
  have : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma prime_sq_dvd_mul_add_one_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c := by
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hcop : Nat.Coprime b (p * p) :=
    Nat.Coprime.mul_right ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb)))
      ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb)))
  set u := ((ZMod.unitOfCoprime b hcop)⁻¹ : (ZMod (p * p))ˣ)
  set c := ((-(u : ZMod (p * p))).val) with hc
  have : NeZero (p * p) := ⟨hpp.ne'⟩
  refine ⟨c, ZMod.val_lt _, fun a => ?_⟩
  have hb : ((b : ZMod (p * p)) * (u : ZMod (p * p))) = 1 := by
    have := Units.mul_inv (ZMod.unitOfCoprime b hcop)
    simp [u, ZMod.coe_unitOfCoprime] at this ⊢
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h' : ((a : ZMod (p * p)) * b + 1) = 0 := by exact_mod_cast h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      have := congrArg (· * (u : ZMod (p * p))) h'
      simp only [add_mul, zero_mul, one_mul, mul_assoc, hb, mul_one] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hc, ← this, ZMod.val_natCast]
  · intro h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      rw [← ZMod.natCast_mod a (p * p), h, hc, ZMod.natCast_zmod_val]
    push_cast
    rw [this, neg_mul, mul_comm (u : ZMod (p * p)) (b : ZMod (p * p)), hb, neg_add_cancel]

-- =========================================================================
-- Part 3B: CRT & Inclusion-Exclusion
-- =========================================================================

lemma card_mod_mem_real (N Q : ℕ) (hQ : 0 < Q) (D : Finset ℕ) (hD : ∀ r ∈ D, r < Q) :
    |(((Icc 1 N).filter (fun a => a % Q ∈ D)).card : ℝ) - D.card * ((N : ℝ) / Q)| ≤ D.card := by
  have hsplit : ((Icc 1 N).filter (fun a => a % Q ∈ D)).card =
      ∑ r ∈ D, ((Icc 1 N).filter (fun a => a % Q = r)).card := by
    rw [← card_biUnion]
    · congr 1; ext a; simp only [mem_filter, mem_biUnion]
      constructor
      · rintro ⟨ha, hD'⟩; exact ⟨a % Q, hD', ha, rfl⟩
      · rintro ⟨r, hr, ha, rfl⟩; exact ⟨ha, hr⟩
    · intro r _ s _ hrs
      rw [Function.onFun, disjoint_left]; intro a ha hb
      simp only [mem_filter] at ha hb; exact hrs (ha.2.symm.trans hb.2)
  rw [hsplit]; push_cast
  calc |∑ r ∈ D, ((((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ)) - D.card * ((N : ℝ) / Q)|
      = |∑ r ∈ D, ((((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) - (N : ℝ) / Q)| := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ∑ r ∈ D, |((((Icc 1 N).filter (fun a => a % Q = r)).card : ℝ) - (N : ℝ) / Q)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ D, (1 : ℝ) := sum_le_sum (fun r hr => card_mod_eq_real N Q r hQ (hD r hr))
    _ = D.card := by simp

section CRT
variable (q t : ℕ) (m : ℕ → ℕ) (Rs : ℕ → Finset ℕ)

def bigMod (T : Finset ℕ) : ℕ := q * ∏ p ∈ T, m p

def resSet (T : Finset ℕ) : Finset ℕ :=
  (range (bigMod q m T)).filter (fun r => r % q = t ∧ ∀ p ∈ T, r % m p ∈ Rs p)

variable {q t m Rs}

lemma mod_bigMod_mod_q (T : Finset ℕ) (a : ℕ) : a % bigMod q m T % q = a % q :=
  Nat.mod_mod_of_dvd a (dvd_mul_right q _)

lemma mod_bigMod_mod_m {T : Finset ℕ} {p : ℕ} (hp : p ∈ T) (a : ℕ) :
    a % bigMod q m T % m p = a % m p :=
  Nat.mod_mod_of_dvd a (dvd_mul_of_dvd_right (dvd_prod_of_mem m hp) q)

lemma cond_iff_resSet (T : Finset ℕ) (hq : 0 < q) (hm : ∀ p ∈ T, 0 < m p) (a : ℕ) :
    (a % q = t ∧ ∀ p ∈ T, a % m p ∈ Rs p) ↔ a % bigMod q m T ∈ resSet q t m Rs T := by
  have hpos : 0 < bigMod q m T := Nat.mul_pos hq (prod_pos (fun p hp => hm p hp))
  simp only [resSet, mem_filter, mem_range, Nat.mod_lt _ hpos, true_and, mod_bigMod_mod_q]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun p hp => by rw [mod_bigMod_mod_m hp]; exact h2 p hp⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun p hp => by have := h2 p hp; rwa [mod_bigMod_mod_m hp] at this⟩

theorem card_resSet (T : Finset ℕ) (hq : 0 < q) (ht : t < q)
    (hm : ∀ p ∈ T, 0 < m p) (hR : ∀ p ∈ T, ∀ r ∈ Rs p, r < m p)
    (hcopq : ∀ p ∈ T, Nat.Coprime q (m p))
    (hcop : ∀ p ∈ T, ∀ p' ∈ T, p ≠ p' → Nat.Coprime (m p) (m p')) :
    (resSet q t m Rs T).card = ∏ p ∈ T, (Rs p).card := by
  induction T using Finset.induction_on with
  | empty =>
    have : resSet q t m Rs ∅ = {t} := by
      ext r
      simp only [resSet, bigMod, prod_empty, mul_one, mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hr, h, -⟩; rwa [Nat.mod_eq_of_lt hr] at h
      · rintro rfl; exact ⟨ht, Nat.mod_eq_of_lt ht, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    rw [this]; simp
  | insert p T hpT ih =>
    have ih' := ih (fun p' hp' => hm p' (mem_insert_of_mem hp'))
      (fun p' hp' => hR p' (mem_insert_of_mem hp')) (fun p' hp' => hcopq p' (mem_insert_of_mem hp'))
      (fun a ha b hb hab => hcop a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
    rw [prod_insert hpT, ← ih']
    set Q' := bigMod q m T
    have hQ'pos : 0 < Q' := Nat.mul_pos hq (prod_pos (fun p' hp' => hm p' (mem_insert_of_mem hp')))
    have hmp : 0 < m p := hm p (mem_insert_self p T)
    have hcopQ : Nat.Coprime Q' (m p) := by
      apply Nat.coprime_mul_iff_left.mpr
      refine ⟨hcopq p (mem_insert_self p T), ?_⟩
      rw [Nat.coprime_prod_left_iff]; intro p' hp'
      exact hcop p' (mem_insert_of_mem hp') p (mem_insert_self p T) (fun h => hpT (h ▸ hp'))
    have hbig : bigMod q m (insert p T) = Q' * m p := by
      simp only [bigMod, Q', prod_insert hpT]; ring
    rw [mul_comm, ← card_product]
    apply card_bij (fun r _ => (r % Q', r % m p))
    · intro r hr
      simp only [resSet, mem_filter, mem_range, hbig] at hr
      simp only [mem_product, resSet, mem_filter, mem_range]
      refine ⟨⟨Nat.mod_lt _ hQ'pos, ?_, ?_⟩, ?_⟩
      · rw [mod_bigMod_mod_q]; exact hr.2.1
      · intro p' hp'; rw [mod_bigMod_mod_m hp']; exact hr.2.2 p' (mem_insert_of_mem hp')
      · exact hr.2.2 p (mem_insert_self p T)
    · intro r hr r' hr' h
      simp only [Prod.mk.injEq] at h
      simp only [resSet, mem_filter, mem_range, hbig] at hr hr'
      have := (Nat.modEq_and_modEq_iff_modEq_mul hcopQ).mp ⟨h.1, h.2⟩
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hr.1, Nat.mod_eq_of_lt hr'.1] at this
    · intro ⟨u, v⟩ huv
      simp only [mem_product, resSet, mem_filter, mem_range] at huv
      obtain ⟨⟨hu, hut, huT⟩, hv⟩ := huv
      have hvm : v < m p := hR p (mem_insert_self p T) v hv
      let k := Nat.chineseRemainder hcopQ u v
      refine ⟨k.1 % (Q' * m p), ?_, ?_⟩
      · simp only [resSet, mem_filter, mem_range, hbig]
        have hk1 : k.1 % (Q' * m p) % Q' = u := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right Q' (m p))]
          have := k.2.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hu]
        have hk2 : k.1 % (Q' * m p) % m p = v := by
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left (m p) Q')]
          have := k.2.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hvm]
        refine ⟨Nat.mod_lt _ (Nat.mul_pos hQ'pos hmp), ?_, ?_⟩
        · rw [← mod_bigMod_mod_q (m := m) T, hk1]; exact hut
        · intro p' hp'
          rcases mem_insert.mp hp' with rfl | hp''
          · rw [hk2]; exact hv
          · rw [← mod_bigMod_mod_m (q := q) hp'', hk1]; exact huT p' hp''
      · simp only [Prod.mk.injEq]
        constructor
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right Q' (m p))]
          have := k.2.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hu]
        · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left (m p) Q')]
          have := k.2.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hvm]

end CRT

lemma sum_powerset_alt (P : Finset ℕ) (x : ℕ → ℝ) :
    ∑ T ∈ P.powerset.filter (·.Nonempty), (-1 : ℝ) ^ (T.card + 1) * ∏ p ∈ T, x p =
      1 - ∏ p ∈ P, (1 - x p) := by
  have h := Finset.prod_add (fun p => -x p) (fun _ => (1 : ℝ)) P
  simp only [prod_const_one, mul_one] at h
  have h' : ∏ p ∈ P, (1 - x p) = ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p := by
    rw [show (fun p => 1 - x p) = (fun p => -x p + 1) by ext; ring, h]
    apply sum_congr rfl; intro T _; rw [prod_neg]
  rw [h', ← sum_filter_add_sum_filter_not P.powerset (·.Nonempty)]
  have hempty : ∑ T ∈ P.powerset.filter (fun T => ¬ T.Nonempty), (-1 : ℝ) ^ T.card * ∏ p ∈ T, x p = 1 := by
    rw [show P.powerset.filter (fun T => ¬ T.Nonempty) = {∅} by
      ext T; simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset _, h⟩⟩]
    simp
  rw [hempty]
  have : ∀ T ∈ P.powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (T.card + 1) * ∏ p ∈ T, x p = -((-1 : ℝ) ^ T.card * ∏ p ∈ T, x p) := fun _ _ => by ring
  rw [sum_congr rfl this, sum_neg_distrib]; ring

lemma sum_powerset_prod (P : Finset ℕ) (y : ℕ → ℝ) :
    ∑ T ∈ P.powerset.filter (·.Nonempty), ∏ p ∈ T, y p = ∏ p ∈ P, (1 + y p) - 1 := by
  have h := Finset.prod_add y (fun _ => (1 : ℝ)) P
  simp only [prod_const_one, mul_one] at h
  rw [show (fun p => 1 + y p) = (fun p => y p + 1) by ext; ring, h,
    ← sum_filter_add_sum_filter_not P.powerset (·.Nonempty)]
  rw [show P.powerset.filter (fun T => ¬ T.Nonempty) = {∅} by
      ext T; simp only [mem_filter, mem_powerset, not_nonempty_iff_eq_empty, mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ empty_subset _, h⟩⟩]
  simp

theorem card_union_abs (N q t : ℕ) (m : ℕ → ℕ) (Rs : ℕ → Finset ℕ) (P : Finset ℕ)
    (hq : 0 < q) (ht : t < q)
    (hm : ∀ p ∈ P, 0 < m p) (hR : ∀ p ∈ P, ∀ r ∈ Rs p, r < m p)
    (hcopq : ∀ p ∈ P, Nat.Coprime q (m p))
    (hcop : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Nat.Coprime (m p) (m p')) :
    |(((Icc 1 N).filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p)).card : ℝ) -
      (N : ℝ) / q * (1 - ∏ p ∈ P, (1 - ((Rs p).card : ℝ) / m p))| ≤
        ∏ p ∈ P, (1 + ((Rs p).card : ℝ)) - 1 := by
  classical
  let S : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun a => a % q = t ∧ a % m p ∈ Rs p)
  have hunion : (Icc 1 N).filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p) = P.biUnion S := by
    ext a; simp only [mem_filter, mem_biUnion, S]
    exact ⟨fun ⟨ha, h1, p, hp, h2⟩ => ⟨p, hp, ha, h1, h2⟩, fun ⟨p, hp, ha, h1, h2⟩ => ⟨ha, h1, p, hp, h2⟩⟩
  have hinter : ∀ T (hT : T.Nonempty), T ⊆ P →
      T.inf' hT S = (Icc 1 N).filter (fun a => a % bigMod q m T ∈ resSet q t m Rs T) := by
    intro T hT hTP; ext a; rw [mem_inf']; simp only [S, mem_filter]
    rw [← cond_iff_resSet T hq (fun p hp => hm p (hTP hp))]
    exact ⟨fun h => let ⟨p0, hp0⟩ := hT; ⟨(h p0 hp0).1, (h p0 hp0).2.1, fun p hp => (h p hp).2.2⟩,
           fun ⟨ha, h1, h2⟩ p hp => ⟨ha, h1, h2 p hp⟩⟩
  have hT : ∀ T ∈ P.powerset.filter (·.Nonempty),
      |(-1 : ℝ) ^ (T.card + 1) * (((Icc 1 N).filter
          (fun a => a % bigMod q m T ∈ resSet q t m Rs T)).card : ℝ) -
        (-1 : ℝ) ^ (T.card + 1) * ((N : ℝ) / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p)| ≤
          ∏ p ∈ T, ((Rs p).card : ℝ) := by
    intro T hTm; simp only [mem_filter, mem_powerset] at hTm
    have hTP := hTm.1
    have hpos : 0 < bigMod q m T := Nat.mul_pos hq (prod_pos (fun p hp => hm p (hTP hp)))
    have hD : ∀ r ∈ resSet q t m Rs T, r < bigMod q m T := fun r hr => (mem_range.mp (mem_filter.mp hr).1)
    have hc := card_mod_mem_real N (bigMod q m T) hpos (resSet q t m Rs T) hD
    have hcard := card_resSet T hq ht (fun p hp => hm p (hTP hp)) (fun p hp => hR p (hTP hp))
      (fun p hp => hcopq p (hTP hp)) (fun p hp p' hp' => hcop p (hTP hp) p' (hTP hp'))
    rw [hcard] at hc
    have hbigR : ((bigMod q m T : ℕ) : ℝ) = (q : ℝ) * ∏ p ∈ T, (m p : ℝ) := by
      simp only [bigMod, Nat.cast_mul, Nat.cast_prod]
    have hmain : ((∏ p ∈ T, (Rs p).card : ℕ) : ℝ) * ((N : ℝ) / ((bigMod q m T : ℕ) : ℝ)) =
        (N : ℝ) / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p := by
      rw [hbigR, Nat.cast_prod, prod_div_distrib]; ring
    rw [hmain, Nat.cast_prod] at hc
    rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hc
  rw [hunion]
  have hIE := inclusion_exclusion_card_biUnion P S
  have hIE' : ((P.biUnion S).card : ℝ) = ∑ T ∈ P.powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (T.card + 1) * (((Icc 1 N).filter
          (fun a => a % bigMod q m T ∈ resSet q t m Rs T)).card : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hIE
    simp only [Int.cast_natCast] at this
    rw [this]; push_cast
    rw [← sum_coe_sort (P.powerset.filter (·.Nonempty))]
    apply sum_congr rfl; intro T _
    rw [hinter T.1 (mem_filter.mp T.2).2 (mem_powerset.mp (mem_filter.mp T.2).1)]
  have hmainE : (N : ℝ) / q * (1 - ∏ p ∈ P, (1 - ((Rs p).card : ℝ) / m p)) =
      ∑ T ∈ P.powerset.filter (·.Nonempty),
        (-1 : ℝ) ^ (T.card + 1) * ((N : ℝ) / q * ∏ p ∈ T, ((Rs p).card : ℝ) / m p) := by
    rw [← sum_powerset_alt, mul_sum]; apply sum_congr rfl; intro T _; ring
  rw [hIE', hmainE, ← sum_sub_distrib, ← sum_powerset_prod]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hT)

theorem card_union_le (N q t : ℕ) (m : ℕ → ℕ) (Rs : ℕ → Finset ℕ) (P : Finset ℕ)
    (hq : 0 < q) (ht : t < q) (hm : ∀ p ∈ P, 0 < m p) (hR : ∀ p ∈ P, ∀ r ∈ Rs p, r < m p)
    (hcopq : ∀ p ∈ P, Nat.Coprime q (m p))
    (hcop : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Nat.Coprime (m p) (m p')) :
    (((Icc 1 N).filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p)).card : ℝ) ≤
      (N : ℝ) / q * (1 - ∏ p ∈ P, (1 - ((Rs p).card : ℝ) / m p)) +
        (∏ p ∈ P, (1 + ((Rs p).card : ℝ)) - 1) := by
  have := card_union_abs N q t m Rs P hq ht hm hR hcopq hcop
  rw [abs_le] at this; linarith [this.2]

theorem card_union_ge (N q t : ℕ) (m : ℕ → ℕ) (Rs : ℕ → Finset ℕ) (P : Finset ℕ)
    (hq : 0 < q) (ht : t < q) (hm : ∀ p ∈ P, 0 < m p) (hR : ∀ p ∈ P, ∀ r ∈ Rs p, r < m p)
    (hcopq : ∀ p ∈ P, Nat.Coprime q (m p))
    (hcop : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → Nat.Coprime (m p) (m p')) :
    (N : ℝ) / q * (1 - ∏ p ∈ P, (1 - ((Rs p).card : ℝ) / m p)) -
        (∏ p ∈ P, (1 + ((Rs p).card : ℝ)) - 1) ≤
      (((Icc 1 N).filter (fun a => a % q = t ∧ ∃ p ∈ P, a % m p ∈ Rs p)).card : ℝ) := by
  have := card_union_abs N q t m Rs P hq ht hm hR hcopq hcop
  rw [abs_le] at this; linarith [this.1]

lemma card_three_le {A X B C : Finset ℕ} (hX : X ⊆ A) (hB : B ⊆ A) (hC : C ⊆ A)
    (hXB : Disjoint X B) (hXC : Disjoint X C) (hBC : Disjoint B C) :
    X.card + B.card + C.card ≤ A.card := by
  rw [← card_union_of_disjoint hXB, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hXC, hBC⟩)]
  exact card_le_card (union_subset (union_subset hX hB) hC)

lemma ie_mono (P : Finset ℕ) (Rs : ℕ → Finset ℕ) (c : ℕ) (hc : c ≤ 4)
    (hP : ∀ p ∈ P, p.Prime) (hRc : ∀ p ∈ P, (Rs p).card ≤ c) :
    (1 - ∏ p ∈ P, (1 - ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ))) ≤
        1 - ∏ p ∈ P, (1 - (c : ℝ) / (p * p)) ∧
      ∏ p ∈ P, (1 + ((Rs p).card : ℝ)) ≤ ((1 + c : ℕ) : ℝ) ^ P.card := by
  constructor
  · have : ∏ p ∈ P, (1 - (c : ℝ) / (p * p)) ≤
        ∏ p ∈ P, (1 - ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ)) := by
      apply prod_le_prod
      · intro p hp
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
        have : (c : ℝ) ≤ 4 := by exact_mod_cast hc
        rw [sub_nonneg, div_le_one (by positivity)]; nlinarith
      · intro p hp
        have hRp : ((Rs p).card : ℝ) ≤ c := by exact_mod_cast hRc p hp
        push_cast; have : (0 : ℝ) < p * p := by have := (hP p hp).pos; positivity
        gcongr
    linarith
  · rw [← prod_const]; apply prod_le_prod
    · intro _ _; positivity
    · intro p hp; have hRp : ((Rs p).card : ℝ) ≤ c := by exact_mod_cast hRc p hp
      push_cast; linarith

-- =========================================================================
-- Part 3C: Root sets, class sieve, badCount_le_with_tail
-- =========================================================================

def witRoots (b p : ℕ) : Finset ℕ := (range (p * p)).filter (fun r => p * p ∣ r * b + 1)
def sqRoots (p : ℕ) : Finset ℕ := (range (p * p)).filter (fun r => p * p ∣ r * r + 1)

lemma witRoots_sub (b p : ℕ) : witRoots b p ⊆ range (p * p) := filter_subset _ _
lemma sqRoots_sub (p : ℕ) : sqRoots p ⊆ range (p * p) := filter_subset _ _

lemma mod_mem_witRoots {b p : ℕ} (hp : 0 < p) (a : ℕ) :
    a % (p * p) ∈ witRoots b p ↔ p * p ∣ a * b + 1 := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hmod : (a % (p * p)) * b + 1 ≡ a * b + 1 [MOD p * p] :=
    Nat.ModEq.add_right 1 (Nat.ModEq.mul_right b (Nat.mod_modEq a _))
  simp only [witRoots, mem_filter, mem_range, Nat.mod_lt a hpp, true_and]
  exact Nat.ModEq.dvd_iff hmod dvd_rfl

lemma mod_mem_sqRoots {p : ℕ} (hp : 0 < p) (a : ℕ) :
    a % (p * p) ∈ sqRoots p ↔ p * p ∣ a * a + 1 := by
  have hpp : 0 < p * p := Nat.mul_pos hp hp
  have hmod : (a % (p * p)) * (a % (p * p)) + 1 ≡ a * a + 1 [MOD p * p] :=
    Nat.ModEq.add_right 1 (Nat.ModEq.mul (Nat.mod_modEq a _) (Nat.mod_modEq a _))
  simp only [sqRoots, mem_filter, mem_range, Nat.mod_lt a hpp, true_and]
  exact Nat.ModEq.dvd_iff hmod dvd_rfl

lemma card_witRoots_le {b p : ℕ} (hp : p.Prime) : (witRoots b p).card ≤ 1 := by
  by_cases hpb : p ∣ b
  · have : witRoots b p = ∅ := by
      rw [witRoots, filter_eq_empty_iff]; intro r _; exact not_sq_dvd_of_dvd hp hpb
    rw [this]; simp
  · obtain ⟨c, -, hc⟩ := prime_sq_dvd_mul_add_one_iff hp hpb
    rw [card_le_one]; intro r hr r' hr'
    simp only [witRoots, mem_filter, mem_range] at hr hr'
    have h1 := (hc r).mp hr.2; have h2 := (hc r').mp hr'.2
    rw [Nat.mod_eq_of_lt hr.1] at h1; rw [Nat.mod_eq_of_lt hr'.1] at h2; omega

lemma card_witRoots_le_one_of_gt_sqrt {N b p : ℕ} (hp : p.Prime) (hN : N < p * p) :
    ((Icc 1 N).filter (fun a => a % (p * p) ∈ witRoots b p)).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_Icc] at hx hy
  have hcard := card_witRoots_le (b := b) hp
  rw [card_le_one] at hcard
  have heq := hcard (x % (p * p)) hx.2 (y % (p * p)) hy.2
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  exact heq

lemma card_sqRoots_le {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : (sqRoots p).card ≤ 2 := by
  have hpp : 1 ≤ p * p := Nat.mul_pos hp.pos hp.pos
  have hpc : ¬ p ∣ p * p - 1 := by
    intro h
    have h1 : p ∣ p * p - (p * p - 1) := Nat.dvd_sub (dvd_mul_right p p) h
    rw [Nat.sub_sub_self hpp] at h1; exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  have := sqrtCount_oddPrimePow_le (e := 2) hp hodd hpc
  unfold sqrtCount at this; rw [pow_two] at this
  refine le_trans (card_le_card ?_) this
  intro r hr; simp only [sqRoots, mem_filter, mem_range] at hr ⊢
  refine ⟨hr.1, ?_⟩
  rw [Nat.mod_eq_of_lt (Nat.sub_lt hpp one_pos)]
  obtain ⟨k, hk⟩ := hr.2
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; simp at hk)
  have : r * r = (p * p) * (k - 1) + (p * p - 1) := by
    have : p * p * k = p * p * (k - 1) + p * p := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hk1)]
    omega
  rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hpp one_pos)]

lemma prime_mod_four_of_sq_dvd {p x : ℕ} (hp : p.Prime) (h : p * p ∣ x * x + 1) : p % 4 = 1 := by
  have hdvd : p ∣ x * x + 1 := dvd_trans (dvd_mul_right p p) h
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : x * x % 4 = 0 ∨ x * x % 4 = 1 := by
      rcases Nat.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk <;> ring_nf <;> omega
    omega
  have h3 : p % 4 ≠ 3 := by
    have := Fact.mk hp
    apply ZMod.mod_four_ne_three_of_sq_eq_neg_one (y := (x : ZMod p))
    have : ((x * x + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this; linear_combination this
  rcases Nat.Prime.eq_two_or_odd hp with h2 | h2
  · exact absurd h2 hp2
  · omega

lemma isU1_of_sq_dvd {p x : ℕ} (hp : p.Prime) (h : p * p ∣ x * x + 1) (hx : IsStar x) : IsU1 p := by
  have h4 := prime_mod_four_of_sq_dvd hp h
  refine ⟨hp, h4, ?_⟩
  by_contra hlt; push Not at hlt
  have hp5 : p = 5 := by
    interval_cases p <;> first | rfl | omega | (exfalso; norm_num at hp)
  subst hp5
  have h25 : (x * x + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd (by simpa using h)
  have hx25 : (x * x + 1) % 25 = ((x % 25) * (x % 25) + 1) % 25 := mod_mul_add_one x x 25
  have : x % 25 < 25 := Nat.mod_lt _ (by norm_num)
  rw [hx25] at h25
  unfold IsStar at hx
  interval_cases hr : x % 25 <;> omega

lemma isU1_odd {p : ℕ} (h : IsU1 p) : p ≠ 2 := by have := h.2.1; omega

def smallP (z : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : Finset ℕ :=
  (range (z + 1)).filter (fun p => p.Prime ∧ Q p)
def midP (z w : ℕ) (Q : ℕ → Prop) [DecidablePred Q] : Finset ℕ :=
  (Ioc z w).filter (fun p => p.Prime ∧ Q p)

lemma coprime_sq_of_primes {p p' : ℕ} (hp : p.Prime) (hp' : p'.Prime) (h : p ≠ p') :
    Nat.Coprime (p * p) (p' * p') := by
  have := (Nat.coprime_primes hp hp').mpr h
  have h2 : Nat.Coprime (p * p) p' := Nat.coprime_mul_iff_left.mpr ⟨this, this⟩
  exact Nat.Coprime.mul_right h2 h2

lemma card_single_le (N q t p : ℕ) (R : Finset ℕ) (hq : 0 < q) (ht : t < q) (hp : 0 < p)
    (hR : R ⊆ range (p * p)) (hcop : Nat.Coprime q p) :
    (((Icc 1 N).filter (fun a => a % q = t ∧ a % (p * p) ∈ R)).card : ℝ) ≤
      (R.card : ℝ) * ((N : ℝ) / q / (p * p)) + R.card := by
  have h := card_union_le N q t (fun p => p * p) (fun _ => R) {p} hq ht
    (by simp [hp.ne']) (fun p' hp' r hr => by rw [mem_singleton] at hp'; subst hp'; exact mem_range.mp (hR hr))
    (fun p' hp' => by rw [mem_singleton] at hp'; subst hp'; exact Nat.Coprime.mul_right hcop hcop)
    (fun p₁ h₁ p₂ h₂ hne => by rw [mem_singleton] at h₁ h₂; exact absurd (h₁.trans h₂.symm) hne)
  have hset : (Icc 1 N).filter (fun a => a % q = t ∧ ∃ p' ∈ ({p} : Finset ℕ), a % (p' * p') ∈ R) =
      (Icc 1 N).filter (fun a => a % q = t ∧ a % (p * p) ∈ R) := by
    apply filter_congr; intro a _; simp
  rw [hset] at h; simp only [prod_singleton, Nat.cast_mul] at h
  have : (N : ℝ) / q * (1 - (1 - (R.card : ℝ) / (p * p))) + (1 + (R.card : ℝ) - 1) =
      (R.card : ℝ) * ((N : ℝ) / q / (p * p)) + R.card := by ring
  linarith

theorem classSieve_le (N q t z w c : ℕ) (Rs : ℕ → Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q]
    (hq : 0 < q) (ht : t < q) (hc : c ≤ 4)
    (hRs : ∀ p, Rs p ⊆ range (p * p)) (hRc : ∀ p, p.Prime → Q p → (Rs p).card ≤ c)
    (hcop : ∀ p, p.Prime → Q p → Nat.Coprime q p) :
    (((Icc 1 N).filter (fun a => a % q = t ∧
        ∃ p ≤ w, p.Prime ∧ Q p ∧ a % (p * p) ∈ Rs p)).card : ℝ) ≤
      (N : ℝ) / q * (1 - ∏ p ∈ smallP z Q, (1 - (c : ℝ) / (p * p))) +
        (((1 + c : ℕ) : ℝ) ^ (smallP z Q).card - 1) +
        ∑ p ∈ midP z w Q, ((c : ℝ) * ((N : ℝ) / q / (p * p)) + c) := by
  classical
  set A := (Icc 1 N).filter (fun a => a % q = t ∧ ∃ p ∈ smallP z Q, a % (p * p) ∈ Rs p)
  set B : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun a => a % q = t ∧ a % (p * p) ∈ Rs p)
  have hsub : (Icc 1 N).filter (fun a => a % q = t ∧
      ∃ p ≤ w, p.Prime ∧ Q p ∧ a % (p * p) ∈ Rs p) ⊆ A ∪ (midP z w Q).biUnion B := by
    intro a ha; simp only [mem_filter] at ha
    obtain ⟨ha1, hat, p, hpw, hp, hQ, hR⟩ := ha
    by_cases hpz : p ≤ z
    · exact mem_union_left _ (by simp only [A, mem_filter, smallP, mem_range]; exact ⟨ha1, hat, p, ⟨by omega, hp, hQ⟩, hR⟩)
    · exact mem_union_right _ (by simp only [mem_biUnion, B, mem_filter, midP, mem_Ioc]; exact ⟨p, ⟨⟨by omega, hpw⟩, hp, hQ⟩, ha1, hat, hR⟩)
  have hcard : (((Icc 1 N).filter (fun a => a % q = t ∧
      ∃ p ≤ w, p.Prime ∧ Q p ∧ a % (p * p) ∈ Rs p)).card : ℝ) ≤
      (A.card : ℝ) + ∑ p ∈ midP z w Q, ((B p).card : ℝ) := by
    exact_mod_cast ((card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left (card_biUnion_le (s := midP z w Q) (t := B)) _)
  have hsmallP : ∀ p ∈ smallP z Q, p.Prime ∧ Q p := fun p hp => (mem_filter.mp hp).2
  have hA := card_union_le N q t (fun p => p * p) Rs (smallP z Q) hq ht
    (fun p hp => Nat.mul_pos (hsmallP p hp).1.pos (hsmallP p hp).1.pos)
    (fun p _ r hr => mem_range.mp (hRs p hr))
    (fun p hp => Nat.Coprime.mul_right (hcop p (hsmallP p hp).1 (hsmallP p hp).2)
      (hcop p (hsmallP p hp).1 (hsmallP p hp).2))
    (fun p hp p' hp' hne => coprime_sq_of_primes (hsmallP p hp).1 (hsmallP p' hp').1 hne)
  have hmono := ie_mono (smallP z Q) Rs c hc (fun p hp => (hsmallP p hp).1)
    (fun p hp => hRc p (hsmallP p hp).1 (hsmallP p hp).2)
  have hA' : (A.card : ℝ) ≤ (N : ℝ) / q * (1 - ∏ p ∈ smallP z Q, (1 - (c : ℝ) / (p * p))) +
      (((1 + c : ℕ) : ℝ) ^ (smallP z Q).card - 1) := by
    have : (N : ℝ) / q * (1 - ∏ p ∈ smallP z Q, (1 - ((Rs p).card : ℝ) / ((p * p : ℕ) : ℝ))) ≤
        (N : ℝ) / q * (1 - ∏ p ∈ smallP z Q, (1 - (c : ℝ) / (p * p))) :=
      mul_le_mul_of_nonneg_left hmono.1 (by positivity)
    linarith [hmono.2]
  have hB : ∀ p ∈ midP z w Q, ((B p).card : ℝ) ≤ (c : ℝ) * ((N : ℝ) / q / (p * p)) + c := by
    intro p hp; have hpQ := (mem_filter.mp hp).2
    have h := card_single_le N q t p (Rs p) hq ht hpQ.1.pos (hRs p) (hcop p hpQ.1 hpQ.2)
    have hRp : ((Rs p).card : ℝ) ≤ c := by exact_mod_cast hRc p hpQ.1 hpQ.2
    have : (0 : ℝ) ≤ (N : ℝ) / q / (p * p) := by positivity
    calc ((B p).card : ℝ) ≤ ((Rs p).card : ℝ) * ((N : ℝ) / q / (p * p)) + (Rs p).card := h
      _ ≤ _ := by gcongr
  have := sum_le_sum hB
  linarith

def midSet (N b pc Y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => ∃ p ≤ Y, p.Prime ∧ pc < p ∧ a % (p * p) ∈ witRoots b p)

def resPart (N b q t pc : ℕ) (excl : Finset ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun a => a % q = t ∧ ∃ p ≤ pc, p.Prime ∧ p ∉ excl ∧ a % (p * p) ∈ witRoots b p)

lemma witness_cover_pred (N b q pc Y : ℕ) (Tset excl : Finset ℕ) (Pa : ℕ → Prop) [DecidablePred Pa]
    (hT : ∀ a, Pa a → a % q ∈ Tset) (hexcl : ∀ a, Pa a → ∀ p ∈ excl, ¬ p * p ∣ a * b + 1) :
    (Icc 1 N).filter (fun a => Pa a ∧ ¬ Squarefree (a * b + 1)) ⊆
      (Tset.biUnion (fun t => resPart N b q t pc excl) ∪ midSet N b pc Y) ∪ exSetPred Pa N b Y := by
  intro a ha; simp only [mem_filter, mem_Icc] at ha
  obtain ⟨⟨ha1, haN⟩, hPa, hsq⟩ := ha
  obtain ⟨p, hp, hd⟩ := exists_prime_sq_dvd hsq
  have hpe : p ∉ excl := fun h => hexcl a hPa p h hd
  have hR : a % (p * p) ∈ witRoots b p := (mod_mem_witRoots hp.pos a).mpr hd
  by_cases hpc : p ≤ pc
  · exact mem_union_left _ (mem_union_left _ (by
      simp only [mem_biUnion, resPart, mem_filter, mem_Icc]
      exact ⟨a % q, hT a hPa, ⟨ha1, haN⟩, rfl, p, hpc, hp, hpe, hR⟩))
  by_cases hpY : p ≤ Y
  · exact mem_union_left _ (mem_union_right _ (by
      simp only [midSet, mem_filter, mem_Icc]; exact ⟨⟨ha1, haN⟩, p, hpY, hp, by omega, hR⟩))
  · exact mem_union_right _ (by
      simp only [exSetPred, mem_filter, mem_Icc]
      have h1 : p ≤ a * b + 1 := le_trans (Nat.le_mul_self p) (Nat.le_of_dvd (Nat.succ_pos _) hd)
      have h2 : a * b + 1 ≤ N * b + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right b haN) 1
      exact ⟨⟨ha1, haN⟩, hPa, p, ⟨by omega, h1.trans h2⟩, hp, hd⟩)

lemma card_midSet_le (N b pc Y : ℕ) :
    ((midSet N b pc Y).card : ℝ) ≤ (N : ℝ) * S2 (primesIn pc Y) + ((primesIn pc Y).card : ℝ) := by
  have h := classSieve_le N 1 0 pc Y 1 (witRoots b) (fun p => pc < p) one_pos one_pos
    (by norm_num) (witRoots_sub b) (fun p hp _ => card_witRoots_le hp)
    (fun p _ _ => Nat.coprime_one_left p)
  have hsmall : smallP pc (fun p => pc < p) = ∅ := by
    rw [smallP, filter_eq_empty_iff]; intro p hp; simp only [mem_range] at hp; omega
  rw [hsmall] at h
  simp only [prod_empty, sub_self, mul_zero, card_empty, pow_zero, zero_add, Nat.cast_one,
    Nat.mod_one, true_and, div_one, one_mul] at h
  have hmid : midP pc Y (fun p => pc < p) = primesIn pc Y := by
    ext p; simp only [midP, primesIn, mem_filter, mem_Ioc]; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, h.1.1⟩⟩
  rw [hmid] at h
  have hsum : ∑ p ∈ primesIn pc Y, ((N : ℝ) / ((p : ℝ) * p) + 1) =
      (N : ℝ) * S2 (primesIn pc Y) + ((primesIn pc Y).card : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, S2, mul_sum]
    congr 1; apply sum_congr rfl; intro p _; ring
  have hset : midSet N b pc Y = (Icc 1 N).filter (fun a => ∃ p ≤ Y, p.Prime ∧ pc < p ∧ a % (p * p) ∈ witRoots b p) := rfl
  rw [hset]; linarith

lemma card_resPart_le (N b q t z pc : ℕ) (excl : Finset ℕ) (hq : 0 < q) (ht : t < q)
    (hcop : ∀ p, p.Prime → p ∉ excl → Nat.Coprime q p) :
    ((resPart N b q t pc excl).card : ℝ) ≤
      (N : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z pc)) +
        ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z pc).card : ℝ)) := by
  have h := classSieve_le N q t z pc 1 (witRoots b) (· ∉ excl) hq ht (by norm_num)
    (witRoots_sub b) (fun p hp _ => card_witRoots_le hp) hcop
  simp only [Nat.cast_one, one_mul, Nat.reduceAdd, Nat.cast_ofNat] at h
  have hsub : midP z pc (· ∉ excl) ⊆ primesIn z pc := by
    intro p hp; simp only [midP, primesIn, mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
  have hsum_le : ∑ p ∈ midP z pc (· ∉ excl), ((N : ℝ) / q / ((p : ℝ) * p) + 1) ≤
      ∑ p ∈ primesIn z pc, ((N : ℝ) / q / ((p : ℝ) * p) + 1) :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hsum_eq : ∑ p ∈ primesIn z pc, ((N : ℝ) / q / ((p : ℝ) * p) + 1) =
      (N : ℝ) / q * S2 (primesIn z pc) + ((primesIn z pc).card : ℝ) := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, S2, mul_sum]
    congr 1; apply sum_congr rfl; intro p _; ring
  unfold resPart
  linarith

lemma card_primesIn_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (primesIn a b).card + (primesIn b c).card = (primesIn a c).card := by
  rw [← card_union_of_disjoint]
  · congr 1; ext p; simp only [primesIn, mem_union, mem_filter, mem_Ioc]; constructor
    · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩) <;> exact ⟨⟨by omega, by omega⟩, hp⟩
    · rintro ⟨⟨h1, h2⟩, hp⟩; by_cases h : p ≤ b
      · exact Or.inl ⟨⟨h1, h⟩, hp⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
  · rw [disjoint_left]; intro p h1 h2; simp only [primesIn, mem_filter, mem_Ioc] at h1 h2; omega

lemma card_midSet_le_sharp (N b pc sq Y : ℕ) (hsq : N ≤ sq * sq) (hpc_sq : pc ≤ sq) (hsq_Y : sq ≤ Y) :
    ((midSet N b pc Y).card : ℝ) ≤ (N : ℝ) * S2 (primesIn pc sq) + ((primesIn pc Y).card : ℝ) := by
  let B : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun a => a % (p * p) ∈ witRoots b p)
  have hsub : midSet N b pc Y ⊆ midSet N b pc sq ∪ (primesIn sq Y).biUnion B := by
    intro a ha; simp only [midSet, mem_filter, mem_Icc] at ha
    obtain ⟨haI, p, hpY, hp, hpc, hR⟩ := ha
    by_cases hpsq : p ≤ sq
    · exact mem_union_left _ (by simp only [midSet, mem_filter, mem_Icc]; exact ⟨haI, p, hpsq, hp, hpc, hR⟩)
    · exact mem_union_right _ (by
        simp only [mem_biUnion, primesIn, B, mem_filter, mem_Ioc, mem_Icc]
        exact ⟨p, ⟨⟨by omega, hpY⟩, hp⟩, haI, hR⟩)
  have hB : ((primesIn sq Y).biUnion B).card ≤ (primesIn sq Y).card := by
    calc ((primesIn sq Y).biUnion B).card ≤ ∑ p ∈ primesIn sq Y, (B p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ primesIn sq Y, 1 := by
        apply sum_le_sum; intro p hp
        simp only [primesIn, mem_filter, mem_Ioc] at hp
        have hNlt : N < p * p := by nlinarith
        exact card_witRoots_le_one_of_gt_sqrt hp.2 hNlt
      _ = (primesIn sq Y).card := by simp
  have hcardN : (midSet N b pc Y).card ≤ (midSet N b pc sq).card + (primesIn sq Y).card :=
    ((card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hB _)
  have hcardR : ((midSet N b pc Y).card : ℝ) ≤ ((midSet N b pc sq).card : ℝ) + ((primesIn sq Y).card : ℝ) := by
    exact_mod_cast hcardN
  have h1 := card_midSet_le N b pc sq
  have hsp : ((primesIn pc sq).card : ℝ) + ((primesIn sq Y).card : ℝ) = ((primesIn pc Y).card : ℝ) := by
    exact_mod_cast card_primesIn_split pc sq Y hpc_sq hsq_Y
  linarith

lemma card_resPart_le_sharp (N b q t z sq Y : ℕ) (excl : Finset ℕ) (hq : 0 < q) (ht : t < q)
    (hcop : ∀ p, p.Prime → p ∉ excl → Nat.Coprime q p)
    (hsq : N ≤ sq * sq) (hz_sq : z ≤ sq) (hsq_Y : sq ≤ Y) :
    ((resPart N b q t Y excl).card : ℝ) ≤
      (N : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z sq)) +
        ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z Y).card : ℝ)) := by
  let B : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun a => a % (p * p) ∈ witRoots b p)
  have hsub : resPart N b q t Y excl ⊆ resPart N b q t sq excl ∪ (primesIn sq Y).biUnion B := by
    intro a ha; simp only [resPart, mem_filter, mem_Icc] at ha
    obtain ⟨haI, hat, p, hpY, hp, hpe, hR⟩ := ha
    by_cases hpsq : p ≤ sq
    · exact mem_union_left _ (by simp only [resPart, mem_filter, mem_Icc]; exact ⟨haI, hat, p, hpsq, hp, hpe, hR⟩)
    · exact mem_union_right _ (by
        simp only [mem_biUnion, primesIn, B, mem_filter, mem_Ioc, mem_Icc]
        exact ⟨p, ⟨⟨by omega, hpY⟩, hp⟩, haI, hR⟩)
  have hB : ((primesIn sq Y).biUnion B).card ≤ (primesIn sq Y).card := by
    calc ((primesIn sq Y).biUnion B).card ≤ ∑ p ∈ primesIn sq Y, (B p).card := card_biUnion_le
      _ ≤ ∑ _p ∈ primesIn sq Y, 1 := by
        apply sum_le_sum; intro p hp
        simp only [primesIn, mem_filter, mem_Ioc] at hp
        have hNlt : N < p * p := by nlinarith
        exact card_witRoots_le_one_of_gt_sqrt hp.2 hNlt
      _ = (primesIn sq Y).card := by simp
  have hcardN : (resPart N b q t Y excl).card ≤ (resPart N b q t sq excl).card + (primesIn sq Y).card :=
    ((card_le_card hsub).trans (Finset.card_union_le _ _)).trans (Nat.add_le_add_left hB _)
  have hcardR : ((resPart N b q t Y excl).card : ℝ) ≤ ((resPart N b q t sq excl).card : ℝ) + ((primesIn sq Y).card : ℝ) := by
    exact_mod_cast hcardN
  have h1 := card_resPart_le N b q t z sq excl hq ht hcop
  have hsp : ((primesIn z sq).card : ℝ) + ((primesIn sq Y).card : ℝ) = ((primesIn z Y).card : ℝ) := by
    exact_mod_cast card_primesIn_split z sq Y hz_sq hsq_Y
  linarith

theorem badCount_le_with_tail_sharp (N b q z pc sq Y : ℕ) (Tset excl : Finset ℕ) (Pa : ℕ → Prop)
    [DecidablePred Pa] (Btail : ℝ)
    (hq : 0 < q) (hTq : ∀ t ∈ Tset, t < q)
    (hcop : ∀ p, p.Prime → p ∉ excl → Nat.Coprime q p)
    (hT : ∀ a, Pa a → a % q ∈ Tset) (hexcl : ∀ a, Pa a → ∀ p ∈ excl, ¬ p * p ∣ a * b + 1)
    (hsq : N ≤ sq * sq) (hpc_sq : pc ≤ sq) (hsq_Y : sq ≤ Y)
    (htail : ((exSetPred Pa N b Y).card : ℝ) ≤ Btail) :
    (badCount N Pa b : ℝ) ≤
      (Tset.card : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z pc)) * N +
      (Tset.card : ℝ) * ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z pc).card : ℝ)) +
      S2 (primesIn pc sq) * N + ((primesIn pc Y).card : ℝ) + Btail := by
  have hc := card_le_card (witness_cover_pred N b q pc Y Tset excl Pa hT hexcl)
  have h1 := Finset.card_union_le (Tset.biUnion (fun t => resPart N b q t pc excl) ∪ midSet N b pc Y)
    (exSetPred Pa N b Y)
  have h1' := Finset.card_union_le (Tset.biUnion (fun t => resPart N b q t pc excl)) (midSet N b pc Y)
  have h2 := card_biUnion_le (s := Tset) (t := fun t => resPart N b q t pc excl)
  have hcN : badCount N Pa b ≤ ∑ t ∈ Tset, (resPart N b q t pc excl).card +
      (midSet N b pc Y).card + (exSetPred Pa N b Y).card := by unfold badCount; omega
  have hcR : (badCount N Pa b : ℝ) ≤ ∑ t ∈ Tset, ((resPart N b q t pc excl).card : ℝ) +
      ((midSet N b pc Y).card : ℝ) + ((exSetPred Pa N b Y).card : ℝ) := by exact_mod_cast hcN
  have hres : ∑ t ∈ Tset, ((resPart N b q t pc excl).card : ℝ) ≤
      (Tset.card : ℝ) * ((N : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z pc)) +
        ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z pc).card : ℝ))) := by
    calc ∑ t ∈ Tset, ((resPart N b q t pc excl).card : ℝ)
        ≤ ∑ _t ∈ Tset, ((N : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z pc)) +
            ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z pc).card : ℝ))) :=
          sum_le_sum (fun t ht => card_resPart_le N b q t z pc excl hq (hTq t ht) hcop)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hres' : (Tset.card : ℝ) * ((N : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z pc)) +
        ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z pc).card : ℝ))) =
      (Tset.card : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z pc)) * N +
      (Tset.card : ℝ) * ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z pc).card : ℝ)) := by ring
  have hmid := card_midSet_le_sharp N b pc sq Y hsq hpc_sq hsq_Y
  linarith

theorem badCount_single_le_sharp (N b q t0 z sq Y : ℕ) (excl : Finset ℕ) (Pa : ℕ → Prop)
    [DecidablePred Pa] (Btail : ℝ)
    (hq : 0 < q) (ht0 : t0 < q)
    (hcop : ∀ p, p.Prime → p ∉ excl → Nat.Coprime q p)
    (hT : ∀ a, Pa a → a % q = t0) (hexcl : ∀ a, Pa a → ∀ p ∈ excl, ¬ p * p ∣ a * b + 1)
    (hsq : N ≤ sq * sq) (hz_sq : z ≤ sq) (hsq_Y : sq ≤ Y)
    (htail : ((exSetPred Pa N b Y).card : ℝ) ≤ Btail) :
    (badCount N Pa b : ℝ) ≤
      (1 : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z sq)) * N +
      ((2 : ℝ) ^ (smallP z (· ∉ excl)).card - 1 + ((primesIn z Y).card : ℝ)) + Btail := by
  have hcov := witness_cover_pred N b q Y Y {t0} excl Pa (fun a ha => by rw [mem_singleton]; exact hT a ha) hexcl
  have hmid0 : midSet N b Y Y = ∅ := by
    rw [midSet, filter_eq_empty_iff]; intro a _; rintro ⟨p, hp1, _, hp2, _⟩; omega
  rw [hmid0, union_empty, singleton_biUnion] at hcov
  have hcN : badCount N Pa b ≤ (resPart N b q t0 Y excl).card + (exSetPred Pa N b Y).card :=
    (card_le_card hcov).trans (Finset.card_union_le _ _)
  have hcR : (badCount N Pa b : ℝ) ≤ ((resPart N b q t0 Y excl).card : ℝ) + ((exSetPred Pa N b Y).card : ℝ) := by
    exact_mod_cast hcN
  have hres := card_resPart_le_sharp N b q t0 z sq Y excl hq ht0 hcop hsq hz_sq hsq_Y
  have heq : (N : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z sq)) =
      (1 : ℝ) / q * (1 - ∏ p ∈ smallP z (· ∉ excl), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn z sq)) * N := by ring
  linarith

-- =========================================================================
-- Part 3D: Sharp sqrt-threshold sqRoots bounds + vCount_odd_23_le + caseII_le
-- =========================================================================

lemma sqRoots_complement {q r : ℕ} (hq : IsU1 q) (hr : r ∈ sqRoots q) :
    q * q - r ∈ sqRoots q ∧ q * q - r ≠ r := by
  simp only [sqRoots, mem_filter, mem_range] at hr ⊢
  have hq_odd : (q * q) % 2 = 1 := by
    have hq4 := hq.2.1; have hq2 : q % 2 = 1 := by omega
    rw [Nat.mul_mod, hq2]
  have hr_pos : 1 ≤ r := by
    by_contra h0; push Not at h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr; simp at hr
    have := hq.2.2; omega
  have hsub_lt : q * q - r < q * q := by omega
  have hne : q * q - r ≠ r := by omega
  have hdvd : q * q ∣ (q * q - r) * (q * q - r) + 1 := by
    have hZ : ((r * r + 1 : ℕ) : ZMod (q * q)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr.2
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hr.1.le] at hZ ⊢
    have hqq : ((q : ZMod (q * q)) * q) = 0 := by exact_mod_cast (ZMod.natCast_self (q * q))
    linear_combination hZ + ((q : ZMod (q * q)) * q - 2 * (r : ZMod (q * q))) * hqq
  exact ⟨⟨hsub_lt, hdvd⟩, hne⟩

lemma sqRoots_eq_pair {q x y : ℕ} (hq : IsU1 q) (hx : x ∈ sqRoots q) (hy : y ∈ sqRoots q) :
    y = x ∨ y = q * q - x := by
  obtain ⟨hcomp, hne⟩ := sqRoots_complement hq hx
  have hsub : ({x, q * q - x} : Finset ℕ) ⊆ sqRoots q := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl; exact hx; exact hcomp
  have hcard2 : ({x, q * q - x} : Finset ℕ).card = 2 := card_pair hne.symm
  have hle2 : (sqRoots q).card ≤ 2 := card_sqRoots_le hq.1 (isU1_odd hq)
  have heq : ({x, q * q - x} : Finset ℕ) = sqRoots q := eq_of_subset_of_card_le hsub (by omega)
  rw [← heq, mem_insert, mem_singleton] at hy
  exact hy

lemma card_sqRoots_odd_le_one {N q : ℕ} (hq : IsU1 q) (hN : N < q * q) :
    ((Icc 1 N).filter (fun x => x % 2 = 1 ∧ x % (q * q) ∈ sqRoots q)).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_Icc] at hx hy
  have hx_lt : x < q * q := by omega
  have hy_lt : y < q * q := by omega
  rw [Nat.mod_eq_of_lt hx_lt] at hx
  rw [Nat.mod_eq_of_lt hy_lt] at hy
  rcases sqRoots_eq_pair hq hx.2.2 hy.2.2 with rfl | hcomp
  · rfl
  · exfalso
    have hq_odd : (q * q) % 2 = 1 := by
      have hq4 := hq.2.1; have hq2 : q % 2 = 1 := by omega
      rw [Nat.mul_mod, hq2]
    omega

lemma card_sqRoots_le_one_of_gt_sqrt2 {N q : ℕ} (hq : IsU1 q) (hN : 2 * N < q * q) :
    ((Icc 1 N).filter (fun x => x % (q * q) ∈ sqRoots q)).card ≤ 1 := by
  rw [card_le_one]
  intro x hx y hy
  simp only [mem_filter, mem_Icc] at hx hy
  have hx_lt : x < q * q := by omega
  have hy_lt : y < q * q := by omega
  rw [Nat.mod_eq_of_lt hx_lt] at hx
  rw [Nat.mod_eq_of_lt hy_lt] at hy
  rcases sqRoots_eq_pair hq hx.2 hy.2 with rfl | hcomp
  · rfl
  · exfalso; omega

def vPellSet (N Y : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => ∃ p ∈ Icc (Y + 1) (N + 1), p * p ∣ n ^ 2 + 1)

lemma smallP_17_no5 : smallP 17 (· ∉ ({5} : Finset ℕ)) = {2, 3, 7, 11, 13, 17} := by
  decide +kernel
lemma smallP_17_no25 : smallP 17 (· ∉ ({2, 5} : Finset ℕ)) = {3, 7, 11, 13, 17} := by
  decide +kernel
lemma smallP_29_u1 : smallP 29 IsU1 = {13, 17, 29} := by
  decide +kernel

def prodNo5Q : ℚ :=
  ([2, 3, 7, 11, 13, 17] : List ℕ).foldl (fun acc p => acc * (1 - 1 / ((p : ℚ) * p))) 1
def prodNo25Q : ℚ :=
  ([3, 7, 11, 13, 17] : List ℕ).foldl (fun acc p => acc * (1 - 1 / ((p : ℚ) * p))) 1
def prodU29Q : ℚ :=
  ([13, 17, 29] : List ℕ).foldl (fun acc p => acc * (1 - 2 / ((p : ℚ) * p))) 1

lemma prod_smallP_17_no5 :
    ∏ p ∈ smallP 17 (· ∉ ({5} : Finset ℕ)), (1 - 1 / ((p : ℝ) * p)) = (prodNo5Q : ℝ) := by
  rw [smallP_17_no5]; unfold prodNo5Q; norm_num

lemma card_smallP_17_no5 : (smallP 17 (· ∉ ({5} : Finset ℕ))).card = 6 := by
  rw [smallP_17_no5]; decide

lemma prod_smallP_17_no25 :
    ∏ p ∈ smallP 17 (· ∉ ({2, 5} : Finset ℕ)), (1 - 1 / ((p : ℝ) * p)) = (prodNo25Q : ℝ) := by
  rw [smallP_17_no25]; unfold prodNo25Q; norm_num

lemma card_smallP_17_no25 : (smallP 17 (· ∉ ({2, 5} : Finset ℕ))).card = 5 := by
  rw [smallP_17_no25]; decide

lemma prod_smallP_29_u1 :
    ∏ p ∈ smallP 29 IsU1, (1 - 2 / ((p : ℝ) * p)) = (prodU29Q : ℝ) := by
  rw [smallP_29_u1]; unfold prodU29Q; norm_num

lemma card_smallP_29_u1 : (smallP 29 IsU1).card = 3 := by
  rw [smallP_29_u1]; decide

-- Sharp vCount bound for Case III.1 (q_main = 2, r = 1) and Case III.2 (q_main = 4, r ∈ {1, 3})!
theorem vCount_odd_23_le {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1) (htc : Tab90Certs)
    {N Nhi q_main r p_mid sq Yp : ℕ}
    (hNNhi : N ≤ Nhi) (hNhi : Nhi ≤ 160000000) (hYp1 : 1 ≤ Yp)
    (hq : q_main = 2 ∨ q_main = 4) (hr_lt : r < q_main) (hr_odd : r % 2 = 1)
    (hsq_ge : Nhi ≤ sq * sq) (_hmid_sq : p_mid ≤ sq) (_hsq_Yp : sq ≤ Yp) :
    (vCount N (fun x => IsStar x ∧ x % q_main = r) : ℝ) ≤
      ((1 / (q_main : ℝ) - 2 / ((25 * q_main : ℕ) : ℝ)) * (1 - (prodU29Q : ℝ)) +
        (2 / (q_main : ℝ)) * ((s2U tab 29 p_mid : ℚ) : ℝ) +
        2 * ((s2U tab p_mid sq : ℚ) : ℝ)) * (N : ℝ) +
      (3 * ((3 : ℝ) ^ 3 - 1) + 2 * ((cU tab 29 p_mid : ℚ) : ℝ) +
        2 * ((cU tab p_mid sq : ℚ) : ℝ) + ((cU tab sq Yp : ℚ) : ℝ) +
        (pellC2 Nhi Yp : ℝ)) := by
  set S_small := (Icc 1 N).filter (fun x => IsStar x ∧ x % q_main = r ∧
    ∃ p ∈ smallP 29 IsU1, x % (p * p) ∈ sqRoots p)
  let B_mid : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun x => x % q_main = r ∧ x % (p * p) ∈ sqRoots p)
  let B_big1 : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun x => x % (p * p) ∈ sqRoots p)
  let B_big2 : ℕ → Finset ℕ := fun p => (Icc 1 N).filter (fun x => x % 2 = 1 ∧ x % (p * p) ∈ sqRoots p)
  have hcov : (Icc 1 N).filter (fun x => (IsStar x ∧ x % q_main = r) ∧ ¬ Squarefree (x * x + 1)) ⊆
      (((S_small ∪ (u1In 29 p_mid).biUnion B_mid) ∪ (u1In p_mid sq).biUnion B_big1) ∪
        (u1In sq Yp).biUnion B_big2) ∪ vPellSet N Yp := by
    intro x hx; simp only [mem_filter, mem_Icc] at hx
    obtain ⟨⟨hx1, hxN⟩, ⟨hstar, hxr⟩, hsqf⟩ := hx
    obtain ⟨p, hp, hd⟩ := exists_prime_sq_dvd hsqf
    have hU := isU1_of_sq_dvd hp hd hstar
    have hR : x % (p * p) ∈ sqRoots p := (mod_mem_sqRoots hp.pos x).mpr hd
    by_cases hp29 : p ≤ 29
    · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
      dsimp only [S_small]; rw [mem_filter, mem_Icc]
      refine ⟨⟨hx1, hxN⟩, hstar, hxr, p, ?_, hR⟩
      simp only [smallP, mem_filter, mem_range]; exact ⟨by omega, hp, hU⟩
    by_cases hp500 : p ≤ p_mid
    · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_right
      simp only [mem_biUnion, u1In, B_mid, mem_filter, mem_Ioc, mem_Icc]
      exact ⟨p, ⟨⟨by omega, hp500⟩, hU⟩, ⟨hx1, hxN⟩, hxr, hR⟩
    by_cases hpsq : p ≤ sq
    · apply mem_union_left; apply mem_union_left; apply mem_union_right
      simp only [mem_biUnion, u1In, B_big1, mem_filter, mem_Ioc, mem_Icc]
      exact ⟨p, ⟨⟨by omega, hpsq⟩, hU⟩, ⟨hx1, hxN⟩, hR⟩
    by_cases hpYp : p ≤ Yp
    · apply mem_union_left; apply mem_union_right
      simp only [mem_biUnion, u1In, B_big2, mem_filter, mem_Ioc, mem_Icc]
      have hx_odd : x % 2 = 1 := by rcases hq with rfl | rfl <;> omega
      exact ⟨p, ⟨⟨by omega, hpYp⟩, hU⟩, ⟨hx1, hxN⟩, hx_odd, hR⟩
    · apply mem_union_right
      simp only [vPellSet, mem_filter, mem_Icc]
      have h1 : p * p ≤ x * x + 1 := Nat.le_of_dvd (Nat.succ_pos _) hd
      have h2 : x * x + 1 ≤ N * N + 1 := Nat.add_le_add_right (Nat.mul_le_mul hxN hxN) 1
      have h3 : p ≤ N + 1 := by
        by_contra hc; push Not at hc; have : (N + 2) * (N + 2) ≤ p * p := Nat.mul_le_mul hc hc; nlinarith
      exact ⟨⟨hx1, hxN⟩, p, ⟨by omega, h3⟩, by rw [pow_two]; exact hd⟩
  have hcardR : (vCount N (fun x => IsStar x ∧ x % q_main = r) : ℝ) ≤
      (S_small.card : ℝ) + ∑ p ∈ u1In 29 p_mid, ((B_mid p).card : ℝ) +
      ∑ p ∈ u1In p_mid sq, ((B_big1 p).card : ℝ) + ∑ p ∈ u1In sq Yp, ((B_big2 p).card : ℝ) +
      ((vPellSet N Yp).card : ℝ) := by
    have h1 := card_le_card hcov
    have u1 := Finset.card_union_le (((S_small ∪ (u1In 29 p_mid).biUnion B_mid) ∪ (u1In p_mid sq).biUnion B_big1) ∪ (u1In sq Yp).biUnion B_big2) (vPellSet N Yp)
    have u2 := Finset.card_union_le ((S_small ∪ (u1In 29 p_mid).biUnion B_mid) ∪ (u1In p_mid sq).biUnion B_big1) ((u1In sq Yp).biUnion B_big2)
    have u3 := Finset.card_union_le (S_small ∪ (u1In 29 p_mid).biUnion B_mid) ((u1In p_mid sq).biUnion B_big1)
    have u4 := Finset.card_union_le S_small ((u1In 29 p_mid).biUnion B_mid)
    have b1 := card_biUnion_le (s := u1In 29 p_mid) (t := B_mid)
    have b2 := card_biUnion_le (s := u1In p_mid sq) (t := B_big1)
    have b3 := card_biUnion_le (s := u1In sq Yp) (t := B_big2)
    have hN : vCount N (fun x => IsStar x ∧ x % q_main = r) ≤
        S_small.card + ∑ p ∈ u1In 29 p_mid, (B_mid p).card +
        ∑ p ∈ u1In p_mid sq, (B_big1 p).card + ∑ p ∈ u1In sq Yp, (B_big2 p).card +
        (vPellSet N Yp).card := by unfold vCount; dsimp only; omega
    exact_mod_cast hN
  -- Step 1: Bound S_small via A - B7 - B18
  have hcop25 : Nat.Coprime q_main 25 := by rcases hq with rfl | rfl <;> decide
  obtain ⟨t7, ht7_lt, hcrt7⟩ := crt_class hcop25 hr_lt (show 7 < 25 by decide)
  obtain ⟨t18, ht18_lt, hcrt18⟩ := crt_class hcop25 hr_lt (show 18 < 25 by decide)
  have hcop_q : ∀ p ∈ smallP 29 IsU1, Nat.Coprime q_main (p * p) := by
    intro p hp; have hU := (mem_filter.mp hp).2.2
    have hcop1 : Nat.Coprime q_main p := by
      rcases hq with rfl | rfl
      · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hU.1).mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hU.2.2; omega))
      · change Nat.Coprime (2 ^ 2) p; apply Nat.Coprime.pow_left 2
        exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hU.1).mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hU.2.2; omega))
    exact Nat.Coprime.mul_right hcop1 hcop1
  have hcop_25q : ∀ p ∈ smallP 29 IsU1, Nat.Coprime (q_main * 25) (p * p) := by
    intro p hp; have hU := (mem_filter.mp hp).2.2
    have hcop5 : Nat.Coprime 25 p := by
      change Nat.Coprime (5 ^ 2) p; apply Nat.Coprime.pow_left 2
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hU.1).mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hU.2.2; omega))
    exact Nat.Coprime.mul_left (hcop_q p hp) (Nat.Coprime.mul_right hcop5 hcop5)
  have hsmall_pr : ∀ p ∈ smallP 29 IsU1, p.Prime ∧ IsU1 p := fun p hp => (mem_filter.mp hp).2
  set A := (Icc 1 N).filter (fun x => x % q_main = r ∧ ∃ p ∈ smallP 29 IsU1, x % (p * p) ∈ sqRoots p)
  set B7 := (Icc 1 N).filter (fun x => x % (q_main * 25) = t7 ∧ ∃ p ∈ smallP 29 IsU1, x % (p * p) ∈ sqRoots p)
  set B18 := (Icc 1 N).filter (fun x => x % (q_main * 25) = t18 ∧ ∃ p ∈ smallP 29 IsU1, x % (p * p) ∈ sqRoots p)
  have h3le : S_small.card + B7.card + B18.card ≤ A.card := by
    apply card_three_le
    · intro x hx; simp only [S_small, A, mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.2⟩
    · intro x hx; simp only [B7, A, mem_filter] at hx ⊢; exact ⟨hx.1, ((hcrt7 x).mp hx.2.1).1, hx.2.2⟩
    · intro x hx; simp only [B18, A, mem_filter] at hx ⊢; exact ⟨hx.1, ((hcrt18 x).mp hx.2.1).1, hx.2.2⟩
    · rw [disjoint_left]; intro x hx1 hx2; simp only [S_small, B7, mem_filter] at hx1 hx2
      exact hx1.2.1.1 ((hcrt7 x).mp hx2.2.1).2
    · rw [disjoint_left]; intro x hx1 hx2; simp only [S_small, B18, mem_filter] at hx1 hx2
      exact hx1.2.1.2 ((hcrt18 x).mp hx2.2.1).2
    · rw [disjoint_left]; intro x hx1 hx2; simp only [B7, B18, mem_filter] at hx1 hx2
      have h7 := ((hcrt7 x).mp hx1.2.1).2; have h18 := ((hcrt18 x).mp hx2.2.1).2; omega
  have hA_le := card_union_le N q_main r (fun p => p * p) sqRoots (smallP 29 IsU1) (by omega) hr_lt
    (fun p hp => Nat.mul_pos (hsmall_pr p hp).1.pos (hsmall_pr p hp).1.pos)
    (fun p _ r' hr' => mem_range.mp (sqRoots_sub p hr'))
    hcop_q (fun p hp p' hp' hne => coprime_sq_of_primes (hsmall_pr p hp).1 (hsmall_pr p' hp').1 hne)
  have hB7_ge := card_union_ge N (q_main * 25) t7 (fun p => p * p) sqRoots (smallP 29 IsU1) (by omega) ht7_lt
    (fun p hp => Nat.mul_pos (hsmall_pr p hp).1.pos (hsmall_pr p hp).1.pos)
    (fun p _ r' hr' => mem_range.mp (sqRoots_sub p hr'))
    hcop_25q (fun p hp p' hp' hne => coprime_sq_of_primes (hsmall_pr p hp).1 (hsmall_pr p' hp').1 hne)
  have hB18_ge := card_union_ge N (q_main * 25) t18 (fun p => p * p) sqRoots (smallP 29 IsU1) (by omega) ht18_lt
    (fun p hp => Nat.mul_pos (hsmall_pr p hp).1.pos (hsmall_pr p hp).1.pos)
    (fun p _ r' hr' => mem_range.mp (sqRoots_sub p hr'))
    hcop_25q (fun p hp p' hp' hne => coprime_sq_of_primes (hsmall_pr p hp).1 (hsmall_pr p' hp').1 hne)
  have h3leR : (S_small.card : ℝ) ≤ (A.card : ℝ) - (B7.card : ℝ) - (B18.card : ℝ) := by
    have : (S_small.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h3le
    linarith
  have hmono := ie_mono (smallP 29 IsU1) sqRoots 2 (by norm_num)
    (fun p hp => (hsmall_pr p hp).1) (fun p hp => card_sqRoots_le (hsmall_pr p hp).1 (isU1_odd (hsmall_pr p hp).2))
  have hS_small : (S_small.card : ℝ) ≤
      (1 / (q_main : ℝ) - 2 / ((25 * q_main : ℕ) : ℝ)) * (1 - (prodU29Q : ℝ)) * (N : ℝ) +
        3 * ((3 : ℝ) ^ 3 - 1) := by
    have hcoeff_nn : (0 : ℝ) ≤ (N : ℝ) / q_main - 2 * ((N : ℝ) / ((q_main * 25 : ℕ) : ℝ)) := by
      have hqR : (0 : ℝ) < q_main := by exact_mod_cast (show 0 < q_main by omega)
      push_cast; rw [show (N : ℝ) / q_main - 2 * ((N : ℝ) / ((q_main : ℝ) * 25)) = 23 / 25 * ((N : ℝ) / q_main) by ring]
      positivity
    have h1 : ((N : ℝ) / q_main - 2 * ((N : ℝ) / ((q_main * 25 : ℕ) : ℝ))) *
          (1 - ∏ p ∈ smallP 29 IsU1, (1 - ((sqRoots p).card : ℝ) / ((p * p : ℕ) : ℝ))) ≤
        ((N : ℝ) / q_main - 2 * ((N : ℝ) / ((q_main * 25 : ℕ) : ℝ))) *
          (1 - ∏ p ∈ smallP 29 IsU1, (1 - (2 : ℝ) / ((p : ℝ) * p))) :=
      mul_le_mul_of_nonneg_left hmono.1 hcoeff_nn
    rw [prod_smallP_29_u1] at h1
    have h2 : ∏ p ∈ smallP 29 IsU1, (1 + ((sqRoots p).card : ℝ)) ≤ (3 : ℝ) ^ 3 := by
      have := hmono.2; rw [card_smallP_29_u1] at this; exact_mod_cast this
    have hqeq : ((q_main * 25 : ℕ) : ℝ) = ((25 * q_main : ℕ) : ℝ) := by push_cast; ring
    have hcomb : ((N : ℝ) / q_main - 2 * ((N : ℝ) / ((q_main * 25 : ℕ) : ℝ))) * (1 - (prodU29Q : ℝ)) =
        (1 / (q_main : ℝ) - 2 / ((25 * q_main : ℕ) : ℝ)) * (1 - (prodU29Q : ℝ)) * (N : ℝ) := by
      rw [hqeq]; ring
    linarith
  -- Step 2: 41 < p ≤ p_mid
  have hmid : ∑ p ∈ u1In 29 p_mid, ((B_mid p).card : ℝ) ≤
      (2 / (q_main : ℝ)) * ((s2U tab 29 p_mid : ℚ) : ℝ) * (N : ℝ) + 2 * ((cU tab 29 p_mid : ℚ) : ℝ) := by
    have hpt : ∀ p ∈ u1In 29 p_mid, ((B_mid p).card : ℝ) ≤ 2 * ((N : ℝ) / q_main / ((p : ℝ) * p)) + 2 := by
      intro p hp; have hU := (mem_filter.mp hp).2
      have hcop1 : Nat.Coprime q_main p := by
        rcases hq with rfl | rfl
        · exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hU.1).mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hU.2.2; omega))
        · change Nat.Coprime (2 ^ 2) p; apply Nat.Coprime.pow_left 2
          exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hU.1).mpr (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hU.2.2; omega))
      have hs := card_single_le N q_main r p (sqRoots p) (by omega) hr_lt hU.1.pos (sqRoots_sub p) hcop1
      have hrc : ((sqRoots p).card : ℝ) ≤ 2 := by exact_mod_cast card_sqRoots_le hU.1 (isU1_odd hU)
      have : (0 : ℝ) ≤ (N : ℝ) / q_main / ((p : ℝ) * p) := by positivity
      calc ((B_mid p).card : ℝ) ≤ ((sqRoots p).card : ℝ) * ((N : ℝ) / q_main / ((p : ℝ) * p)) + (sqRoots p).card := hs
        _ ≤ _ := by gcongr
    have hsum : ∑ p ∈ u1In 29 p_mid, ((B_mid p).card : ℝ) ≤
        (2 / (q_main : ℝ)) * S2 (u1In 29 p_mid) * (N : ℝ) + 2 * ((u1In 29 p_mid).card : ℝ) := by
      calc ∑ p ∈ u1In 29 p_mid, ((B_mid p).card : ℝ)
          ≤ ∑ p ∈ u1In 29 p_mid, (2 * ((N : ℝ) / q_main / ((p : ℝ) * p)) + 2) := sum_le_sum hpt
        _ = (2 / (q_main : ℝ)) * S2 (u1In 29 p_mid) * (N : ℝ) + 2 * ((u1In 29 p_mid).card : ℝ) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, S2, mul_sum, sum_mul]
          congr 1; · apply sum_congr rfl; intro p _; ring
          · ring
    have hs2 := S2_u1In_le htab 29 p_mid
    have hcu := card_u1In_le htab htc 29 p_mid
    have hnn : (0 : ℝ) ≤ (2 / (q_main : ℝ)) * (N : ℝ) := by positivity
    have hmul : (2 / (q_main : ℝ)) * S2 (u1In 29 p_mid) * (N : ℝ) ≤
        (2 / (q_main : ℝ)) * ((s2U tab 29 p_mid : ℚ) : ℝ) * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hs2 hnn; linarith
    linarith
  -- Step 3 & 4: p_mid < p ≤ sq and sq < p ≤ Yp
  have hbig1 : ∑ p ∈ u1In p_mid sq, ((B_big1 p).card : ℝ) ≤
      2 * S2 (u1In p_mid sq) * (N : ℝ) + 2 * ((u1In p_mid sq).card : ℝ) := by
    have hpt : ∀ p ∈ u1In p_mid sq, ((B_big1 p).card : ℝ) ≤ 2 * ((N : ℝ) / ((p : ℝ) * p)) + 2 := by
      intro p hp; have hU := (mem_filter.mp hp).2
      have hs := card_single_le N 1 0 p (sqRoots p) one_pos one_pos hU.1.pos (sqRoots_sub p) (Nat.coprime_one_left p)
      have hset : B_big1 p = (Icc 1 N).filter (fun a => a % 1 = 0 ∧ a % (p * p) ∈ sqRoots p) := by
        dsimp only [B_big1]; apply filter_congr; intro a _; simp [Nat.mod_one]
      rw [hset]
      have hrc : ((sqRoots p).card : ℝ) ≤ 2 := by exact_mod_cast card_sqRoots_le hU.1 (isU1_odd hU)
      simp only [Nat.cast_one, div_one] at hs
      have : (0 : ℝ) ≤ (N : ℝ) / ((p : ℝ) * p) := by positivity
      calc (((Icc 1 N).filter (fun a => a % 1 = 0 ∧ a % (p * p) ∈ sqRoots p)).card : ℝ)
          ≤ ((sqRoots p).card : ℝ) * ((N : ℝ) / ((p : ℝ) * p)) + (sqRoots p).card := hs
        _ ≤ _ := by gcongr
    calc ∑ p ∈ u1In p_mid sq, ((B_big1 p).card : ℝ)
        ≤ ∑ p ∈ u1In p_mid sq, (2 * ((N : ℝ) / ((p : ℝ) * p)) + 2) := sum_le_sum hpt
      _ = 2 * S2 (u1In p_mid sq) * (N : ℝ) + 2 * ((u1In p_mid sq).card : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, S2, mul_sum, sum_mul]
        congr 1; · apply sum_congr rfl; intro p _; ring
        · ring
  have hbig2 : ∑ p ∈ u1In sq Yp, ((B_big2 p).card : ℝ) ≤ ((u1In sq Yp).card : ℝ) := by
    calc ∑ p ∈ u1In sq Yp, ((B_big2 p).card : ℝ)
        ≤ ∑ _p ∈ u1In sq Yp, (1 : ℝ) := by
          apply sum_le_sum; intro p hp
          simp only [u1In, mem_filter, mem_Ioc] at hp
          have hNlt : N < p * p := by nlinarith
          exact_mod_cast card_sqRoots_odd_le_one hp.2 hNlt
      _ = ((u1In sq Yp).card : ℝ) := by simp
  have hs2big := S2_u1In_le htab p_mid sq
  have hcubig1 := card_u1In_le htab htc p_mid sq
  have hcubig2 := card_u1In_le htab htc sq Yp
  have hbig_comb : 2 * S2 (u1In p_mid sq) * (N : ℝ) ≤
      2 * ((s2U tab p_mid sq : ℚ) : ℝ) * (N : ℝ) := by
    have hnn : (0 : ℝ) ≤ 2 * (N : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hs2big hnn; linarith
  -- Step 5: 2-tier Pell tail
  have hpell : ((vPellSet N Yp).card : ℝ) ≤ (pellC2 Nhi Yp : ℝ) := by
    exact_mod_cast pellTail_2tier_le hNNhi hNhi hYp1
  linarith

-- Case II diagonal (p = q) helpers!
lemma sq_dvd_and_eq_mod_of_roots {q a b : ℕ} (h1 : q * q ∣ a * b + 1) (h2 : q * q ∣ a * a + 1) :
    q * q ∣ b * b + 1 ∧ a % (q * q) = b % (q * q) := by
  have e1 : ((a : ZMod (q * q)) * b + 1) = 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ (q * q)).mpr h1
  have e2 : ((a : ZMod (q * q)) * a + 1) = 0 := by
    simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ (q * q)).mpr h2
  constructor
  · rw [← ZMod.natCast_eq_zero_iff]; push_cast
    linear_combination ((b : ZMod (q * q)) * b) * e2 - ((a : ZMod (q * q)) * b - 1) * e1
  · have hZeq : (a : ZMod (q * q)) = (b : ZMod (q * q)) := by
      linear_combination ((a : ZMod (q * q)) - b) * e2 - (a : ZMod (q * q)) * (e2 - e1)
    exact (ZMod.natCast_eq_natCast_iff' a b (q * q)).mp hZeq

def u1_L4 : Finset ℕ := {13, 17, 29, 37}
def u1_L5 : Finset ℕ := {13, 17, 29, 37, 41}
def s2_L4 : ℚ := 1 / (13 * 13) + 1 / (17 * 17) + 1 / (29 * 29) + 1 / (37 * 37)
def s2_L5 : ℚ := s2_L4 + 1 / (41 * 41)

lemma u1_ge_of_notMem_L4 {q : ℕ} (hq : IsU1 q) (hnot : q ∉ u1_L4) : 41 ≤ q := by
  by_contra hlt; push Not at hlt
  have hp := hq.1; have h4 := hq.2.1; have h13 := hq.2.2
  simp only [u1_L4, mem_insert, mem_singleton, not_or] at hnot
  interval_cases q <;> first | omega | (exfalso; norm_num at hp)

lemma u1_ge_of_notMem_L5 {q : ℕ} (hq : IsU1 q) (hnot : q ∉ u1_L5) : 53 ≤ q := by
  by_contra hlt; push Not at hlt
  have hp := hq.1; have h4 := hq.2.1; have h13 := hq.2.2
  simp only [u1_L5, mem_insert, mem_singleton, not_or] at hnot
  interval_cases q <;> first | omega | (exfalso; norm_num at hp)

-- Product lower bound for any D ⊆ IsU1 via swap with U_L!
lemma prod_ge_of_card_ge {D U : Finset ℕ} {M : ℕ}
    (hD_pos : ∀ q ∈ D, 1 ≤ q) (hU_le : ∀ q ∈ U, q ≤ M)
    (hD_ge : ∀ q ∈ D, q ∉ U → M ≤ q) (hcard : U.card ≤ D.card) :
    ∏ q ∈ U, q ≤ ∏ q ∈ D, q := by
  have hD_split : ∏ q ∈ D, q = (∏ q ∈ D ∩ U, q) * (∏ q ∈ D \ U, q) := by
    rw [← prod_union (by rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2)]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hU_split : ∏ q ∈ U, q = (∏ q ∈ D ∩ U, q) * (∏ q ∈ U \ D, q) := by
    rw [← prod_union (by rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).1)]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  rw [hD_split, hU_split]
  apply Nat.mul_le_mul_left
  have hc_le : (U \ D).card ≤ (D \ U).card := by
    have h1 := card_sdiff_add_card_inter U D
    have h2 := card_sdiff_add_card_inter D U
    rw [inter_comm] at h1; omega
  have h1 : ∏ q ∈ U \ D, q ≤ M ^ (U \ D).card := by
    calc ∏ q ∈ U \ D, q ≤ ∏ _q ∈ U \ D, M := prod_le_prod' (fun q hq => hU_le q (mem_sdiff.mp hq).1)
      _ = M ^ (U \ D).card := prod_const M
  have h2 : M ^ (D \ U).card ≤ ∏ q ∈ D \ U, q := by
    calc M ^ (D \ U).card = ∏ _q ∈ D \ U, M := (prod_const M).symm
      _ ≤ ∏ q ∈ D \ U, q := prod_le_prod' (fun q hq => hD_ge q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2)
  rcases Nat.eq_zero_or_pos M with rfl | hMpos
  · have : U \ D = ∅ ∨ (U \ D).Nonempty := eq_empty_or_nonempty _
    rcases this with hemp | ⟨u, hu⟩
    · rw [hemp, prod_empty]
      exact Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr (fun q hq => Nat.one_le_iff_ne_zero.mp (hD_pos q (mem_sdiff.mp hq).1)))
    · calc ∏ q ∈ U \ D, q ≤ 0 ^ (U \ D).card := h1
        _ = 0 := zero_pow (Finset.card_pos.mpr ⟨u, hu⟩).ne'
        _ ≤ _ := Nat.zero_le _
  · exact le_trans h1 (le_trans (Nat.pow_le_pow_right hMpos hc_le) h2)

private lemma nat_prod_dvd_of_coprime {S : Finset ℕ} {f : ℕ → ℕ} {n : ℕ}
    (hcop : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ S, f a ∣ n) : (∏ a ∈ S, f a) ∣ n := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have h1 : f a ∣ n := hdvd a (mem_insert_self a s)
    have h2 : (∏ b ∈ s, f b) ∣ n := ih
      (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
      (fun x hx => hdvd x (mem_insert_of_mem hx))
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      rw [Nat.coprime_prod_right_iff]
      intro b hb; exact hcop a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

lemma sum_inv_sq_star_le_of_card_le {D U : Finset ℕ} {M N : ℕ}
    (hU_pos : ∀ q ∈ U, 1 ≤ q) (hU_le : ∀ q ∈ U, q ≤ M)
    (hD_ge : ∀ q ∈ D, q ∉ U → M ≤ q) (hM : 1 ≤ M) (hcard : D.card ≤ U.card) :
    ∑ q ∈ D, ((23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3) ≤
      ∑ q ∈ U, ((23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3) := by
  let f : ℕ → ℝ := fun q => (23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3
  have hD_split : ∑ q ∈ D, f q = ∑ q ∈ D ∩ U, f q + ∑ q ∈ D \ U, f q := by
    rw [← sum_union (by rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2)]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  have hU_split : ∑ q ∈ U, f q = ∑ q ∈ D ∩ U, f q + ∑ q ∈ U \ D, f q := by
    rw [← sum_union (by rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).1)]
    congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
  show ∑ q ∈ D, f q ≤ ∑ q ∈ U, f q
  rw [hD_split, hU_split]
  have hc_le : (D \ U).card ≤ (U \ D).card := by
    have h1 := card_sdiff_add_card_inter D U
    have h2 := card_sdiff_add_card_inter U D
    rw [inter_comm] at h2; omega
  have h1 : ∑ q ∈ D \ U, f q ≤ ((D \ U).card : ℝ) * f M := by
    calc ∑ q ∈ D \ U, f q ≤ ∑ _q ∈ D \ U, f M := by
          apply sum_le_sum; intro q hq
          have hqM : M ≤ q := hD_ge q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2
          have hqR : (M : ℝ) ≤ q := by exact_mod_cast hqM
          have hMR : (0 : ℝ) < M := by exact_mod_cast hM
          dsimp [f]; gcongr
      _ = ((D \ U).card : ℝ) * f M := by rw [sum_const, nsmul_eq_mul]
  have h2 : ((U \ D).card : ℝ) * f M ≤ ∑ q ∈ U \ D, f q := by
    calc ((U \ D).card : ℝ) * f M = ∑ _q ∈ U \ D, f M := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ U \ D, f q := by
          apply sum_le_sum; intro q hq
          have hqM : q ≤ M := hU_le q (mem_sdiff.mp hq).1
          have hq1 : 1 ≤ q := hU_pos q (mem_sdiff.mp hq).1
          have hqR : (q : ℝ) ≤ M := by exact_mod_cast hqM
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
          dsimp [f]; gcongr
  have hfM_nn : (0 : ℝ) ≤ f M := by dsimp [f]; positivity
  have hcR : ((D \ U).card : ℝ) ≤ ((U \ D).card : ℝ) := by exact_mod_cast hc_le
  have hmid : ((D \ U).card : ℝ) * f M ≤ ((U \ D).card : ℝ) * f M :=
    mul_le_mul_of_nonneg_right hcR hfM_nn
  linarith

lemma diag_sum_le_star {N Nhi pc b L : ℕ} (hNNhi : N ≤ Nhi) (hbN : b ≤ N) (hN1 : 1 ≤ N)
    (hL : (L = 4 ∧ Nhi < 9722453) ∨ (L = 5 ∧ Nhi < 515290009)) :
    ∑ q ∈ (u1In 0 pc).filter (fun q => q * q ∣ b * b + 1),
        ((23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3) ≤
      (23 : ℝ) / 25 * (if L = 4 then (s2_L4 : ℝ) else (s2_L5 : ℝ)) * (N : ℝ) + 3 * (L : ℝ) := by
  set D := (u1In 0 pc).filter (fun q => q * q ∣ b * b + 1)
  have hD_U1 : ∀ q ∈ D, IsU1 q := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2
  have hprod_dvd : (∏ q ∈ D, q * q) ∣ b * b + 1 :=
    nat_prod_dvd_of_coprime
      (fun p hp q hq hne => coprime_sq_of_primes (hD_U1 p hp).1 (hD_U1 q hq).1 hne)
      (fun q hq => (mem_filter.mp hq).2)
  have hprod_le_N : ∏ q ∈ D, q ≤ Nhi := by
    have hsq : (∏ q ∈ D, q) * (∏ q ∈ D, q) ≤ b * b + 1 := by
      rw [← prod_mul_distrib]
      exact Nat.le_of_dvd (Nat.succ_pos _) hprod_dvd
    have hbb : b * b + 1 < (N + 1) * (N + 1) := by nlinarith
    have hlt : ∏ q ∈ D, q < N + 1 := by nlinarith
    omega
  rcases hL with ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩
  · have hcard : D.card ≤ 4 := by
      by_contra hgt; push Not at hgt
      have hge := prod_ge_of_card_ge (D := D) (U := u1_L5) (M := 53)
        (fun q hq => (hD_U1 q hq).1.pos) (by decide) (fun q hq hn => u1_ge_of_notMem_L5 (hD_U1 q hq) hn)
        (by rw [show u1_L5.card = 5 by decide]; omega)
      have h5 : ∏ q ∈ u1_L5, q = 9722453 := by decide
      omega
    have hsum := sum_inv_sq_star_le_of_card_le (D := D) (U := u1_L4) (M := 41) (N := N)
      (by decide) (by decide) (fun q hq hn => u1_ge_of_notMem_L4 (hD_U1 q hq) hn) (by decide)
      (by rw [show u1_L4.card = 4 by decide]; exact hcard)
    have hL4 : ∑ q ∈ u1_L4, ((23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3) =
        (23 : ℝ) / 25 * (s2_L4 : ℝ) * (N : ℝ) + 3 * 4 := by
      unfold u1_L4 s2_L4; norm_num; ring
    simpa [hL4] using hsum
  · have hcard : D.card ≤ 5 := by
      by_contra hgt; push Not at hgt
      set U6 : Finset ℕ := {13, 17, 29, 37, 41, 53}
      have hge := prod_ge_of_card_ge (D := D) (U := U6) (M := 61)
        (fun q hq => (hD_U1 q hq).1.pos) (by decide)
        (fun q hq hn => by
          by_contra hlt61; push Not at hlt61
          have hU := hD_U1 q hq; have hp := hU.1; have h4 := hU.2.1; have h13 := hU.2.2
          simp only [U6, mem_insert, mem_singleton, not_or] at hn
          interval_cases q <;> first | omega | (exfalso; norm_num at hp))
        (by rw [show U6.card = 6 by decide]; omega)
      have h6 : ∏ q ∈ U6, q = 515290009 := by decide
      omega
    have hsum := sum_inv_sq_star_le_of_card_le (D := D) (U := u1_L5) (M := 53) (N := N)
      (by decide) (by decide) (fun q hq hn => u1_ge_of_notMem_L5 (hD_U1 q hq) hn) (by decide)
      (by rw [show u1_L5.card = 5 by decide]; exact hcard)
    have hL5 : ∑ q ∈ u1_L5, ((23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3) =
        (23 : ℝ) / 25 * (s2_L5 : ℝ) * (N : ℝ) + 3 * 5 := by
      unfold u1_L5 s2_L5 s2_L4; norm_num; ring
    simpa [hL5] using hsum

lemma card_star_mod_sq_le (N q r : ℕ) (hq : IsU1 q) (hr : r < q * q) :
    (((Icc 1 N).filter (fun a => IsStar a ∧ a % (q * q) = r)).card : ℝ) ≤
      (23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3 := by
  have hqq : 0 < q * q := Nat.mul_pos hq.1.pos hq.1.pos
  have hcop5 : Nat.Coprime 25 q := by
    change Nat.Coprime (5 ^ 2) q; apply Nat.Coprime.pow_left 2
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hq.1).mpr
      (fun hd => by have := Nat.le_of_dvd (by decide) hd; have := hq.2.2; omega))
  have hcop : Nat.Coprime (q * q) 25 := (Nat.Coprime.mul_right hcop5 hcop5).symm
  obtain ⟨t7, ht7, hcrt7⟩ := crt_class hcop hr (show 7 < 25 by decide)
  obtain ⟨t18, ht18, hcrt18⟩ := crt_class hcop hr (show 18 < 25 by decide)
  set S := (Icc 1 N).filter (fun a => IsStar a ∧ a % (q * q) = r)
  set A := (Icc 1 N).filter (fun a => a % (q * q) = r)
  set B7 := (Icc 1 N).filter (fun a => a % ((q * q) * 25) = t7)
  set B18 := (Icc 1 N).filter (fun a => a % ((q * q) * 25) = t18)
  have h3 : S.card + B7.card + B18.card ≤ A.card := by
    apply card_three_le
    · intro a ha; simp only [S, A, mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩
    · intro a ha; simp only [B7, A, mem_filter] at ha ⊢; exact ⟨ha.1, ((hcrt7 a).mp ha.2).1⟩
    · intro a ha; simp only [B18, A, mem_filter] at ha ⊢; exact ⟨ha.1, ((hcrt18 a).mp ha.2).1⟩
    · rw [disjoint_left]; intro a ha1 ha2; simp only [S, B7, mem_filter] at ha1 ha2
      exact ha1.2.1.1 ((hcrt7 a).mp ha2.2).2
    · rw [disjoint_left]; intro a ha1 ha2; simp only [S, B18, mem_filter] at ha1 ha2
      exact ha1.2.1.2 ((hcrt18 a).mp ha2.2).2
    · rw [disjoint_left]; intro a ha1 ha2; simp only [B7, B18, mem_filter] at ha1 ha2
      have h7 := ((hcrt7 a).mp ha1.2).2; have h18 := ((hcrt18 a).mp ha2.2).2; omega
  have hA := (abs_le.mp (card_mod_eq_real N (q * q) r hqq hr)).2
  have hB7 := (abs_le.mp (card_mod_eq_real N ((q * q) * 25) t7 (Nat.mul_pos hqq (by decide)) ht7)).1
  have hB18 := (abs_le.mp (card_mod_eq_real N ((q * q) * 25) t18 (Nat.mul_pos hqq (by decide)) ht18)).1
  have h3R : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast h3
  have hcast1 : (N : ℝ) / ((q * q : ℕ) : ℝ) = (N : ℝ) / ((q : ℝ) * q) := by push_cast; rfl
  have hcast2 : (N : ℝ) / (((q * q) * 25 : ℕ) : ℝ) = (N : ℝ) / ((q : ℝ) * q) / 25 := by
    push_cast; rw [div_div]
  rw [hcast1] at hA; rw [hcast2] at hB7 hB18
  linarith

lemma card_pair_qp_le (N b q p : ℕ) (hq : IsU1 q) (hp : p.Prime) (hne : p ≠ q) :
    (((Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q ∧ a % (p * p) ∈ witRoots b p)).card : ℝ) ≤
      2 * ((N : ℝ) / ((q : ℝ) * q) / ((p : ℝ) * p)) + 2 := by
  have hcop : Nat.Coprime (q * q) (p * p) := coprime_sq_of_primes hq.1 hp hne.symm
  have hsub : (Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q ∧ a % (p * p) ∈ witRoots b p) ⊆
      ((sqRoots q) ×ˢ (witRoots b p)).biUnion (fun rp =>
        (Icc 1 N).filter (fun a => a % (q * q) = rp.1 ∧ a % (p * p) = rp.2)) := by
    intro a ha; simp only [mem_filter, mem_biUnion, mem_product] at ha ⊢
    exact ⟨(a % (q * q), a % (p * p)), ⟨ha.2.1, ha.2.2⟩, ha.1, rfl, rfl⟩
  have hpt : ∀ rp ∈ (sqRoots q) ×ˢ (witRoots b p),
      (((Icc 1 N).filter (fun a => a % (q * q) = rp.1 ∧ a % (p * p) = rp.2)).card : ℝ) ≤
        (N : ℝ) / ((q : ℝ) * q) / ((p : ℝ) * p) + 1 := by
    intro ⟨rq, rp⟩ hrp; simp only [mem_product] at hrp
    have hrq : rq < q * q := mem_range.mp (sqRoots_sub q hrp.1)
    have hrp' : rp < p * p := mem_range.mp (witRoots_sub b p hrp.2)
    obtain ⟨t, -, hcrt⟩ := crt_class hcop hrq hrp'
    have hset : (Icc 1 N).filter (fun a => a % (q * q) = rq ∧ a % (p * p) = rp) =
        (Icc 1 N).filter (fun a => a % ((q * q) * (p * p)) = t) := by
      apply filter_congr; intro a _; exact (hcrt a).symm
    rw [hset]
    have hle : (((Icc 1 N).filter (fun a => a % ((q * q) * (p * p)) = t)).card : ℝ) ≤
        ((N / ((q * q) * (p * p)) : ℕ) : ℝ) + 1 := by
      exact_mod_cast PrimeTab90.card_mod_eq_le N ((q * q) * (p * p)) t
    have hdiv : ((N / ((q * q) * (p * p)) : ℕ) : ℝ) ≤ (N : ℝ) / (((q * q) * (p * p) : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hcast : (N : ℝ) / (((q * q) * (p * p) : ℕ) : ℝ) = (N : ℝ) / ((q : ℝ) * q) / ((p : ℝ) * p) := by
      push_cast; rw [div_div]
    linarith
  have hcardN := (card_le_card hsub).trans card_biUnion_le
  have hcardR : (((Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q ∧ a % (p * p) ∈ witRoots b p)).card : ℝ) ≤
      (((sqRoots q) ×ˢ (witRoots b p)).card : ℝ) * ((N : ℝ) / ((q : ℝ) * q) / ((p : ℝ) * p) + 1) := by
    calc _ ≤ ∑ rp ∈ (sqRoots q) ×ˢ (witRoots b p),
            (((Icc 1 N).filter (fun a => a % (q * q) = rp.1 ∧ a % (p * p) = rp.2)).card : ℝ) := by exact_mod_cast hcardN
      _ ≤ ∑ _rp ∈ (sqRoots q) ×ˢ (witRoots b p), ((N : ℝ) / ((q : ℝ) * q) / ((p : ℝ) * p) + 1) := sum_le_sum hpt
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hprod_le : (((sqRoots q) ×ˢ (witRoots b p)).card : ℝ) ≤ 2 := by
    rw [card_product]
    have h1 := card_sqRoots_le hq.1 (isU1_odd hq)
    have h2 := card_witRoots_le (b := b) hp
    have : (sqRoots q).card * (witRoots b p).card ≤ 2 * 1 := Nat.mul_le_mul h1 h2
    exact_mod_cast this
  have hnn : (0 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * q) / ((p : ℝ) * p) + 1 := by positivity
  have := mul_le_mul_of_nonneg_right hprod_le hnn
  linarith

-- Complete sharp Case II bound (split q_cut / p_cut, 23/25 IsStar Qdiag, 2-tier Pell)!
theorem caseII_le {tab : List (ℕ × PSt)} (htab : ∀ e ∈ tab, e.2 = stAt e.1)
    (hbc : BucketCerts) (htc : Tab90Certs) {bid N Nhi q_cut p_cut Y Yp sq sq2 L b : ℕ}
    (hN1 : 1 ≤ N) (hNNhi : N ≤ Nhi) (hNhi_bkt : Nhi ≤ bktNhi bid) (hNhi160 : Nhi ≤ 160000000)
    (hY : 5 ≤ Y) (hYp1 : 1 ≤ Yp)
    (hMD : Nhi * Nhi + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)))
    (hK10 : 10 * (Nhi + 1) ≤ bktK10 bid * (Y + 1))
    (hsq_ge : Nhi ≤ sq * sq) (hpc_sq : p_cut ≤ sq) (hsq_Y : sq ≤ Y)
    (hsq2_ge : 2 * Nhi ≤ sq2 * sq2) (_hqc_sq2 : q_cut ≤ sq2) (_hsq2_Yp : sq2 ≤ Yp)
    (hL : (L = 4 ∧ Nhi < 9722453) ∨ (L = 5 ∧ Nhi < 515290009))
    (hwb : Witness N b) (hstarb : IsStar b) (hbeven : b % 2 = 0) :
    (badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b : ℝ) + (lemCCount N b : ℝ) ≤
      (2 / 25 * (1 - (prodNo25Q : ℝ) + ((s2P tab 17 p_cut : ℚ) : ℝ)) +
        2 * ((s2U tab q_cut sq2 : ℚ) : ℝ) +
        2 * ((s2U tab 0 q_cut : ℚ) : ℝ) * ((s2P tab 2 p_cut : ℚ) : ℝ) +
        23 / 25 * (if L = 4 then (s2_L4 : ℝ) else (s2_L5 : ℝ)) +
        ((s2P tab p_cut sq : ℚ) : ℝ)) * (N : ℝ) +
      (2 * ((2 : ℝ) ^ 5 - 1 + ((cP tab 17 p_cut : ℚ) : ℝ)) +
        2 * ((cU tab q_cut sq2 : ℚ) : ℝ) + ((cU tab sq2 Yp : ℚ) : ℝ) + (pellC2 Nhi Yp : ℝ) +
        2 * ((cU tab 0 q_cut : ℚ) : ℝ) * ((cP tab 2 p_cut : ℚ) : ℝ) +
        3 * (L : ℝ) + ((cP tab p_cut Y : ℚ) : ℝ) + (bktB_ev bid : ℝ)) := by
  have hb1 : 1 ≤ b := (mem_Icc.mp hwb.1).1
  have hbN : b ≤ N := (mem_Icc.mp hwb.1).2
  have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbeven
  set Set1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))
  set Set2 := (Icc 1 N).filter (fun a => IsStar a ∧ ¬ Squarefree (a * a + 1) ∧ ¬ Squarefree (a * b + 1))
  have hdisj : Disjoint Set1 Set2 := by
    rw [disjoint_left]; intro a h1 h2; simp only [Set1, Set2, mem_filter] at h1 h2
    rcases h1.2.1 with h7 | h18; exact h2.2.1.1 h7; exact h2.2.1.2 h18
  set R1 := ({7, 18} : Finset ℕ).biUnion (fun t => resPart N b 25 t p_cut {2, 5})
  set Qmid1 := (u1In q_cut sq2).biUnion (fun q => (Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q))
  set Qmid2 := (u1In sq2 Yp).biUnion (fun q => (Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q))
  set Qpair := ((u1In 0 q_cut) ×ˢ (primesIn 2 p_cut)).biUnion (fun qp =>
    if qp.2 = qp.1 then ∅ else (Icc 1 N).filter (fun a => a % (qp.1 * qp.1) ∈ sqRoots qp.1 ∧ a % (qp.2 * qp.2) ∈ witRoots b qp.2))
  set Qdiag := ((u1In 0 q_cut).filter (fun q => q * q ∣ b * b + 1)).biUnion (fun q =>
    (Icc 1 N).filter (fun a => IsStar a ∧ a % (q * q) = b % (q * q)))
  have hcov : Set1 ∪ Set2 ⊆ ((((((R1 ∪ Qmid1) ∪ Qmid2) ∪ vPellSet N Yp) ∪ Qpair) ∪ Qdiag) ∪ midSet N b p_cut Y) ∪
      exSetPred (fun _ => True) N b Y := by
    intro a ha
    have hmem : a ∈ Icc 1 N ∧ ¬ Squarefree (a * b + 1) := by
      rcases mem_union.mp ha with h1 | h2
      · simp only [Set1, mem_filter] at h1; exact ⟨h1.1, h1.2.2⟩
      · simp only [Set2, mem_filter] at h2; exact ⟨h2.1, h2.2.2.2⟩
    obtain ⟨haIcc, hsqab⟩ := hmem
    obtain ⟨ha1, haN⟩ := mem_Icc.mp haIcc
    obtain ⟨p, hp, hdab⟩ := exists_prime_sq_dvd hsqab
    have hp2 : p ≠ 2 := by
      rintro rfl; exact F4_even a b (Or.inr hbeven) (dvd_trans (by decide : 2 ∣ 2 * 2) hdab)
    have hRp : a % (p * p) ∈ witRoots b p := (mod_mem_witRoots hp.pos a).mpr hdab
    by_cases hpY : Y < p
    · apply mem_union_right
      simp only [exSetPred, mem_filter, mem_Icc]
      have h1 : p ≤ a * b + 1 := le_trans (Nat.le_mul_self p) (Nat.le_of_dvd (Nat.succ_pos _) hdab)
      have h2 : a * b + 1 ≤ N * b + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right b haN) 1
      exact ⟨⟨ha1, haN⟩, trivial, p, ⟨by omega, h1.trans h2⟩, hp, hdab⟩
    by_cases hppc : p_cut < p
    · apply mem_union_left; apply mem_union_right
      simp only [midSet, mem_filter, mem_Icc]; exact ⟨⟨ha1, haN⟩, p, by omega, hp, hppc, hRp⟩
    push Not at hpY hppc
    rcases mem_union.mp ha with h1 | h2
    · simp only [Set1, mem_filter] at h1
      have hp5 : p ≠ 5 := by
        rintro rfl
        rcases h1.2.1 with h7 | h18
        · exact hstarb.1 ((F2_seven a b h7).mp (by simpa using hdab))
        · exact hstarb.2 ((F2_eighteen a b h18).mp (by simpa using hdab))
      apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
      apply mem_union_left; apply mem_union_left; apply mem_union_left
      simp only [R1, mem_biUnion, resPart, mem_filter, mem_Icc, mem_insert, mem_singleton]
      exact ⟨a % 25, h1.2.1, ⟨ha1, haN⟩, rfl, p, hppc, hp, by simp [hp2, hp5], hRp⟩
    · simp only [Set2, mem_filter] at h2
      obtain ⟨q, hq_pr, hdaq⟩ := exists_prime_sq_dvd h2.2.2.1
      have hqU := isU1_of_sq_dvd hq_pr hdaq h2.2.1
      have hRq : a % (q * q) ∈ sqRoots q := (mod_mem_sqRoots hq_pr.pos a).mpr hdaq
      by_cases hqYp : Yp < q
      · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_right
        simp only [vPellSet, mem_filter, mem_Icc]
        have h1 : q * q ≤ a * a + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdaq
        have h2' : a * a + 1 ≤ N * N + 1 := Nat.add_le_add_right (Nat.mul_le_mul haN haN) 1
        have h3 : q ≤ N + 1 := by
          by_contra hc; push Not at hc; have : (N + 2) * (N + 2) ≤ q * q := Nat.mul_le_mul hc hc; nlinarith
        exact ⟨⟨ha1, haN⟩, q, ⟨by omega, h3⟩, by rw [pow_two]; exact hdaq⟩
      by_cases hqsq2 : sq2 < q
      · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
        apply mem_union_left; apply mem_union_right
        simp only [Qmid2, mem_biUnion, u1In, mem_filter, mem_Ioc, mem_Icc]
        exact ⟨q, ⟨⟨hqsq2, by omega⟩, hqU⟩, ⟨ha1, haN⟩, hRq⟩
      by_cases hqqc : q_cut < q
      · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_left
        apply mem_union_left; apply mem_union_left; apply mem_union_right
        simp only [Qmid1, mem_biUnion, u1In, mem_filter, mem_Ioc, mem_Icc]
        exact ⟨q, ⟨⟨hqqc, by omega⟩, hqU⟩, ⟨ha1, haN⟩, hRq⟩
      push Not at hqYp hqsq2 hqqc
      have hq_in : q ∈ u1In 0 q_cut := by
        simp only [u1In, mem_filter, mem_Ioc]; exact ⟨⟨hq_pr.pos, hqqc⟩, hqU⟩
      by_cases hpq : p = q
      · subst hpq
        obtain ⟨hbb, hmod⟩ := sq_dvd_and_eq_mod_of_roots hdab hdaq
        apply mem_union_left; apply mem_union_left; apply mem_union_right
        simp only [Qdiag, mem_biUnion, mem_filter, mem_Icc]
        exact ⟨p, ⟨hq_in, hbb⟩, ⟨ha1, haN⟩, h2.2.1, hmod⟩
      · apply mem_union_left; apply mem_union_left; apply mem_union_left; apply mem_union_right
        simp only [Qpair, mem_biUnion, mem_product]
        have hp_in : p ∈ primesIn 2 p_cut := by
          simp only [primesIn, mem_filter, mem_Ioc]
          have := hp.two_le; exact ⟨⟨by omega, hppc⟩, hp⟩
        refine ⟨(q, p), ⟨hq_in, hp_in⟩, ?_⟩
        rw [if_neg hpq]; simp only [mem_filter, mem_Icc]; exact ⟨⟨ha1, haN⟩, hRq, hRp⟩
  have hsum_card : (badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b : ℝ) + (lemCCount N b : ℝ) ≤
      (R1.card : ℝ) + (Qmid1.card : ℝ) + (Qmid2.card : ℝ) + ((vPellSet N Yp).card : ℝ) +
      (Qpair.card : ℝ) + (Qdiag.card : ℝ) + ((midSet N b p_cut Y).card : ℝ) +
      ((exSetPred (fun _ => True) N b Y).card : ℝ) := by
    have h1 : Set1.card + Set2.card = (Set1 ∪ Set2).card := (card_union_of_disjoint hdisj).symm
    have h2 := card_le_card hcov
    have u1 := Finset.card_union_le ((((((R1 ∪ Qmid1) ∪ Qmid2) ∪ vPellSet N Yp) ∪ Qpair) ∪ Qdiag) ∪ midSet N b p_cut Y) (exSetPred (fun _ => True) N b Y)
    have u2 := Finset.card_union_le (((((R1 ∪ Qmid1) ∪ Qmid2) ∪ vPellSet N Yp) ∪ Qpair) ∪ Qdiag) (midSet N b p_cut Y)
    have u3 := Finset.card_union_le ((((R1 ∪ Qmid1) ∪ Qmid2) ∪ vPellSet N Yp) ∪ Qpair) Qdiag
    have u4 := Finset.card_union_le (((R1 ∪ Qmid1) ∪ Qmid2) ∪ vPellSet N Yp) Qpair
    have u5 := Finset.card_union_le ((R1 ∪ Qmid1) ∪ Qmid2) (vPellSet N Yp)
    have u6 := Finset.card_union_le (R1 ∪ Qmid1) Qmid2
    have u7 := Finset.card_union_le R1 Qmid1
    have hN : badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount N b ≤
        R1.card + Qmid1.card + Qmid2.card + (vPellSet N Yp).card + Qpair.card + Qdiag.card +
        (midSet N b p_cut Y).card + (exSetPred (fun _ => True) N b Y).card := by
      change Set1.card + Set2.card ≤ _; omega
    exact_mod_cast hN
  -- 1. R1
  have hR1 : (R1.card : ℝ) ≤
      2 / 25 * (1 - (prodNo25Q : ℝ) + ((s2P tab 17 p_cut : ℚ) : ℝ)) * (N : ℝ) +
        2 * ((2 : ℝ) ^ 5 - 1 + ((cP tab 17 p_cut : ℚ) : ℝ)) := by
    have hcop25 : ∀ p, p.Prime → p ∉ ({2, 5} : Finset ℕ) → Nat.Coprime 25 p := by
      intro p hp hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
      change Nat.Coprime (5 ^ 2) p; apply Nat.Coprime.pow_left 2
      exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun hd => hnot.2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)))
    have hb1 : (R1.card : ℝ) ≤ ∑ t ∈ ({7, 18} : Finset ℕ), ((resPart N b 25 t p_cut {2, 5}).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hb2 : ∑ t ∈ ({7, 18} : Finset ℕ), ((resPart N b 25 t p_cut {2, 5}).card : ℝ) ≤
        2 * ((N : ℝ) / 25 * (1 - (prodNo25Q : ℝ) + S2 (primesIn 17 p_cut)) +
          ((2 : ℝ) ^ 5 - 1 + ((primesIn 17 p_cut).card : ℝ))) := by
      calc _ ≤ ∑ _t ∈ ({7, 18} : Finset ℕ),
              ((N : ℝ) / 25 * (1 - ∏ p ∈ smallP 17 (· ∉ ({2, 5} : Finset ℕ)), (1 - 1 / ((p : ℝ) * p)) + S2 (primesIn 17 p_cut)) +
                ((2 : ℝ) ^ (smallP 17 (· ∉ ({2, 5} : Finset ℕ))).card - 1 + ((primesIn 17 p_cut).card : ℝ))) :=
            sum_le_sum (fun t ht => card_resPart_le N b 25 t 17 p_cut {2, 5} (by decide)
              (by simp only [mem_insert, mem_singleton] at ht; rcases ht with rfl | rfl <;> decide) hcop25)
        _ = _ := by rw [sum_const, nsmul_eq_mul, prod_smallP_17_no25, card_smallP_17_no25]; norm_num
    have hs2 := S2_primesIn_le htab 17 p_cut
    have hcp := card_primesIn_le htab htc 17 p_cut
    have hnn : (0 : ℝ) ≤ 2 * ((N : ℝ) / 25) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hs2 hnn
    have heq : 2 * ((N : ℝ) / 25 * (1 - (prodNo25Q : ℝ) + ((s2P tab 17 p_cut : ℚ) : ℝ)) +
          ((2 : ℝ) ^ 5 - 1 + ((cP tab 17 p_cut : ℚ) : ℝ))) =
        2 / 25 * (1 - (prodNo25Q : ℝ) + ((s2P tab 17 p_cut : ℚ) : ℝ)) * (N : ℝ) +
          2 * ((2 : ℝ) ^ 5 - 1 + ((cP tab 17 p_cut : ℚ) : ℝ)) := by ring
    linarith
  -- 2 & 3. Qmid1 + Qmid2 (drop 2*N/q^2 for q > sq2!)
  have hQmid1 : (Qmid1.card : ℝ) ≤ 2 * S2 (u1In q_cut sq2) * (N : ℝ) + 2 * ((u1In q_cut sq2).card : ℝ) := by
    have hcR : (Qmid1.card : ℝ) ≤ ∑ q ∈ u1In q_cut sq2, (((Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q)).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hpt : ∀ q ∈ u1In q_cut sq2, (((Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q)).card : ℝ) ≤
        2 * ((N : ℝ) / ((q : ℝ) * q)) + 2 := by
      intro q hq; have hU := (mem_filter.mp hq).2
      have hs := card_single_le N 1 0 q (sqRoots q) one_pos one_pos hU.1.pos (sqRoots_sub q) (Nat.coprime_one_left q)
      have hset : (Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q) =
          (Icc 1 N).filter (fun a => a % 1 = 0 ∧ a % (q * q) ∈ sqRoots q) := by
        apply filter_congr; intro a _; simp [Nat.mod_one]
      rw [hset]; simp only [Nat.cast_one, div_one] at hs
      have hrc : ((sqRoots q).card : ℝ) ≤ 2 := by exact_mod_cast card_sqRoots_le hU.1 (isU1_odd hU)
      have : (0 : ℝ) ≤ (N : ℝ) / ((q : ℝ) * q) := by positivity
      calc _ ≤ ((sqRoots q).card : ℝ) * ((N : ℝ) / ((q : ℝ) * q)) + (sqRoots q).card := hs
        _ ≤ _ := by gcongr
    calc (Qmid1.card : ℝ) ≤ ∑ q ∈ u1In q_cut sq2, (2 * ((N : ℝ) / ((q : ℝ) * q)) + 2) := hcR.trans (sum_le_sum hpt)
      _ = 2 * S2 (u1In q_cut sq2) * (N : ℝ) + 2 * ((u1In q_cut sq2).card : ℝ) := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, S2, mul_sum, sum_mul]
        congr 1; · apply sum_congr rfl; intro p _; ring
        · ring
  have hQmid2 : (Qmid2.card : ℝ) ≤ ((u1In sq2 Yp).card : ℝ) := by
    have hcR : (Qmid2.card : ℝ) ≤ ∑ q ∈ u1In sq2 Yp, (((Icc 1 N).filter (fun a => a % (q * q) ∈ sqRoots q)).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    calc (Qmid2.card : ℝ) ≤ ∑ _q ∈ u1In sq2 Yp, (1 : ℝ) := by
          apply hcR.trans; apply sum_le_sum; intro q hq
          simp only [u1In, mem_filter, mem_Ioc] at hq
          have h2N : 2 * N < q * q := by nlinarith
          exact_mod_cast card_sqRoots_le_one_of_gt_sqrt2 hq.2 h2N
      _ = ((u1In sq2 Yp).card : ℝ) := by simp
  have hQmid_comb : (Qmid1.card : ℝ) + (Qmid2.card : ℝ) ≤
      2 * ((s2U tab q_cut sq2 : ℚ) : ℝ) * (N : ℝ) +
        2 * ((cU tab q_cut sq2 : ℚ) : ℝ) + ((cU tab sq2 Yp : ℚ) : ℝ) := by
    have hs2 := S2_u1In_le htab q_cut sq2
    have hc1 := card_u1In_le htab htc q_cut sq2
    have hc2 := card_u1In_le htab htc sq2 Yp
    have hmul := mul_le_mul_of_nonneg_left hs2 (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
    linarith
  -- 4. 2-tier Pell
  have hPell : ((vPellSet N Yp).card : ℝ) ≤ (pellC2 Nhi Yp : ℝ) := by
    exact_mod_cast pellTail_2tier_le hNNhi hNhi160 hYp1
  -- 5. Qpair
  have hQpair : (Qpair.card : ℝ) ≤
      2 * ((s2U tab 0 q_cut : ℚ) : ℝ) * ((s2P tab 2 p_cut : ℚ) : ℝ) * (N : ℝ) +
        2 * ((cU tab 0 q_cut : ℚ) : ℝ) * ((cP tab 2 p_cut : ℚ) : ℝ) := by
    have hcR : (Qpair.card : ℝ) ≤ ∑ qp ∈ (u1In 0 q_cut) ×ˢ (primesIn 2 p_cut),
        (((if qp.2 = qp.1 then ∅ else (Icc 1 N).filter (fun a => a % (qp.1 * qp.1) ∈ sqRoots qp.1 ∧ a % (qp.2 * qp.2) ∈ witRoots b qp.2)).card : ℕ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hpt : ∀ qp ∈ (u1In 0 q_cut) ×ˢ (primesIn 2 p_cut),
        (((if qp.2 = qp.1 then ∅ else (Icc 1 N).filter (fun a => a % (qp.1 * qp.1) ∈ sqRoots qp.1 ∧ a % (qp.2 * qp.2) ∈ witRoots b qp.2)).card : ℕ) : ℝ) ≤
          2 * ((N : ℝ) / ((qp.1 : ℝ) * qp.1) / ((qp.2 : ℝ) * qp.2)) + 2 := by
      intro ⟨q, p⟩ hqp; simp only [mem_product, u1In, primesIn, mem_filter] at hqp
      split_ifs with heq
      · simp; positivity
      · exact card_pair_qp_le N b q p hqp.1.2 hqp.2.2 heq
    have hsum : (Qpair.card : ℝ) ≤ 2 * S2 (u1In 0 q_cut) * S2 (primesIn 2 p_cut) * (N : ℝ) +
        2 * ((u1In 0 q_cut).card : ℝ) * ((primesIn 2 p_cut).card : ℝ) := by
      calc (Qpair.card : ℝ) ≤ ∑ qp ∈ (u1In 0 q_cut) ×ˢ (primesIn 2 p_cut),
              (2 * ((N : ℝ) / ((qp.1 : ℝ) * qp.1) / ((qp.2 : ℝ) * qp.2)) + 2) := hcR.trans (sum_le_sum hpt)
        _ = 2 * S2 (u1In 0 q_cut) * S2 (primesIn 2 p_cut) * (N : ℝ) +
            2 * ((u1In 0 q_cut).card : ℝ) * ((primesIn 2 p_cut).card : ℝ) := by
          rw [sum_add_distrib, sum_const, card_product, nsmul_eq_mul, Nat.cast_mul, sum_product]
          congr 1
          · unfold S2; simp_rw [mul_sum, sum_mul]; rw [sum_comm]
            apply sum_congr rfl; intro q _
            apply sum_congr rfl; intro p _; ring
          · ring
    have hsU := S2_u1In_le htab 0 q_cut
    have hsP := S2_primesIn_le htab 2 p_cut
    have hcU := card_u1In_le htab htc 0 q_cut
    have hcP := card_primesIn_le htab htc 2 p_cut
    have hsU0 := S2_nonneg (u1In 0 q_cut)
    have hsP0 := S2_nonneg (primesIn 2 p_cut)
    have hprodS : S2 (u1In 0 q_cut) * S2 (primesIn 2 p_cut) ≤
        ((s2U tab 0 q_cut : ℚ) : ℝ) * ((s2P tab 2 p_cut : ℚ) : ℝ) :=
      mul_le_mul hsU hsP hsP0 (le_trans hsU0 hsU)
    have hprodC : ((u1In 0 q_cut).card : ℝ) * ((primesIn 2 p_cut).card : ℝ) ≤
        ((cU tab 0 q_cut : ℚ) : ℝ) * ((cP tab 2 p_cut : ℚ) : ℝ) :=
      mul_le_mul hcU hcP (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) hcU)
    have hmulS := mul_le_mul_of_nonneg_left hprodS (show (0 : ℝ) ≤ 2 * (N : ℝ) by positivity)
    linarith
  -- 6. Qdiag (23/25 IsStar!)
  have hQdiag : (Qdiag.card : ℝ) ≤
      (23 : ℝ) / 25 * (if L = 4 then (s2_L4 : ℝ) else (s2_L5 : ℝ)) * (N : ℝ) + 3 * (L : ℝ) := by
    have hcR : (Qdiag.card : ℝ) ≤ ∑ q ∈ (u1In 0 q_cut).filter (fun q => q * q ∣ b * b + 1),
        (((Icc 1 N).filter (fun a => IsStar a ∧ a % (q * q) = b % (q * q))).card : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hpt : ∀ q ∈ (u1In 0 q_cut).filter (fun q => q * q ∣ b * b + 1),
        (((Icc 1 N).filter (fun a => IsStar a ∧ a % (q * q) = b % (q * q))).card : ℝ) ≤
          (23 : ℝ) / 25 * ((N : ℝ) / ((q : ℝ) * q)) + 3 := by
      intro q hq
      have hqU : IsU1 q := (mem_filter.mp (mem_filter.mp hq).1).2
      exact card_star_mod_sq_le N q (b % (q * q)) hqU (Nat.mod_lt b (Nat.mul_pos hqU.1.pos hqU.1.pos))
    exact (hcR.trans (sum_le_sum hpt)).trans (diag_sum_le_star hNNhi hbN hN1 hL)
  -- 7. midSet (sharp!)
  have hMid : ((midSet N b p_cut Y).card : ℝ) ≤
      ((s2P tab p_cut sq : ℚ) : ℝ) * (N : ℝ) + ((cP tab p_cut Y : ℚ) : ℝ) := by
    have hm := card_midSet_le_sharp N b p_cut sq Y (le_trans hNNhi hsq_ge) hpc_sq hsq_Y
    have hs := S2_primesIn_le htab p_cut sq
    have hc := card_primesIn_le htab htc p_cut Y
    have hmul := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N)
    linarith
  -- 8. exSetPred (2 ∣ b)
  have hMD_N : N * N + 1 ≤ bktD bid * ((Y + 1) * (Y + 1)) := by
    calc N * N + 1 ≤ Nhi * Nhi + 1 := by nlinarith
      _ ≤ _ := hMD
  have hK10_N : 10 * (N + 1) ≤ bktK10 bid * (Y + 1) := by omega
  have hEx : ((exSetPred (fun _ => True) N b Y).card : ℝ) ≤ (bktB_ev bid : ℝ) :=
    exSet_ev_le hbc (fun _ => True) hb1 hbN (le_trans hNNhi hNhi_bkt) hY hMD_N hK10_N h2b
  linarith

-- =========================================================================
-- Part 3E: 17-row rational certificate checker & all 6 case proofs for R3.H2
-- =========================================================================

abbrev CE := ℚ × ℚ
def addCE (a b : CE) : CE := (a.1 + b.1, a.2 + b.2)

structure RowMid where
  Nlo : ℕ
  Nhi : ℕ
  Y : ℕ
  Y2 : ℕ
  Yp : ℕ
  sq : ℕ
  sq2 : ℕ
  L : ℕ
  bid : ℕ

def resNo5SingleCE (q sq Y : ℕ) : CE :=
  ((1 : ℚ) / q * (1 - prodNo5Q + s2P tab90 17 sq),
   (2 : ℚ) ^ 6 - 1 + cP tab90 17 Y)

def resNo25SingleCE (q sq Y : ℕ) : CE :=
  ((1 : ℚ) / q * (1 - prodNo25Q + s2P tab90 17 sq),
   (2 : ℚ) ^ 5 - 1 + cP tab90 17 Y)

def resNo25CE (q T pc : ℕ) : CE :=
  ((T : ℚ) / q * (1 - prodNo25Q + s2P tab90 17 pc),
   (T : ℚ) * ((2 : ℚ) ^ 5 - 1 + cP tab90 17 pc))

def midSharpCE (pc sq Y : ℕ) : CE := (s2P tab90 pc sq, cP tab90 pc Y)

def vOddCE (q_main q_sub : ℕ) (r : RowMid) : CE :=
  ((1 / (q_main : ℚ) - 2 / (q_sub : ℚ)) * (1 - prodU29Q) +
    (2 / (q_main : ℚ)) * s2U tab90 29 200 + 2 * s2U tab90 200 r.sq,
   3 * ((3 : ℚ) ^ 3 - 1) + 2 * cU tab90 29 200 +
    2 * cU tab90 200 r.sq + cU tab90 r.sq r.Yp + (pellC2 r.Nhi r.Yp : ℚ))

def ceIb (r : RowMid) : CE :=
  let one := addCE (resNo5SingleCE 25 r.sq r.Y) (0, (bktB_Ib r.bid : ℚ))
  addCE one one

def ceII (r : RowMid) : CE :=
  let gSlope := (23 : ℚ) / 25 * (if r.L = 4 then s2_L4 else s2_L5)
  addCE
    (addCE (resNo25CE 25 2 250)
      (2 * s2U tab90 53 r.sq2, 2 * cU tab90 53 r.sq2 + cU tab90 r.sq2 r.Yp + (pellC2 r.Nhi r.Yp : ℚ)))
    (addCE
      (2 * s2U tab90 0 53 * s2P tab90 2 250 + gSlope,
       2 * cU tab90 0 53 * cP tab90 2 250 + 3 * (r.L : ℚ))
      (addCE (midSharpCE 250 r.sq r.Y) (0, (bktB_ev r.bid : ℚ))))

def ceIII1 (r : RowMid) : CE :=
  let t1 := addCE (addCE (resNo25CE 100 6 150) (midSharpCE 150 r.sq r.Y)) (0, (bktB_odd r.bid : ℚ))
  let t2 := addCE (addCE (resNo25CE 100 2 250) (midSharpCE 250 r.sq r.Y)) (0, (bktB_2m4 r.bid : ℚ))
  addCE (addCE t1 t2) (vOddCE 2 50 r)

def ceIII2a (r : RowMid) : CE :=
  let t2 := addCE (addCE (resNo25CE 100 2 250) (midSharpCE 250 r.sq r.Y)) (0, (bktB_2m4 r.bid : ℚ))
  addCE (addCE (2 / 100, 2) t2) (vOddCE 4 100 r)

def ceIII2b (r : RowMid) : CE :=
  let t1 := addCE (addCE (resNo25CE 100 3 180) (midSharpCE 180 r.sq r.Y)) (0, (bktB_odd5 r.bid : ℚ))
  let t2 := addCE (resNo25SingleCE 25 r.sq r.Y2) (0, (bktB_ev23 r.bid : ℚ))
  addCE (addCE (addCE (1 / 100, 1) t1) t2) (vOddCE 4 100 r)

def okCE (Nlo Nhi : ℕ) (c : CE) : Bool :=
  decide (c.1 * (Nlo : ℚ) + c.2 < ((Nlo : ℚ) - 6) / 25) &&
  decide (c.1 * (Nhi : ℚ) + c.2 < ((Nhi : ℚ) - 6) / 25)

def checkRowMid (r : RowMid) : Bool :=
  decide (1 ≤ r.Nlo) && decide (r.Nlo ≤ r.Nhi) &&
  decide (r.Nhi ≤ bktNhi r.bid) && decide (r.Nhi ≤ 160000000) &&
  decide (5 ≤ r.Y) && decide (5 ≤ r.Y2) && decide (1 ≤ r.Yp) &&
  decide (r.Nhi * r.Nhi + 1 ≤ bktD r.bid * ((r.Y + 1) * (r.Y + 1))) &&
  decide (10 * (r.Nhi + 1) ≤ bktK10 r.bid * (r.Y + 1)) &&
  decide (r.Nhi * r.Nhi + 1 ≤ bktD2 r.bid * ((r.Y2 + 1) * (r.Y2 + 1))) &&
  decide (10 * (r.Nhi + 1) ≤ bktK10_2 r.bid * (r.Y2 + 1)) &&
  decide (r.Nhi ≤ r.sq * r.sq) && decide (250 ≤ r.sq) && decide (r.sq ≤ r.Y) &&
  decide (r.sq ≤ r.Y2) && decide (r.sq ≤ r.Yp) &&
  decide (2 * r.Nhi ≤ r.sq2 * r.sq2) && decide (53 ≤ r.sq2) && decide (r.sq2 ≤ r.Yp) &&
  decide ((r.L = 4 ∧ r.Nhi < 9722453) ∨ (r.L = 5 ∧ r.Nhi < 515290009)) &&
  okCE r.Nlo r.Nhi (ceIb r) &&
  okCE r.Nlo r.Nhi (ceII r) &&
  okCE r.Nlo r.Nhi (ceIII1 r) &&
  okCE r.Nlo r.Nhi (ceIII2a r) &&
  okCE r.Nlo r.Nhi (ceIII2b r)

def rows17 : List RowMid := [
  ⟨   986747,   1100000,   33500,   20500,   25000,  1049,  1484, 4, 0⟩,
  ⟨  1100000,   1250000,   38100,   23300,   28000,  1119,  1582, 4, 0⟩,
  ⟨  1250000,   1600000,   38300,   24800,   32000,  1265,  1789, 4, 1⟩,
  ⟨  1600000,   2000000,   47900,   31000,   38000,  1415,  2000, 4, 1⟩,
  ⟨  2000000,   2450000,   58600,   38000,   44000,  1566,  2214, 4, 1⟩,
  ⟨  2450000,   3000000,   60000,   60000,   50000,  1733,  2450, 4, 2⟩,
  ⟨  3000000,   3650000,   73200,   73200,   60000,  1911,  2702, 4, 2⟩,
  ⟨  3650000,   4450000,   60200,   60200,   60000,  2110,  2984, 4, 3⟩,
  ⟨  4450000,   5800000,   78500,   78500,   72000,  2409,  3406, 4, 3⟩,
  ⟨  5800000,   7600000,  102600,  102600,   84000,  2757,  3899, 4, 3⟩,
  ⟨  7600000,   9700000,  131000,  131000,   90000,  3115,  4405, 4, 3⟩,
  ⟨  9700000,  14000000,  156500,  156500,  120000,  3742,  5292, 5, 4⟩,
  ⟨ 14000000,  22000000,  246000,  246000,  160000,  4691,  6634, 5, 4⟩,
  ⟨ 22000000,  34000000,  380000,  380000,  220000,  5831,  8247, 5, 4⟩,
  ⟨ 34000000,  60000000,  622000,  622000,  350000,  7746, 10955, 5, 5⟩,
  ⟨ 60000000, 100000000, 1036500, 1036500,  550000, 10000, 14143, 5, 5⟩,
  ⟨100000000, 160000000, 1658500, 1658500,  850000, 12650, 17889, 5, 5⟩
]

def chainMid : ℕ → ℕ → List RowMid → Bool
  | a, b, [] => a == b
  | a, b, r :: rs => r.Nlo == a && chainMid r.Nhi b rs

lemma rows17_ok : rows17.all checkRowMid = true := by decide +kernel
lemma chain17_ok : chainMid 986747 160000000 rows17 = true := by decide +kernel

lemma find_row_of_chain_le : ∀ (a b : ℕ) (rs : List RowMid),
    chainMid a b rs = true → ∀ N, a ≤ N → N ≤ b → a < b → ∃ r ∈ rs, r.Nlo ≤ N ∧ N ≤ r.Nhi := by
  intro a b rs
  induction rs generalizing a with
  | nil => intro hc N _ _ hlt; simp [chainMid] at hc; omega
  | cons r rs ih =>
    intro hc N h1 h2 _
    simp only [chainMid, Bool.and_eq_true, beq_iff_eq] at hc
    by_cases hle : N ≤ r.Nhi
    · exact ⟨r, List.mem_cons_self .., by omega, hle⟩
    · have hlt' : r.Nhi < b := by omega
      obtain ⟨r', hr', hlo', hhi'⟩ := ih r.Nhi hc.2 N (by omega) h2 hlt'
      exact ⟨r', List.mem_cons_of_mem _ hr', hlo', hhi'⟩

lemma nat_le_c7_of_okCE {N Nlo Nhi k : ℕ} {c : CE}
    (hlo : Nlo ≤ N) (hhi : N ≤ Nhi) (hok : okCE Nlo Nhi c = true)
    (hk : (k : ℝ) ≤ (c.1 : ℝ) * (N : ℝ) + (c.2 : ℝ)) : k ≤ c7 N := by
  simp only [okCE, Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 : (c.1 : ℝ) * (Nlo : ℝ) + (c.2 : ℝ) < ((Nlo : ℝ) - 6) / 25 := by exact_mod_cast hok.1
  have h2 : (c.1 : ℝ) * (Nhi : ℝ) + (c.2 : ℝ) < ((Nhi : ℝ) - 6) / 25 := by exact_mod_cast hok.2
  have hloR : (Nlo : ℝ) ≤ N := by exact_mod_cast hlo
  have hhiR : (N : ℝ) ≤ Nhi := by exact_mod_cast hhi
  have hN : (c.1 : ℝ) * (N : ℝ) + (c.2 : ℝ) < ((N : ℝ) - 6) / 25 := by
    rcases le_total ((c.1 : ℝ) - 1 / 25) 0 with h | h <;> nlinarith
  have hc7 := c7_ge_real N
  have hklt : (k : ℝ) < (c7 N : ℝ) := by linarith
  exact (Nat.cast_lt.mp hklt).le

private lemma coprime_100_of_not_25 {p : ℕ} (hp : p.Prime) (hn : p ∉ ({2, 5} : Finset ℕ)) :
    Nat.Coprime 100 p := by
  simp only [mem_insert, mem_singleton, not_or] at hn
  have h2 : Nat.Coprime 4 p := by
    change Nat.Coprime (2 ^ 2) p; apply Nat.Coprime.pow_left 2
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hd => hn.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)))
  have h5 : Nat.Coprime 25 p := by
    change Nat.Coprime (5 ^ 2) p; apply Nat.Coprime.pow_left 2
    exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (fun hd => hn.2 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)))
  exact Nat.Coprime.mul_left h2 h5

private lemma coprime_25_of_not_5 {p : ℕ} (hp : p.Prime) (hn : p ≠ 5) : Nat.Coprime 25 p := by
  change Nat.Coprime (5 ^ 2) p; apply Nat.Coprime.pow_left 2
  exact Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr
    (fun hd => hn ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hd)))

private lemma bad_no25_le_sharp (htc : Tab90Certs) {N b q pc sq Y : ℕ} (Tset : Finset ℕ) (Pa : ℕ → Prop)
    [DecidablePred Pa] (Btail : ℝ) (T : ℕ)
    (hq : q = 25 ∨ q = 100) (hTcard : Tset.card = T) (hTq : ∀ t ∈ Tset, t < q)
    (hT : ∀ a, Pa a → a % q ∈ Tset) (hexcl : ∀ a, Pa a → ∀ p ∈ ({2, 5} : Finset ℕ), ¬ p * p ∣ a * b + 1)
    (hsq : N ≤ sq * sq) (hpc_sq : pc ≤ sq) (hsq_Y : sq ≤ Y)
    (htail : ((exSetPred Pa N b Y).card : ℝ) ≤ Btail) :
    (badCount N Pa b : ℝ) ≤
      (((resNo25CE q T pc).1 : ℝ) + ((midSharpCE pc sq Y).1 : ℝ)) * (N : ℝ) +
      (((resNo25CE q T pc).2 : ℝ) + ((midSharpCE pc sq Y).2 : ℝ)) + Btail := by
  have htab := tab90_sound htc
  have hcop : ∀ p, p.Prime → p ∉ ({2, 5} : Finset ℕ) → Nat.Coprime q p := by
    intro p hp hn; rcases hq with rfl | rfl
    · simp only [mem_insert, mem_singleton, not_or] at hn; exact coprime_25_of_not_5 hp hn.2
    · exact coprime_100_of_not_25 hp hn
  have h := badCount_le_with_tail_sharp N b q 17 pc sq Y Tset {2, 5} Pa Btail (by omega) hTq hcop hT hexcl hsq hpc_sq hsq_Y htail
  rw [prod_smallP_17_no25, card_smallP_17_no25, hTcard] at h
  have hs1 := S2_primesIn_le htab 17 pc
  have hc1 := card_primesIn_le htab htc 17 pc
  have hs2 := S2_primesIn_le htab pc sq
  have hc2 := card_primesIn_le htab htc pc Y
  have hmul1 := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ (T : ℝ) / q * (N : ℝ) by positivity)
  have hmul2 := mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg N)
  have hmul3 := mul_le_mul_of_nonneg_left hc1 (Nat.cast_nonneg T)
  unfold resNo25CE midSharpCE; push_cast
  linarith

private lemma bad_no5_single_le_sharp (htc : Tab90Certs) {N b sq Y : ℕ} (t0 : ℕ) (Pa : ℕ → Prop)
    [DecidablePred Pa] (Btail : ℝ)
    (ht0 : t0 < 25) (hT : ∀ a, Pa a → a % 25 = t0)
    (hexcl : ∀ a, Pa a → ¬ 25 ∣ a * b + 1)
    (hsq : N ≤ sq * sq) (h17_sq : 17 ≤ sq) (hsq_Y : sq ≤ Y)
    (htail : ((exSetPred Pa N b Y).card : ℝ) ≤ Btail) :
    (badCount N Pa b : ℝ) ≤
      ((resNo5SingleCE 25 sq Y).1 : ℝ) * (N : ℝ) + ((resNo5SingleCE 25 sq Y).2 : ℝ) + Btail := by
  have htab := tab90_sound htc
  have h := badCount_single_le_sharp N b 25 t0 17 sq Y {5} Pa Btail (by decide) ht0
    (fun p hp hn => coprime_25_of_not_5 hp (by simpa using hn))
    hT (fun a ha p hp => by rw [mem_singleton.mp hp]; exact hexcl a ha) hsq h17_sq hsq_Y htail
  rw [prod_smallP_17_no5, card_smallP_17_no5] at h
  have hs1 := S2_primesIn_le htab 17 sq
  have hc1 := card_primesIn_le htab htc 17 Y
  have hmul1 := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ (1 : ℝ) / 25 * (N : ℝ) by positivity)
  unfold resNo5SingleCE; push_cast
  linarith

private lemma bad_no25_single_le_sharp (htc : Tab90Certs) {N b sq Y : ℕ} (t0 : ℕ) (Pa : ℕ → Prop)
    [DecidablePred Pa] (Btail : ℝ)
    (ht0 : t0 < 25) (hT : ∀ a, Pa a → a % 25 = t0)
    (hexcl : ∀ a, Pa a → ∀ p ∈ ({2, 5} : Finset ℕ), ¬ p * p ∣ a * b + 1)
    (hsq : N ≤ sq * sq) (h17_sq : 17 ≤ sq) (hsq_Y : sq ≤ Y)
    (htail : ((exSetPred Pa N b Y).card : ℝ) ≤ Btail) :
    (badCount N Pa b : ℝ) ≤
      ((resNo25SingleCE 25 sq Y).1 : ℝ) * (N : ℝ) + ((resNo25SingleCE 25 sq Y).2 : ℝ) + Btail := by
  have htab := tab90_sound htc
  have h := badCount_single_le_sharp N b 25 t0 17 sq Y {2, 5} Pa Btail (by decide) ht0
    (fun p hp hn => by simp only [mem_insert, mem_singleton, not_or] at hn; exact coprime_25_of_not_5 hp hn.2)
    hT hexcl hsq h17_sq hsq_Y htail
  rw [prod_smallP_17_no25, card_smallP_17_no25] at h
  have hs1 := S2_primesIn_le htab 17 sq
  have hc1 := card_primesIn_le htab htc 17 Y
  have hmul1 := mul_le_mul_of_nonneg_left hs1 (show (0 : ℝ) ≤ (1 : ℝ) / 25 * (N : ℝ) by positivity)
  unfold resNo25SingleCE; push_cast
  linarith

private lemma classCount_mod100_le (N : ℕ) (P : ℕ → Prop) [DecidablePred P] (Tset : Finset ℕ) (T : ℕ)
    (hcard : Tset.card = T) (hT : ∀ a, P a → a % 100 ∈ Tset) :
    (classCount N P : ℝ) ≤ (T : ℝ) / 100 * (N : ℝ) + (T : ℝ) := by
  have hsub : (Icc 1 N).filter P ⊆ (Icc 1 N).filter (fun a => a % 100 ∈ Tset) := by
    intro a ha; simp only [mem_filter] at ha ⊢; exact ⟨ha.1, hT a ha.2⟩
  have hle : (classCount N P : ℝ) ≤ (T : ℝ) * (((N / 100 : ℕ) : ℝ) + 1) := by
    have h1 := (card_le_card hsub).trans (PrimeTab90.card_mod_mem_le N 100 Tset)
    rw [hcard] at h1; unfold classCount; exact_mod_cast h1
  have hdiv : ((N / 100 : ℕ) : ℝ) ≤ (N : ℝ) / 100 := Nat.cast_div_le
  have hmul := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg T)
  linarith

structure MidBounds (N : ℕ) : Prop where
  caseIb : ∀ b b', Witness N b → b % 25 = 7 → Witness N b' → b' % 25 = 18 →
    badCount N (fun a => a % 25 = 18) b + badCount N (fun a => a % 25 = 7) b' ≤ c7 N
  caseII : ∀ b, Witness N b → IsStar b → b % 2 = 0 →
    badCount N (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount N b ≤ c7 N
  caseIII1 : ∀ b₁ b₃, Witness N b₁ → IsStar b₁ → b₁ % 4 = 1 → Witness N b₃ → IsStar b₃ → b₃ % 4 = 3 →
    badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
    badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ +
    vCount N (fun x => IsStar x ∧ x % 2 = 1) ≤ c7 N
  caseIII2a : ∀ b r, Witness N b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    classCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r) +
    badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b +
    vCount N (fun x => IsStar x ∧ x % 4 = r) ≤ c7 N
  caseIII2b7 : ∀ b b' r, Witness N b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    Witness N b' → b' % 25 = 7 → b' % 2 = 0 →
    classCount N (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) +
    badCount N (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount N (fun a => a % 25 = 18) b' +
    vCount N (fun x => IsStar x ∧ x % 4 = r) ≤ c7 N
  caseIII2b18 : ∀ b b' r, Witness N b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    Witness N b' → b' % 25 = 18 → b' % 2 = 0 →
    classCount N (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) +
    badCount N (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount N (fun a => a % 25 = 7) b' +
    vCount N (fun x => IsStar x ∧ x % 4 = r) ≤ c7 N

theorem midBounds_of_row (hbc : BucketCerts) (htc : Tab90Certs) (r : RowMid)
    (hr : checkRowMid r = true) {N : ℕ} (hlo : r.Nlo ≤ N) (hhi : N ≤ r.Nhi) :
    MidBounds N := by
  unfold checkRowMid at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNlo1, hNloNhi⟩, hNhi_bkt⟩, hNhi160⟩, hY5⟩, hY2_5⟩, hYp1⟩,
    hMD⟩, hK10⟩, hMD2⟩, hK10_2⟩, hsq⟩, h250⟩, hsqY⟩, hsqY2⟩, hsqYp⟩,
    hsq2⟩, h53⟩, hsq2Yp⟩, hL⟩, hokIb⟩, hokII⟩, hokIII1⟩, hokIII2a⟩, hokIII2b⟩ := hr
  have hN1 : 1 ≤ N := by omega
  have hNbkt : N ≤ bktNhi r.bid := le_trans hhi hNhi_bkt
  have hsq_N : N ≤ r.sq * r.sq := le_trans hhi hsq
  have hMD_N : N * N + 1 ≤ bktD r.bid * ((r.Y + 1) * (r.Y + 1)) := by
    calc N * N + 1 ≤ r.Nhi * r.Nhi + 1 := by nlinarith
      _ ≤ _ := hMD
  have hK10_N : 10 * (N + 1) ≤ bktK10 r.bid * (r.Y + 1) := by omega
  have hMD2_N : N * N + 1 ≤ bktD2 r.bid * ((r.Y2 + 1) * (r.Y2 + 1)) := by
    calc N * N + 1 ≤ r.Nhi * r.Nhi + 1 := by nlinarith
      _ ≤ _ := hMD2
  have hK10_2_N : 10 * (N + 1) ≤ bktK10_2 r.bid * (r.Y2 + 1) := by omega
  have htab := tab90_sound htc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Case Ib
    intro b b' hwb hb7 hwb' hb18
    apply nat_le_c7_of_okCE hlo hhi hokIb
    have hb1 := (mem_Icc.mp hwb.1).1; have hbN := (mem_Icc.mp hwb.1).2
    have hb1' := (mem_Icc.mp hwb'.1).1; have hbN' := (mem_Icc.mp hwb'.1).2
    have h1 := bad_no5_single_le_sharp htc (sq := r.sq) (Y := r.Y) 18 (fun a => a % 25 = 18) (bktB_Ib r.bid : ℝ)
        (by decide) (fun _ h => h)
        (fun a ha => by rw [F2_eighteen a b ha, hb7]; decide) hsq_N (by omega) hsqY
        (exSet_Ib_le hbc _ hb1 hbN hNbkt hY5 hMD_N hK10_N (by intro h5; omega)
          (fun a ha => by
            have ha5 : a % 5 = 3 := by omega
            have hb5 : b % 5 = 2 := by omega
            rw [mod_mul_add_one a b 5, ha5, hb5]))
    have h2 := bad_no5_single_le_sharp htc (sq := r.sq) (Y := r.Y) 7 (fun a => a % 25 = 7) (bktB_Ib r.bid : ℝ)
        (by decide) (fun _ h => h)
        (fun a ha => F3 a b' ha hb18) hsq_N (by omega) hsqY
        (exSet_Ib_le hbc _ hb1' hbN' hNbkt hY5 hMD_N hK10_N (by intro h5; omega)
          (fun a ha => by
            have ha5 : a % 5 = 2 := by omega
            have hb5 : b' % 5 = 3 := by omega
            rw [mod_mul_add_one a b' 5, ha5, hb5]))
    unfold ceIb addCE; dsimp only; push_cast
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))
  · -- Case II
    intro b hwb hstarb hbeven
    apply nat_le_c7_of_okCE hlo hhi hokII
    have hII := caseII_le htab hbc htc (q_cut := 53) (p_cut := 250) (sq := r.sq) (sq2 := r.sq2)
      hN1 hhi hNhi_bkt hNhi160 hY5 hYp1 hMD hK10 hsq h250 hsqY hsq2 h53 hsq2Yp hL hwb hstarb hbeven
    unfold ceII addCE resNo25CE midSharpCE; dsimp only
    rcases hL with ⟨hL4, _⟩ | ⟨hL5, _⟩
    · simp only [hL4, ↓reduceIte] at hII ⊢; push_cast; exact hII.trans (le_of_eq (by ring))
    · simp only [hL5, show ¬ (5 = 4) by decide, ↓reduceIte] at hII ⊢; push_cast; exact hII.trans (le_of_eq (by ring))
  · -- Case III.1
    intro b₁ b₃ hwb₁ hs₁ hr₁ hwb₃ hs₃ hr₃
    apply nat_le_c7_of_okCE hlo hhi hokIII1
    have hb₁1 := (mem_Icc.mp hwb₁.1).1; have hb₁N := (mem_Icc.mp hwb₁.1).2
    have hb₃1 := (mem_Icc.mp hwb₃.1).1; have hb₃N := (mem_Icc.mp hwb₃.1).2
    let T6 : Finset ℕ := (range 100).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0))
    let T2 : Finset ℕ := (range 100).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3)
    have h1 := bad_no25_le_sharp htc (q := 100) (pc := 150) (sq := r.sq) (Y := r.Y) T6
      (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) (bktB_odd r.bid : ℝ) 6
      (Or.inr rfl) (by decide) (fun t ht => mem_range.mp (mem_filter.mp ht).1)
      (fun a ha => by
        simp only [T6, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
        have h25 : (a % 100) % 25 = a % 25 := Nat.mod_mod_of_dvd a (by decide)
        have h4 : (a % 100) % 4 = a % 4 := Nat.mod_mod_of_dvd a (by decide)
        have h2 : (a % 100) % 2 = a % 2 := Nat.mod_mod_of_dvd a (by decide)
        rw [h25, h4, h2]; exact ha)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · have hmod := Nat.mod_eq_zero_of_dvd hd
          rw [mod_mul_add_one a b₁ 4, hr₁] at hmod; omega
        · rcases ha.1 with h7 | h18
          · exact hs₁.1 ((F2_seven a b₁ h7).mp (by simpa using hd))
          · exact hs₁.2 ((F2_eighteen a b₁ h18).mp (by simpa using hd)))
      hsq_N (by omega) hsqY
      (exSet_odd_le hbc _ hb₁1 hb₁N hNbkt hY5 hMD_N hK10_N (by intro h2; omega)
        (fun a ha => by rw [mod_mul_add_one a b₁ 4, hr₁]; omega))
    have h2 := bad_no25_le_sharp htc (q := 100) (pc := 250) (sq := r.sq) (Y := r.Y) T2
      (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) (bktB_2m4 r.bid : ℝ) 2
      (Or.inr rfl) (by decide) (fun t ht => mem_range.mp (mem_filter.mp ht).1)
      (fun a ha => by
        simp only [T2, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
        have h25 : (a % 100) % 25 = a % 25 := Nat.mod_mod_of_dvd a (by decide)
        have h4 : (a % 100) % 4 = a % 4 := Nat.mod_mod_of_dvd a (by decide)
        rw [h25, h4]; exact ha)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · have hmod := Nat.mod_eq_zero_of_dvd hd
          rw [mod_mul_add_one a b₃ 4, ha.2, hr₃] at hmod; norm_num at hmod
        · rcases ha.1 with h7 | h18
          · exact hs₃.1 ((F2_seven a b₃ h7).mp (by simpa using hd))
          · exact hs₃.2 ((F2_eighteen a b₃ h18).mp (by simpa using hd)))
      hsq_N h250 hsqY
      (exSet_2m4_le hbc _ hb₃1 hb₃N hNbkt hY5 hMD_N hK10_N (by intro h2; omega)
        (fun a ha => by rw [mod_mul_add_one a b₃ 4, ha.2, hr₃]))
    have hv := vCount_odd_23_le htab htc (q_main := 2) (r := 1) (p_mid := 200) hhi hNhi160 hYp1
      (Or.inl rfl) (by decide) (by decide) hsq (by omega) hsqYp
    unfold ceIII1 addCE vOddCE; dsimp only; push_cast at hv ⊢
    exact (add_le_add (add_le_add h1 h2) hv).trans (le_of_eq (by ring))
  · -- Case III.2.a
    intro b r4 hwb hsb hbr hr13
    apply nat_le_c7_of_okCE hlo hhi hokIII2a
    have hb1 := (mem_Icc.mp hwb.1).1; have hbN := (mem_Icc.mp hwb.1).2
    let Tc : Finset ℕ := (range 100).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r4)
    let Tb : Finset ℕ := (range 100).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r4)
    have hTc_card : Tc.card = 2 := by rcases hr13 with rfl | rfl <;> decide
    have hTb_card : Tb.card = 2 := by rcases hr13 with rfl | rfl <;> decide
    have hc := classCount_mod100_le N _ Tc 2 hTc_card (fun a ha => by
      simp only [Tc, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
      rw [Nat.mod_mod_of_dvd a (by decide : 25 ∣ 100), Nat.mod_mod_of_dvd a (by decide : 4 ∣ 100)]; exact ha)
    have h2 := bad_no25_le_sharp htc (q := 100) (pc := 250) (sq := r.sq) (Y := r.Y) Tb
      (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r4) (bktB_2m4 r.bid : ℝ) 2
      (Or.inr rfl) hTb_card (fun t ht => mem_range.mp (mem_filter.mp ht).1)
      (fun a ha => by
        simp only [Tb, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
        rw [Nat.mod_mod_of_dvd a (by decide : 25 ∣ 100), Nat.mod_mod_of_dvd a (by decide : 4 ∣ 100)]; exact ha)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · have hmod := Nat.mod_eq_zero_of_dvd hd
          rw [mod_mul_add_one a b 4, ha.2, hbr] at hmod; rcases hr13 with rfl | rfl <;> norm_num at hmod
        · rcases ha.1 with h7 | h18
          · exact hsb.1 ((F2_seven a b h7).mp (by simpa using hd))
          · exact hsb.2 ((F2_eighteen a b h18).mp (by simpa using hd)))
      hsq_N h250 hsqY
      (exSet_2m4_le hbc _ hb1 hbN hNbkt hY5 hMD_N hK10_N (by intro h2; rcases hr13 with rfl | rfl <;> omega)
        (fun a ha => by rw [mod_mul_add_one a b 4, ha.2, hbr]; rcases hr13 with rfl | rfl <;> decide))
    have hv := vCount_odd_23_le htab htc (q_main := 4) (r := r4) (p_mid := 200) hhi hNhi160 hYp1 (Or.inr rfl)
      (by rcases hr13 with rfl | rfl <;> decide) (by rcases hr13 with rfl | rfl <;> decide) hsq (by omega) hsqYp
    unfold ceIII2a addCE vOddCE; dsimp only; push_cast at hc hv ⊢
    exact (add_le_add (add_le_add hc h2) hv).trans (le_of_eq (by ring))
  · -- Case III.2.b7
    intro b b' r4 hwb hsb hbr hr13 hwb' hb'7 hb'ev
    apply nat_le_c7_of_okCE hlo hhi hokIII2b
    have hb1 := (mem_Icc.mp hwb.1).1; have hbN := (mem_Icc.mp hwb.1).2
    have hb1' := (mem_Icc.mp hwb'.1).1; have hbN' := (mem_Icc.mp hwb'.1).2
    let Tc : Finset ℕ := (range 100).filter (fun a => a % 25 = 7 ∧ a % 4 = 4 - r4)
    let Tb : Finset ℕ := (range 100).filter (fun a => a % 25 = 7 ∧ (a % 4 = r4 ∨ a % 2 = 0))
    have hTc_card : Tc.card = 1 := by rcases hr13 with rfl | rfl <;> decide
    have hTb_card : Tb.card = 3 := by rcases hr13 with rfl | rfl <;> decide
    have hc := classCount_mod100_le N _ Tc 1 hTc_card (fun a ha => by
      simp only [Tc, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
      rw [Nat.mod_mod_of_dvd a (by decide : 25 ∣ 100), Nat.mod_mod_of_dvd a (by decide : 4 ∣ 100)]; exact ha)
    have h1 := bad_no25_le_sharp htc (q := 100) (pc := 180) (sq := r.sq) (Y := r.Y) Tb
      (fun a => a % 25 = 7 ∧ (a % 4 = r4 ∨ a % 2 = 0)) (bktB_odd5 r.bid : ℝ) 3
      (Or.inr rfl) hTb_card (fun t ht => mem_range.mp (mem_filter.mp ht).1)
      (fun a ha => by
        simp only [Tb, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
        rw [Nat.mod_mod_of_dvd a (by decide : 25 ∣ 100), Nat.mod_mod_of_dvd a (by decide : 4 ∣ 100),
          Nat.mod_mod_of_dvd a (by decide : 2 ∣ 100)]; exact ha)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · have hmod := Nat.mod_eq_zero_of_dvd hd
          rw [mod_mul_add_one a b 4, hbr] at hmod; rcases hr13 with rfl | rfl <;> omega
        · exact hsb.1 ((F2_seven a b ha.1).mp (by simpa using hd)))
      hsq_N (by omega) hsqY
      (exSet_odd5_le hbc _ hb1 hbN hNbkt hY5 hMD_N hK10_N (by intro h2; rcases hr13 with rfl | rfl <;> omega)
        (fun a ha => by rw [mod_mul_add_one a b 4, hbr]; rcases hr13 with rfl | rfl <;> omega)
        2 (Or.inl rfl) (fun a ha => by omega))
    have h2 := bad_no25_single_le_sharp htc (sq := r.sq) (Y := r.Y2) 18
      (fun a => a % 25 = 18) (bktB_ev23 r.bid : ℝ)
      (by decide) (fun _ h => h)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact F4_even a b' (Or.inr hb'ev) (dvd_trans (by decide : 2 ∣ 2 * 2) hd)
        · rw [F2_eighteen a b' ha, hb'7] at hd; norm_num at hd)
      hsq_N (by omega) hsqY2
      (exSet_ev23_le hbc _ hb1' hbN' hNbkt hY2_5 hMD2_N hK10_2_N (Nat.dvd_of_mod_eq_zero hb'ev)
        (by intro h5; omega) (fun a ha => by
          have ha5 : a % 5 = 3 := by omega
          have hb5 : b' % 5 = 2 := by omega
          rw [mod_mul_add_one a b' 5, ha5, hb5]))
    have hv := vCount_odd_23_le htab htc (q_main := 4) (r := r4) (p_mid := 200) hhi hNhi160 hYp1 (Or.inr rfl)
      (by rcases hr13 with rfl | rfl <;> decide) (by rcases hr13 with rfl | rfl <;> decide) hsq (by omega) hsqYp
    unfold ceIII2b addCE vOddCE; dsimp only; push_cast at hc hv ⊢
    exact (add_le_add (add_le_add (add_le_add hc h1) h2) hv).trans (le_of_eq (by ring))
  · -- Case III.2.b18
    intro b b' r4 hwb hsb hbr hr13 hwb' hb'18 hb'ev
    apply nat_le_c7_of_okCE hlo hhi hokIII2b
    have hb1 := (mem_Icc.mp hwb.1).1; have hbN := (mem_Icc.mp hwb.1).2
    have hb1' := (mem_Icc.mp hwb'.1).1; have hbN' := (mem_Icc.mp hwb'.1).2
    let Tc : Finset ℕ := (range 100).filter (fun a => a % 25 = 18 ∧ a % 4 = 4 - r4)
    let Tb : Finset ℕ := (range 100).filter (fun a => a % 25 = 18 ∧ (a % 4 = r4 ∨ a % 2 = 0))
    have hTc_card : Tc.card = 1 := by rcases hr13 with rfl | rfl <;> decide
    have hTb_card : Tb.card = 3 := by rcases hr13 with rfl | rfl <;> decide
    have hc := classCount_mod100_le N _ Tc 1 hTc_card (fun a ha => by
      simp only [Tc, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
      rw [Nat.mod_mod_of_dvd a (by decide : 25 ∣ 100), Nat.mod_mod_of_dvd a (by decide : 4 ∣ 100)]; exact ha)
    have h1 := bad_no25_le_sharp htc (q := 100) (pc := 180) (sq := r.sq) (Y := r.Y) Tb
      (fun a => a % 25 = 18 ∧ (a % 4 = r4 ∨ a % 2 = 0)) (bktB_odd5 r.bid : ℝ) 3
      (Or.inr rfl) hTb_card (fun t ht => mem_range.mp (mem_filter.mp ht).1)
      (fun a ha => by
        simp only [Tb, mem_filter, mem_range, Nat.mod_lt _ (by decide : 0 < 100), true_and]
        rw [Nat.mod_mod_of_dvd a (by decide : 25 ∣ 100), Nat.mod_mod_of_dvd a (by decide : 4 ∣ 100),
          Nat.mod_mod_of_dvd a (by decide : 2 ∣ 100)]; exact ha)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · have hmod := Nat.mod_eq_zero_of_dvd hd
          rw [mod_mul_add_one a b 4, hbr] at hmod; rcases hr13 with rfl | rfl <;> omega
        · exact hsb.2 ((F2_eighteen a b ha.1).mp (by simpa using hd)))
      hsq_N (by omega) hsqY
      (exSet_odd5_le hbc _ hb1 hbN hNbkt hY5 hMD_N hK10_N (by intro h2; rcases hr13 with rfl | rfl <;> omega)
        (fun a ha => by rw [mod_mul_add_one a b 4, hbr]; rcases hr13 with rfl | rfl <;> omega)
        3 (Or.inr rfl) (fun a ha => by omega))
    have h2 := bad_no25_single_le_sharp htc (sq := r.sq) (Y := r.Y2) 7
      (fun a => a % 25 = 7) (bktB_ev23 r.bid : ℝ)
      (by decide) (fun _ h => h)
      (fun a ha p hp hd => by
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact F4_even a b' (Or.inr hb'ev) (dvd_trans (by decide : 2 ∣ 2 * 2) hd)
        · exact F3 a b' ha hb'18 (by simpa using hd))
      hsq_N (by omega) hsqY2
      (exSet_ev23_le hbc _ hb1' hbN' hNbkt hY2_5 hMD2_N hK10_2_N (Nat.dvd_of_mod_eq_zero hb'ev)
        (by intro h5; omega) (fun a ha => by
          have ha5 : a % 5 = 2 := by omega
          have hb5 : b' % 5 = 3 := by omega
          rw [mod_mul_add_one a b' 5, ha5, hb5]))
    have hv := vCount_odd_23_le htab htc (q_main := 4) (r := r4) (p_mid := 200) hhi hNhi160 hYp1 (Or.inr rfl)
      (by rcases hr13 with rfl | rfl <;> decide) (by rcases hr13 with rfl | rfl <;> decide) hsq (by omega) hsqYp
    unfold ceIII2b addCE vOddCE; dsimp only; push_cast at hc hv ⊢
    exact (add_le_add (add_le_add (add_le_add hc h1) h2) hv).trans (le_of_eq (by ring))

theorem midBounds_all (hbc : BucketCerts) (htc : Tab90Certs) {N : ℕ}
    (hlo : 986747 ≤ N) (hhi : N ≤ 160000000) : MidBounds N := by
  obtain ⟨r, hr_mem, hlo', hhi'⟩ := find_row_of_chain_le 986747 160000000 rows17 chain17_ok N hlo hhi (by decide)
  exact midBounds_of_row hbc htc r (List.all_eq_true.mp rows17_ok r hr_mem) hlo' hhi'

-- =========================================================================
-- Part 3F: 6-case reduction directly to OMA.R_Erdos848_erdos_848_R3.H2
-- =========================================================================

private lemma card_le_two {A : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ A, P a ∨ Q a) : A.card ≤ (A.filter P).card + (A.filter Q).card := by
  calc A.card ≤ (A.filter P ∪ A.filter Q).card := by
        apply card_le_card; intro a ha
        rcases h a ha with hp | hq
        · exact mem_union_left _ (mem_filter.mpr ⟨ha, hp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ha, hq⟩)
    _ ≤ _ := Finset.card_union_le _ _

theorem R3_H2_of_certs (hbc : BucketCerts) (htc : Tab90Certs) :
    OMA.R_Erdos848_erdos_848_R3.H2 := by
  classical
  intro N hNlo hNhi A hsub hcompat
  have hb := midBounds_all hbc htc hNlo hNhi
  change A.card ≤ c7 N
  have wit {x : ℕ} (hx : x ∈ A) : Witness N x := ⟨hsub hx, hcompat x hx x hx⟩
  have filter_le_bad {b : ℕ} (hbA : b ∈ A) (P : ℕ → Prop) [DecidablePred P] :
      (A.filter P).card ≤ badCount N P b := by
    apply card_le_card; intro a ha; rw [mem_filter] at ha
    exact mem_filter.mpr ⟨hsub ha.1, ha.2, hcompat a ha.1 b hbA⟩
  have filter_le_class (P : ℕ → Prop) [DecidablePred P] : (A.filter P).card ≤ classCount N P := by
    apply card_le_card; intro a ha; rw [mem_filter] at ha; exact mem_filter.mpr ⟨hsub ha.1, ha.2⟩
  have filter_le_v (P : ℕ → Prop) [DecidablePred P] : (A.filter P).card ≤ vCount N P := by
    apply card_le_card; intro a ha; rw [mem_filter] at ha; exact mem_filter.mpr ⟨hsub ha.1, ha.2, hcompat a ha.1 a ha.1⟩
  have class7_eq_c7 : classCount N (fun a => a % 25 = 7) = c7 N := C7set_card N
  have class18_le_c7 : classCount N (fun a => a % 25 = 18) ≤ c7 N := by
    rw [← class7_eq_c7]
    apply card_le_card_of_injOn (fun a => a - 11)
    · intro a ha; simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha ⊢
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · intro a ha b' hb' h; simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc] at ha hb'
      change a - 11 = b' - 11 at h; omega
  have hsplit : A.card ≤ (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card + (A.filter IsStar).card :=
    card_le_two _ _ (fun a _ => by dsimp [IsStar]; omega)
  by_cases hII : ∃ b ∈ A, IsStar b ∧ b % 2 = 0
  · obtain ⟨b, hbA, hbs, hbe⟩ := hII
    have h1 := filter_le_bad hbA (fun a => a % 25 = 7 ∨ a % 25 = 18)
    have h2 : (A.filter IsStar).card ≤ lemCCount N b := by
      apply card_le_card; intro x hx; rw [mem_filter] at hx
      exact mem_filter.mpr ⟨hsub hx.1, hx.2, hcompat x hx.1 x hx.1, hcompat x hx.1 b hbA⟩
    have := hb.caseII b (wit hbA) hbs hbe
    omega
  push Not at hII
  have hodd : ∀ x ∈ A, IsStar x → x % 2 = 1 := fun x hx hs => by have := hII x hx hs; omega
  by_cases hIII1 : ∃ b₁ ∈ A, ∃ b₃ ∈ A, IsStar b₁ ∧ b₁ % 4 = 1 ∧ IsStar b₃ ∧ b₃ % 4 = 3
  · obtain ⟨b₁, hb₁, b₃, hb₃, hs₁, hr₁, hs₃, hr₃⟩ := hIII1
    have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
        badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
        badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ := by
      have c := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 4 = 1 ∨ a % 2 = 0) (fun a => a % 4 = 3) (fun a _ => by omega)
      simp only [filter_filter] at c
      have e1 := filter_le_bad hb₁ (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0))
      have e2 := filter_le_bad hb₃ (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3)
      omega
    have hS : (A.filter IsStar).card ≤ vCount N (fun x => IsStar x ∧ x % 2 = 1) := by
      calc (A.filter IsStar).card = (A.filter (fun x => IsStar x ∧ x % 2 = 1)).card := by
            congr 1; apply filter_congr; intro x hx; exact ⟨fun hs => ⟨hs, hodd x hx hs⟩, fun h => h.1⟩
        _ ≤ _ := filter_le_v _
    have := hb.caseIII1 b₁ b₃ (wit hb₁) hs₁ hr₁ (wit hb₃) hs₃ hr₃
    omega
  push Not at hIII1
  by_cases hStar : ∃ b ∈ A, IsStar b
  · obtain ⟨b, hbA, hbs⟩ := hStar
    set r := b % 4 with hr
    have hr13 : r = 1 ∨ r = 3 := by have := hodd b hbA hbs; omega
    have hAllr : ∀ x ∈ A, IsStar x → x % 4 = r := by
      intro x hx hxs; have hxo := hodd x hx hxs
      rcases hr13 with h1 | h3
      · by_contra hne; exact hIII1 b hbA x hx hbs (by omega) hxs (by omega)
      · by_contra hne; exact hIII1 x hx b hbA hxs (by omega) hbs (by omega)
    have hS : (A.filter IsStar).card ≤ vCount N (fun x => IsStar x ∧ x % 4 = r) := by
      calc (A.filter IsStar).card = (A.filter (fun x => IsStar x ∧ x % 4 = r)).card := by
            congr 1; apply filter_congr; intro x hx; exact ⟨fun hs => ⟨hs, hAllr x hx hs⟩, fun h => h.1⟩
        _ ≤ _ := filter_le_v _
    by_cases hEven : ∃ b' ∈ A, (b' % 25 = 7 ∨ b' % 25 = 18) ∧ b' % 2 = 0
    · obtain ⟨b', hb', h78, hbe'⟩ := hEven
      rcases h78 with h7 | h18
      · have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
            classCount N (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) +
            badCount N (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
            badCount N (fun a => a % 25 = 18) b' := by
          have c1 := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
            (fun a => a % 25 = 7) (fun a => a % 25 = 18) (fun a ha => (mem_filter.mp ha).2)
          have c2 := card_le_two (A := (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).filter (fun a => a % 25 = 7))
            (fun a => a % 4 = 4 - r) (fun a => a % 4 = r ∨ a % 2 = 0) (fun a _ => by omega)
          simp only [filter_filter] at c1 c2
          have e1 := filter_le_class (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
          have e2 := filter_le_bad hbA (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0))
          have e3 := filter_le_bad hb' (fun a => a % 25 = 18)
          have s1 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7) ∧ a % 4 = 4 - r)).card ≤
              (A.filter fun a => a % 25 = 7 ∧ a % 4 = 4 - r).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s2 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7) ∧ (a % 4 = r ∨ a % 2 = 0))).card ≤
              (A.filter fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s3 : ((A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18)).card ≤
              (A.filter fun a => a % 25 = 18).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
          omega
        have := hb.caseIII2b7 b b' r (wit hbA) hbs rfl hr13 (wit hb') h7 hbe'
        omega
      · have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
            classCount N (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) +
            badCount N (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
            badCount N (fun a => a % 25 = 7) b' := by
          have c1 := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
            (fun a => a % 25 = 18) (fun a => a % 25 = 7) (fun a ha => (mem_filter.mp ha).2.symm)
          have c2 := card_le_two (A := (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).filter (fun a => a % 25 = 18))
            (fun a => a % 4 = 4 - r) (fun a => a % 4 = r ∨ a % 2 = 0) (fun a _ => by omega)
          simp only [filter_filter] at c1 c2
          have e1 := filter_le_class (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
          have e2 := filter_le_bad hbA (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0))
          have e3 := filter_le_bad hb' (fun a => a % 25 = 7)
          have s1 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18) ∧ a % 4 = 4 - r)).card ≤
              (A.filter fun a => a % 25 = 18 ∧ a % 4 = 4 - r).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s2 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18) ∧ (a % 4 = r ∨ a % 2 = 0))).card ≤
              (A.filter fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s3 : ((A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7)).card ≤
              (A.filter fun a => a % 25 = 7).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
          omega
        have := hb.caseIII2b18 b b' r (wit hbA) hbs rfl hr13 (wit hb') h18 hbe'
        omega
    · push Not at hEven
      have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
          classCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r) +
          badCount N (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b := by
        have c := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
          (fun a => a % 4 = 4 - r) (fun a => a % 4 = r) (fun a ha => by
            have ha' := mem_filter.mp ha; have := hEven a ha'.1 ha'.2; omega)
        simp only [filter_filter] at c
        have e1 := filter_le_class (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)
        have e2 := filter_le_bad hbA (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r)
        omega
      have := hb.caseIII2a b r (wit hbA) hbs rfl hr13
      omega
  · push Not at hStar
    have hS0 : (A.filter IsStar).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => hStar x hx
    have h78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
        (A.filter (fun a => a % 25 = 7)).card + (A.filter (fun a => a % 25 = 18)).card := by
      have c := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 25 = 7) (fun a => a % 25 = 18) (fun a ha => (mem_filter.mp ha).2)
      simp only [filter_filter] at c
      have s1 : (A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7).card ≤ (A.filter fun a => a % 25 = 7).card :=
        card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
      have s2 : (A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18).card ≤ (A.filter fun a => a % 25 = 18).card :=
        card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
      omega
    by_cases h7 : ∃ b ∈ A, b % 25 = 7
    · by_cases h18 : ∃ b' ∈ A, b' % 25 = 18
      · obtain ⟨b, hbA, hb7⟩ := h7
        obtain ⟨b', hbA', hb18⟩ := h18
        have e1 := filter_le_bad hbA (fun a => a % 25 = 18)
        have e2 := filter_le_bad hbA' (fun a => a % 25 = 7)
        have := hb.caseIb b b' (wit hbA) hb7 (wit hbA') hb18
        omega
      · push Not at h18
        have h0 : (A.filter (fun a => a % 25 = 18)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => h18 x hx
        have e := filter_le_class (fun a => a % 25 = 7)
        rw [class7_eq_c7] at e; omega
    · push Not at h7
      have h0 : (A.filter (fun a => a % 25 = 7)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => h7 x hx
      have e := filter_le_class (fun a => a % 25 = 18)
      omega

end Erdos848Mid

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R3.H2 :=
  Erdos848Mid.R3_H2_of_certs QRPrune.bucketCerts PrimeTab90.tab90Certs
