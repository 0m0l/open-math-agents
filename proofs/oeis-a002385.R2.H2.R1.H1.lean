import OMAReductions.R_oeis_a002385_R2_H2_R1
import Mathlib

/-!
Leaf oeis-a002385.R2.H2.R1.H1: there is no 7-digit palindromic prime p whose index pi(p) is a
5-digit palindromic prime.

Method (own computation, checked by the kernel):
* a sieve of Eratosthenes below 1299710 as one packed bitset (a natural number); the multiples of q
  form the geometric series (2^(qK) - 1) / (2^q - 1); sieving with 2, 3 and all 6k+5, 6k+7 <= 1141;
* prefix prime counts by a SWAR popcount (pairwise field sums with masks), proved correct;
* pi(1299709) = 100000 forces p <= 1299709, so p = 1bcdcb1 with b <= 2 (300 candidates);
* for each candidate that is prime, pi(p) (computed segment by segment) is not a 5-digit palindrome.
-/

namespace A2385H1A

def q7P (w : Nat) : (Nat → Nat) → Nat → Nat
  | _, 0 => 0
  | f, m + 1 => f 0 + 2 ^ w * q7P w (fun j => f (j + 1)) m

theorem q7P_zero (w : Nat) (f : Nat → Nat) : q7P w f 0 = 0 := rfl
theorem q7P_succ (w : Nat) (f : Nat → Nat) (m : Nat) :
    q7P w f (m + 1) = f 0 + 2 ^ w * q7P w (fun j => f (j + 1)) m := rfl

theorem q7land_split {n u v c d : Nat} (hu : u < 2 ^ n) (hc : c < 2 ^ n) :
    (u + 2 ^ n * v) &&& (c + 2 ^ n * d) = (u &&& c) + 2 ^ n * (v &&& d) := by
  have hp : 0 < 2 ^ n := Nat.two_pow_pos n
  have h1 : ((u + 2 ^ n * v) &&& (c + 2 ^ n * d)) % 2 ^ n = u &&& c := by
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hc]
  have h2 : ((u + 2 ^ n * v) &&& (c + 2 ^ n * d)) / 2 ^ n = v &&& d := by
    rw [Nat.and_div_two_pow, Nat.add_mul_div_left _ _ hp, Nat.add_mul_div_left _ _ hp,
      Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hc, Nat.zero_add, Nat.zero_add]
  have h3 := (Nat.mod_add_div ((u + 2 ^ n * v) &&& (c + 2 ^ n * d)) (2 ^ n)).symm
  rw [h1, h2] at h3
  exact h3

theorem q7P_add (w : Nat) : ∀ (m : Nat) (f g : Nat → Nat),
    q7P w f m + q7P w g m = q7P w (fun j => f j + g j) m
  | 0, _, _ => rfl
  | m + 1, f, g => by
    rw [q7P_succ, q7P_succ, q7P_succ, ← q7P_add w m]
    rw [Nat.mul_add]
    omega

theorem q7P_mul (w c : Nat) : ∀ (m : Nat), c * q7P w (fun _ => 1) m = q7P w (fun _ => c) m
  | 0 => rfl
  | m + 1 => by
    rw [q7P_succ, q7P_succ, ← q7P_mul w c m, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]

theorem q7P_geo (w : Nat) : ∀ (m : Nat), q7P w (fun _ => 1) m * (2 ^ w - 1) + 1 = 2 ^ (w * m)
  | 0 => by rw [q7P_zero, Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.pow_zero]
  | m + 1 => by
    have ih := q7P_geo w m
    obtain ⟨e, he⟩ : ∃ e, 2 ^ w = e + 1 := ⟨2 ^ w - 1, by have := Nat.two_pow_pos w; omega⟩
    rw [he, Nat.add_sub_cancel] at ih ⊢
    rw [q7P_succ, Nat.mul_succ, Nat.pow_add, he, ← ih]
    generalize q7P w (fun _ => 1) m = X
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm e X]
    omega

theorem q7geo_eq (w m : Nat) (hw : 1 ≤ w) :
    (2 ^ (w * m) - 1) / (2 ^ w - 1) = q7P w (fun _ => 1) m := by
  have h := q7P_geo w m
  have hpos : 0 < 2 ^ w - 1 := by
    have : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
    omega
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel _ hpos]


theorem q7two_pow_two_mul (w : Nat) : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by
  rw [Nat.two_mul, Nat.pow_add]

theorem q7P_two (w : Nat) (f : Nat → Nat) (m : Nat) :
    q7P w f (2 * (m + 1)) = (f 0 + 2 ^ w * f 1) + 2 ^ (2 * w) * q7P w (fun j => f (j + 2)) (2 * m) := by
  show q7P w f (2 * m + 1 + 1) = _
  rw [q7P_succ, q7P_succ, q7two_pow_two_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem q7low_lt {w a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) : a + 2 ^ w * b < 2 ^ (2 * w) := by
  rw [q7two_pow_two_mul]
  have : 2 ^ w * b + 2 ^ w ≤ 2 ^ w * 2 ^ w := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  omega

theorem q7low_mod {w a b : Nat} (ha : a < 2 ^ w) : (a + 2 ^ w * b) &&& (2 ^ w - 1) = a := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem q7mask_lt (w : Nat) : 2 ^ w - 1 < 2 ^ (2 * w) := by
  have : 2 ^ w ≤ 2 ^ (2 * w) := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.two_pow_pos w
  omega

theorem q7swarA (w : Nat) : ∀ (m : Nat) (f : Nat → Nat), (∀ j, f j < 2 ^ w) →
    q7P w f (2 * m) &&& q7P (2 * w) (fun _ => 2 ^ w - 1) m = q7P (2 * w) (fun j => f (2 * j)) m
  | 0, _, _ => by rw [Nat.mul_zero, q7P_zero, q7P_zero, q7P_zero, Nat.zero_and]
  | m + 1, f, hf => by
    rw [q7P_two, q7P_succ, q7P_succ, q7land_split (q7low_lt (hf 0) (hf 1)) (q7mask_lt w), q7low_mod (hf 0),
      q7swarA w m (fun j => f (j + 2)) (fun j => hf _)]
    rfl

theorem q7swarB (w : Nat) : ∀ (m : Nat) (f : Nat → Nat), (∀ j, f j < 2 ^ w) →
    (q7P w f (2 * m) >>> w) &&& q7P (2 * w) (fun _ => 2 ^ w - 1) m = q7P (2 * w) (fun j => f (2 * j + 1)) m
  | 0, _, _ => by rw [Nat.mul_zero, q7P_zero, q7P_zero, q7P_zero, Nat.zero_shiftRight, Nat.zero_and]
  | m + 1, f, hf => by
    have hp := Nat.two_pow_pos w
    have hR := Nat.mod_add_div (q7P w (fun j => f (j + 2)) (2 * m)) (2 ^ w)
    have hsh : q7P w f (2 * (m + 1)) >>> w =
        (f 1 + 2 ^ w * (q7P w (fun j => f (j + 2)) (2 * m) % 2 ^ w)) +
          2 ^ (2 * w) * (q7P w (fun j => f (j + 2)) (2 * m) >>> w) := by
      show q7P w f (2 * m + 1 + 1) >>> w = _
      rw [q7P_succ, q7P_succ, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hf 0), Nat.zero_add, q7two_pow_two_mul,
        Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hR]
    rw [hsh, q7P_succ, q7P_succ,
      q7land_split (q7low_lt (hf 1) (Nat.mod_lt _ hp)) (q7mask_lt w), q7low_mod (hf 1),
      q7swarB w m (fun j => f (j + 2)) (fun j => hf _)]
    rfl


theorem q7P_one (w : Nat) (f : Nat → Nat) : q7P w f 1 = f 0 := by
  rw [q7P_succ, q7P_zero, Nat.mul_zero, Nat.add_zero]

def q7bitsAt (x a : Nat) : Nat → Nat
  | 0 => 0
  | l + 1 => q7bitsAt x a l + (x.testBit (a + l)).toNat

theorem q7bitsAt_succ (x a l : Nat) : q7bitsAt x a (l + 1) = q7bitsAt x a l + (x.testBit (a + l)).toNat := rfl

theorem q7bitsAt_add (x a l1 : Nat) : ∀ l2, q7bitsAt x a (l1 + l2) = q7bitsAt x a l1 + q7bitsAt x (a + l1) l2
  | 0 => rfl
  | l2 + 1 => by
    rw [← Nat.add_assoc, q7bitsAt_succ, q7bitsAt_add x a l1 l2, q7bitsAt_succ, Nat.add_assoc, Nat.add_assoc a]

theorem q7bitsAt_le (x a : Nat) : ∀ l, q7bitsAt x a l ≤ l
  | 0 => Nat.le_refl 0
  | l + 1 => by
    rw [q7bitsAt_succ]
    have := q7bitsAt_le x a l
    have : (x.testBit (a + l)).toNat ≤ 1 := Bool.toNat_le _
    omega

theorem q7P_bits : ∀ (m x : Nat), x < 2 ^ m → q7P 1 (fun j => q7bitsAt x j 1) m = x
  | 0, x, hx => by
    have h0 : x = 0 := by rw [Nat.pow_zero] at hx; omega
    subst h0; rfl
  | m + 1, x, hx => by
    rw [q7P_succ]
    have hfun : (fun j => q7bitsAt x (j + 1) 1) = (fun j => q7bitsAt (x / 2) j 1) := by
      funext j
      show q7bitsAt x (j + 1) 0 + (x.testBit (j + 1 + 0)).toNat =
        q7bitsAt (x / 2) j 0 + ((x / 2).testBit (j + 0)).toNat
      rw [Nat.testBit_div_two]
      rfl
    have hx2 : x / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hx; omega
    rw [hfun, q7P_bits m (x / 2) hx2]
    have h0 : q7bitsAt x 0 1 = x % 2 := by
      simp only [q7bitsAt, Nat.zero_add, Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
    rw [h0]
    have := Nat.mod_add_div x 2
    simp only [Nat.pow_one]
    omega

def q7geo (q K : Nat) : Nat := (2 ^ (q * K) - 1) / (2 ^ q - 1)
def q7M (k : Nat) : Nat := (2 ^ (2 ^ k) - 1) * q7geo (2 ^ (k + 1)) (2 ^ (20 - k))
def q7pcl (x : Nat) : Nat → Nat := fun n => Nat.rec x (fun k y => (y &&& q7M k) + ((y >>> 2 ^ k) &&& q7M k)) n
def q7pc (x : Nat) : Nat := q7pcl x 21

theorem q7M_eq (k : Nat) : q7M k = q7P (2 * 2 ^ k) (fun _ => 2 ^ (2 ^ k) - 1) (2 ^ (20 - k)) := by
  have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
  have h1 : 1 ≤ 2 ^ (k + 1) := Nat.two_pow_pos _
  unfold q7M q7geo
  rw [q7geo_eq _ _ h1, h2, q7P_mul]

theorem q7pcl_succ (x k : Nat) :
    q7pcl x (k + 1) = (q7pcl x k &&& q7M k) + ((q7pcl x k >>> 2 ^ k) &&& q7M k) := rfl

theorem q7pcl_spec (x : Nat) (hx : x < 2 ^ (2 ^ 21)) : ∀ k, k ≤ 21 →
    q7pcl x k = q7P (2 ^ k) (fun j => q7bitsAt x (2 ^ k * j) (2 ^ k)) (2 ^ (21 - k))
  | 0, _ => by
    show x = _
    simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero]
    exact (q7P_bits _ x hx).symm
  | k + 1, hk => by
    rw [q7pcl_succ, q7pcl_spec x hx k (by omega), q7M_eq]
    have h21 : 2 ^ (21 - k) = 2 * 2 ^ (20 - k) := by
      rw [show 21 - k = (20 - k) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have hf : ∀ j, q7bitsAt x (2 ^ k * j) (2 ^ k) < 2 ^ (2 ^ k) :=
      fun j => Nat.lt_of_le_of_lt (q7bitsAt_le _ _ _) Nat.lt_two_pow_self
    rw [h21, q7swarA _ _ _ hf, q7swarB _ _ _ hf, q7P_add,
      show 21 - (k + 1) = 20 - k by omega, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [Nat.pow_succ, Nat.mul_comm]]
    congr 1
    funext j
    have e1 : 2 ^ k * (2 * j) = 2 * 2 ^ k * j := by rw [Nat.mul_left_comm, Nat.mul_assoc]
    have e2 : 2 ^ k * (2 * j + 1) = 2 * 2 ^ k * j + 2 ^ k := by rw [Nat.mul_add, Nat.mul_one, e1]
    rw [e1, e2, ← q7bitsAt_add, ← Nat.two_mul]

theorem q7pc_spec (x : Nat) (hx : x < 2 ^ (2 ^ 21)) : q7pc x = q7bitsAt x 0 (2 ^ 21) := by
  unfold q7pc
  rw [q7pcl_spec x hx 21 (Nat.le_refl _), Nat.sub_self, Nat.pow_zero, q7P_one, Nat.mul_zero]


theorem q7bitsAt_high (x n : Nat) (hx : x < 2 ^ n) : ∀ t, q7bitsAt x n t = 0
  | 0 => rfl
  | t + 1 => by
    rw [q7bitsAt_succ, q7bitsAt_high x n hx t,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (Nat.le_add_right n t)))]
    rfl

theorem q7bitsAt_seg (q7S a l : Nat) : ∀ l', l' ≤ l → q7bitsAt ((q7S >>> a) % 2 ^ l) 0 l' = q7bitsAt q7S a l'
  | 0, _ => rfl
  | l' + 1, h => by
    rw [q7bitsAt_succ, q7bitsAt_succ, q7bitsAt_seg q7S a l l' (by omega), Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.zero_add]
    have : decide (l' < l) = true := decide_eq_true (by omega)
    rw [this, Bool.true_and]

theorem q7seg_spec (q7S a l : Nat) (hl : l ≤ 2 ^ 21) : q7pc ((q7S >>> a) % 2 ^ l) = q7bitsAt q7S a l := by
  have hx : (q7S >>> a) % 2 ^ l < 2 ^ l := Nat.mod_lt _ (Nat.two_pow_pos l)
  have hx2 : (q7S >>> a) % 2 ^ l < 2 ^ (2 ^ 21) :=
    Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hl)
  rw [q7pc_spec _ hx2, show 2 ^ 21 = l + (2 ^ 21 - l) by omega, q7bitsAt_add, Nat.zero_add,
    q7bitsAt_high _ _ hx, Nat.add_zero, q7bitsAt_seg q7S a l l (Nat.le_refl l)]

theorem q7testBit_P1 (w : Nat) (hw : 1 ≤ w) : ∀ K i,
    (q7P w (fun _ => 1) K).testBit i = decide (i % w = 0 ∧ i < w * K)
  | 0, i => by
    rw [q7P_zero, Nat.zero_testBit, Nat.mul_zero]
    exact (decide_eq_false (fun h => Nat.not_lt_zero _ h.2)).symm
  | K + 1, i => by
    have h1 : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
    rw [q7P_succ, Nat.add_comm, Nat.testBit_two_pow_mul_add _ h1]
    by_cases hi : i < w
    · rw [if_pos hi]
      have hmod : i % w = i := Nat.mod_eq_of_lt hi
      cases i with
      | zero =>
        rw [Nat.testBit_one_zero]
        exact (decide_eq_true ⟨Nat.zero_mod w, Nat.mul_pos (by omega) (Nat.succ_pos K)⟩).symm
      | succ i =>
        have : (1 : Nat).testBit (i + 1) = false := by
          rw [Nat.testBit_succ, show (1 : Nat) / 2 = 0 from rfl, Nat.zero_testBit]
        rw [this, hmod]
        exact (decide_eq_false (fun h => Nat.succ_ne_zero i h.1)).symm
    · rw [if_neg hi, q7testBit_P1 w hw K (i - w)]
      have hm : i % w = (i - w) % w := Nat.mod_eq_sub_mod (by omega)
      rw [← hm, Nat.mul_succ]
      apply decide_eq_decide.mpr
      constructor
      · intro ⟨a, b⟩; exact ⟨a, by omega⟩
      · intro ⟨a, b⟩; exact ⟨a, by omega⟩

def q7NN : Nat := 1299710
def q7mask (q : Nat) : Nat := q7geo q (q7NN / q + 1) ^^^ 2 ^ q
def q7Cst : Nat → Nat := fun n =>
  Nat.rec (2 ||| q7mask 2 ||| q7mask 3) (fun k c => c ||| q7mask (6 * k + 5) ||| q7mask (6 * k + 7)) n
def q7S : Nat := (2 ^ q7NN - 1) ^^^ (q7Cst 190 &&& (2 ^ q7NN - 1))

theorem q7mask_spec (q i : Nat) (hq : 1 ≤ q) (hi : i < q7NN) :
    (q7mask q).testBit i = true ↔ (i % q = 0 ∧ i ≠ q) := by
  unfold q7mask q7geo
  rw [q7geo_eq _ _ hq, Nat.testBit_xor, q7testBit_P1 q hq, Nat.testBit_two_pow]
  have hlt : i < q * (q7NN / q + 1) := by
    have := Nat.lt_mul_div_succ q7NN (show 0 < q by omega)
    omega
  by_cases h2 : q = i
  · subst h2
    have e1 : decide (q % q = 0 ∧ q < q * (q7NN / q + 1)) = true := decide_eq_true ⟨Nat.mod_self q, hlt⟩
    have e2 : decide (q = q) = true := decide_eq_true rfl
    rw [e1, e2]
    exact ⟨fun h => absurd h (by decide), fun h => absurd rfl h.2⟩
  · have e2 : decide (q = i) = false := decide_eq_false h2
    rw [e2, Bool.xor_false]
    by_cases h1 : i % q = 0
    · rw [decide_eq_true ⟨h1, hlt⟩]
      exact ⟨fun _ => ⟨h1, fun h => h2 h.symm⟩, fun _ => rfl⟩
    · rw [decide_eq_false (fun h => h1 h.1)]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 h1⟩


def q7mk (q i : Nat) : Prop := i % q = 0 ∧ i ≠ q

theorem q7Cst_spec (i : Nat) (hi : i < q7NN) : ∀ n, (q7Cst n).testBit i = true ↔
    (1 = i ∨ q7mk 2 i ∨ q7mk 3 i ∨ ∃ k, k < n ∧ (q7mk (6 * k + 5) i ∨ q7mk (6 * k + 7) i))
  | 0 => by
    have : (2 : Nat).testBit i = decide (1 = i) := Nat.testBit_two_pow (n := 1)
    show (2 ||| q7mask 2 ||| q7mask 3).testBit i = true ↔ _
    simp (disch := omega) [this, q7mask_spec, q7mk, or_assoc]
  | n + 1 => by
    show (q7Cst n ||| q7mask (6 * n + 5) ||| q7mask (6 * n + 7)).testBit i = true ↔ _
    simp (disch := omega) only [Nat.testBit_or, Bool.or_eq_true, q7Cst_spec i hi n, q7mask_spec,
      q7mk, Nat.exists_lt_succ_right, or_assoc]

theorem q7S_spec (i : Nat) (hi : i < q7NN) : q7S.testBit i = true ↔ i.Prime := by
  rw [show q7S.testBit i = !(q7Cst 190).testBit i by simp [q7S, hi], Bool.not_eq_true',
    ← Bool.not_eq_true, q7Cst_spec i hi 190]
  constructor
  · intro h
    by_contra hp
    apply h
    have h1 : 1 ≠ i := fun e => h (.inl e)
    have h0 : i ≠ 0 := fun e => h (.inr (.inl ⟨by omega, by omega⟩))
    obtain ⟨s, h2, hd, hl, hs⟩ : ∃ s, 2 ≤ s ∧ s ∣ i ∧ s < i ∧ s ^ 2 ≤ i :=
      ⟨_, (Nat.minFac_prime h1.symm).two_le, Nat.minFac_dvd i,
        (Nat.not_prime_iff_minFac_lt (by omega)).1 hp, Nat.minFac_sq_le_self (by omega) hp⟩
    have : s < 1141 := by nlinarith [show i < 1299710 from hi]
    by_cases h2' : 2 ∣ s
    · exact .inr (.inl ⟨Nat.mod_eq_zero_of_dvd (h2'.trans hd), by omega⟩)
    by_cases h3 : 3 ∣ s
    · exact .inr (.inr (.inl ⟨Nat.mod_eq_zero_of_dvd (h3.trans hd), by omega⟩))
    obtain ⟨k, rfl | rfl⟩ : ∃ k, s = 6 * k + 5 ∨ s = 6 * k + 7 := by
      rcases (by omega : s % 6 = 5 ∨ s % 6 = 1) with h | h
      exacts [⟨s / 6, by omega⟩, ⟨s / 6 - 1, by omega⟩]
    · exact .inr (.inr (.inr ⟨k, by omega, .inl ⟨Nat.mod_eq_zero_of_dvd hd, by omega⟩⟩))
    · exact .inr (.inr (.inr ⟨k, by omega, .inr ⟨Nat.mod_eq_zero_of_dvd hd, by omega⟩⟩))
  · intro hp h
    rcases h with rfl | h | h | ⟨k, -, h | h⟩
    · exact Nat.not_prime_one hp
    all_goals exact (hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero h.1)).elim (by omega) h.2.symm


def q7np5 (c : Nat) : Bool := c % 10 != c / 10000 % 10 || c / 10 % 10 != c / 1000 % 10
def q7cand (i : Nat) : Nat := 1000001 + 100010 * (i / 100) + 10100 * (i / 10 % 10) + 1000 * (i % 10)
def q7okp (p c : Nat) : Bool := Nat.blt 1299709 p || !(q7S.testBit p) || q7np5 c
def q7run : Nat → Nat → Nat → Nat → Bool := fun n =>
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ _ => true)
    (fun _ r i a c => (fun b c' => (Nat.ble a b && Nat.ble (b - a) (2 ^ 21) && q7okp (q7cand i) c') && r (i + 1) b c')
      (q7cand i + 1) (c + q7pc ((q7S >>> a) % 2 ^ (q7cand i + 1 - a)))) n


theorem q7run_succ (n i a c : Nat) : q7run (n + 1) i a c =
    ((Nat.ble a (q7cand i + 1) && Nat.ble (q7cand i + 1 - a) (2 ^ 21) &&
      q7okp (q7cand i) (c + q7pc ((q7S >>> a) % 2 ^ (q7cand i + 1 - a)))) &&
      q7run n (i + 1) (q7cand i + 1) (c + q7pc ((q7S >>> a) % 2 ^ (q7cand i + 1 - a)))) := rfl

theorem q7run_spec : ∀ n i a, q7run n i a (q7bitsAt q7S 0 a) = true →
    ∀ j, i ≤ j → j < i + n → q7okp (q7cand j) (q7bitsAt q7S 0 (q7cand j + 1)) = true
  | 0, _, _, _, _, h1, h2 => absurd h2 (by omega)
  | n + 1, i, a, h, j, h1, h2 => by
    rw [q7run_succ] at h
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨⟨hab, hl⟩, hok⟩, hr⟩ := h
    have hc : q7bitsAt q7S 0 a + q7pc ((q7S >>> a) % 2 ^ (q7cand i + 1 - a)) = q7bitsAt q7S 0 (q7cand i + 1) := by
      rw [q7seg_spec _ _ _ hl]
      have := q7bitsAt_add q7S 0 a (q7cand i + 1 - a)
      rw [Nat.zero_add, Nat.add_sub_cancel' hab] at this
      exact this.symm
    rw [hc] at hok hr
    by_cases hj : j = i
    · subst hj; exact hok
    · exact q7run_spec n (i + 1) (q7cand i + 1) hr j (by omega) (by omega)

theorem q7chk_ok : (q7run 300 0 0 0 && q7pc ((q7S >>> 0) % 2 ^ 1299710) == 100000) = true := by
  decide +kernel

theorem q7cand_eq : ∀ b < 3, ∀ c < 10, ∀ d < 10,
    q7cand (100 * b + 10 * c + d) = 1000001 + 100010 * b + 10100 * c + 1000 * d := by
  decide +kernel

theorem q7np5_pal : ∀ a < 10, ∀ b < 10, ∀ c < 10,
    q7np5 (a + 10 * (b + 10 * (c + 10 * (b + 10 * a)))) = false := by
  decide +kernel

theorem q7count_eq (inst : DecidablePred Nat.Prime) : ∀ n, n ≤ q7NN → Nat.count Nat.Prime n = q7bitsAt q7S 0 n
  | 0, _ => by rw [Nat.count_zero]; rfl
  | n + 1, h => by
    rw [Nat.count_succ, q7count_eq inst n (by omega), q7bitsAt_succ, Nat.zero_add]
    cases e : q7S.testBit n <;> simp [← q7S_spec n (by omega), e]

theorem q7pc_eq (p : ℕ) (hp : p < q7NN) : Nat.primeCounting p = q7bitsAt q7S 0 (p + 1) :=
  q7count_eq _ (p + 1) hp

theorem q7list7 {α : Type} : ∀ (L : List α), L.length = 7 → ∃ a b c d e f g, L = [a, b, c, d, e, f, g]
  | [a, b, c, d, e, f, g], _ => ⟨a, b, c, d, e, f, g, rfl⟩

theorem q7list5 {α : Type} : ∀ (L : List α), L.length = 5 → ∃ a b c d e, L = [a, b, c, d, e]
  | [a, b, c, d, e], _ => ⟨a, b, c, d, e, rfl⟩

end A2385H1A

open A2385H1A in
theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1.H1 := by
  rintro p - ⟨hprime, hpal⟩ ⟨-, hqpal⟩ hlen hqlen
  have h := q7chk_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hNN : q7NN = 1299710 := rfl
  have h6 : 1000000 ≤ p := (Nat.lt_digits_length_iff (b := 10) (k := 6) (by norm_num) p).1 (by omega)
  obtain ⟨a, b, c, d, e, f, g, hL⟩ := q7list7 _ hlen
  obtain ⟨a', b', c', d', e', hL'⟩ := q7list5 _ hqlen
  have hr := hpal.reverse_eq
  have hr' := hqpal.reverse_eq
  have hv := Nat.ofDigits_digits 10 p
  have hv' := Nat.ofDigits_digits 10 p.primeCounting
  have hl : ∀ x ∈ Nat.digits 10 p, x < 10 := fun x => Nat.digits_lt_base (by decide)
  have hl' : ∀ x ∈ Nat.digits 10 p.primeCounting, x < 10 := fun x => Nat.digits_lt_base (by decide)
  simp [hL, hL', Nat.ofDigits] at hr hr' hv hv' hl hl'
  have hp : p ≤ 1299709 := by
    by_contra hc
    have hm := Nat.monotone_primeCounting (by omega : 1299709 ≤ p)
    rw [q7pc_eq 1299709 (by omega), ← q7seg_spec q7S 0 1299710 (by decide), h.2] at hm
    omega
  have := q7run_spec 300 0 0 h.1 (100 * b + 10 * c + d) (by omega) (by omega)
  rw [q7cand_eq b (by omega) c (by omega) d (by omega),
    show 1000001 + 100010 * b + 10100 * c + 1000 * d = p by omega, ← q7pc_eq p (by omega), q7okp,
    (q7S_spec p (by omega)).2 hprime,
    show p.primeCounting = a' + 10 * (b' + 10 * (c' + 10 * (b' + 10 * a'))) by omega,
    q7np5_pal a' (by omega) b' (by omega) c' (by omega)] at this
  simp at this
  omega
