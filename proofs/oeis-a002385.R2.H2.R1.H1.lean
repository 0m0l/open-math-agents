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
    (i = 1 ∨ q7mk 2 i ∨ q7mk 3 i ∨ ∃ k, k < n ∧ (q7mk (6 * k + 5) i ∨ q7mk (6 * k + 7) i))
  | 0 => by
    show (2 ||| q7mask 2 ||| q7mask 3).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
      q7mask_spec 2 i (by decide) hi, q7mask_spec 3 i (by decide) hi]
    have h2 : (2 : Nat).testBit i = true ↔ i = 1 := by
      rw [show (2 : Nat) = 2 ^ 1 from rfl, Nat.testBit_two_pow, decide_eq_true_iff]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [h2]
    unfold q7mk
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rintro (h | h | h | ⟨k, hk, _⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
      · exact absurd hk (Nat.not_lt_zero k)
  | n + 1 => by
    show (q7Cst n ||| q7mask (6 * n + 5) ||| q7mask (6 * n + 7)).testBit i = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, q7Cst_spec i hi n,
      q7mask_spec _ i (by omega) hi, q7mask_spec _ i (by omega) hi]
    unfold q7mk
    constructor
    · rintro ((h | h) | h)
      · rcases h with h | h | h | ⟨k, hk, hk2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨k, by omega, hk2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨n, by omega, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨n, by omega, Or.inr h⟩))
    · rintro (h | h | h | ⟨k, hk, hk2⟩)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl h))))
      · by_cases hkn : k = n
        · subst hkn
          rcases hk2 with h | h
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨k, by omega, hk2⟩))))

theorem q7mk_of_dvd {q s i : Nat} (hqs : q ∣ s) (hsi : s ∣ i) (hq : q < i) : q7mk q i :=
  ⟨Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hqs hsi), by omega⟩

theorem q7S_spec (i : Nat) (hi : i < q7NN) :
    q7S.testBit i = true ↔ (2 ≤ i ∧ ∀ m, m ∣ i → m = 1 ∨ m = i) := by
  have hb : q7S.testBit i = !((q7Cst 190).testBit i) := by
    unfold q7S
    rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    have : decide (i < q7NN) = true := decide_eq_true hi
    rw [this, Bool.and_true, Bool.true_xor]
  rw [hb, Bool.not_eq_true', ← Bool.not_eq_true, q7Cst_spec i hi 190]
  constructor
  · intro h
    have h0 : i ≠ 0 := by
      intro h0; subst h0; exact h (Or.inr (Or.inl ⟨rfl, by decide⟩))
    have h1 : i ≠ 1 := fun h1 => h (Or.inl h1)
    refine ⟨by omega, fun m hm => ?_⟩
    by_cases hm1 : m = 1
    · exact Or.inl hm1
    by_cases hmi : m = i
    · exact Or.inr hmi
    exfalso
    have hm0 : m ≠ 0 := by rintro rfl; exact h0 (Nat.eq_zero_of_zero_dvd hm)
    have hmle : m ≤ i := Nat.le_of_dvd (by omega) hm
    obtain ⟨e, he⟩ := hm
    have he0 : e ≠ 0 := by rintro rfl; rw [Nat.mul_zero] at he; exact h0 he
    have he1 : e ≠ 1 := by rintro rfl; rw [Nat.mul_one] at he; exact hmi he.symm
    -- a small divisor s
    obtain ⟨s, hs2, hs1140, hsi, hslt⟩ : ∃ s, 2 ≤ s ∧ s ≤ 1140 ∧ s ∣ i ∧ s < i := by
      by_cases hm1140 : m ≤ 1140
      · exact ⟨m, by omega, hm1140, ⟨e, he⟩, by omega⟩
      · refine ⟨e, by omega, ?_, ⟨m, by rw [he, Nat.mul_comm]⟩, ?_⟩
        · refine Nat.le_of_not_gt fun hce => ?_
          have : 1141 * 1141 ≤ m * e := Nat.mul_le_mul (by omega) (by omega)
          have : i < 1301881 := Nat.lt_trans hi (by decide)
          omega
        · have : 2 * e ≤ m * e := Nat.mul_le_mul_right _ (by omega)
          omega
    apply h
    by_cases h2 : s % 2 = 0
    · exact Or.inr (Or.inl (q7mk_of_dvd (Nat.dvd_of_mod_eq_zero h2) hsi (by omega)))
    by_cases h3 : s % 3 = 0
    · exact Or.inr (Or.inr (Or.inl (q7mk_of_dvd (Nat.dvd_of_mod_eq_zero h3) hsi (by omega))))
    refine Or.inr (Or.inr (Or.inr ?_))
    have hmk : q7mk s i := q7mk_of_dvd (Nat.dvd_refl s) hsi hslt
    by_cases h5 : s % 6 = 5
    · exact ⟨(s - 5) / 6, by omega, Or.inl (by rw [show 6 * ((s - 5) / 6) + 5 = s by omega]; exact hmk)⟩
    · have h1 : s % 6 = 1 := by omega
      exact ⟨(s - 7) / 6, by omega, Or.inr (by rw [show 6 * ((s - 7) / 6) + 7 = s by omega]; exact hmk)⟩
  · rintro ⟨h2, hp⟩ h
    have hq : ∀ q, 2 ≤ q → ¬ q7mk q i := by
      rintro q hq ⟨hmod, hne⟩
      rcases hp q (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · exact hne h.symm
    rcases h with h | h | h | ⟨k, _, h | h⟩
    · omega
    · exact hq 2 (by decide) h
    · exact hq 3 (by decide) h
    · exact hq _ (by omega) h
    · exact hq _ (by omega) h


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

theorem q7top_spec : q7bitsAt q7S 0 1299710 = 100000 := by
  have h := q7chk_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [← q7seg_spec q7S 0 1299710 (by decide)]
  exact h.2

theorem q7np5_pal : ∀ e0, e0 < 10 → ∀ e1, e1 < 10 → ∀ e2, e2 < 10 →
    q7np5 (e0 + 10 * e1 + 100 * e2 + 1000 * e1 + 10000 * e0) = false := by
  first
    | decide +kernel
    | decide

theorem q7np5_spec (c : Nat) (h : q7np5 c = true) (e0 e1 e2 : Nat) (h0 : e0 < 10) (h1 : e1 < 10)
    (h2 : e2 < 10) : c ≠ e0 + 10 * e1 + 100 * e2 + 1000 * e1 + 10000 * e0 := by
  intro hc
  subst hc
  rw [q7np5_pal e0 h0 e1 h1 e2 h2] at h
  exact Bool.false_ne_true h

theorem q7cand_spec (x1 x2 x3 : Nat) (hx2 : x2 < 10) (hx3 : x3 < 10)
    (hp2 : 1000001 + 100010 * x1 + 10100 * x2 + 1000 * x3 ≤ 1299709)
    (hpr : q7S.testBit (1000001 + 100010 * x1 + 10100 * x2 + 1000 * x3) = true) :
    q7np5 (q7bitsAt q7S 0 (1000001 + 100010 * x1 + 10100 * x2 + 1000 * x3 + 1)) = true := by
  have h := q7chk_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hr := h.1
  have hb : q7bitsAt q7S 0 0 = 0 := rfl
  rw [← hb] at hr
  obtain ⟨i, hi_def⟩ : ∃ i, i = 100 * x1 + 10 * x2 + x3 := ⟨_, rfl⟩
  have hi : i < 300 := by omega
  have hci : q7cand i = 1000001 + 100010 * x1 + 10100 * x2 + 1000 * x3 := by
    unfold q7cand
    have e1 : i / 100 = x1 := by omega
    have e2 : i / 10 % 10 = x2 := by omega
    have e3 : i % 10 = x3 := by omega
    rw [e1, e2, e3]
  have := q7run_spec 300 0 0 hr i (Nat.zero_le _) (by omega)
  rw [hci] at this
  unfold q7okp at this
  simp only [Bool.or_eq_true] at this
  rcases this with (h1 | h1) | h1
  · rw [Nat.blt_eq] at h1; omega
  · rw [hpr] at h1; exact absurd h1 (by decide)
  · exact h1

end A2385H1A

namespace A2385H1B

open A2385H1A

theorem q7count_eq (inst : DecidablePred Nat.Prime) : ∀ n, n ≤ q7NN → Nat.count Nat.Prime n = q7bitsAt q7S 0 n
  | 0, _ => by rw [Nat.count_zero]; rfl
  | n + 1, h => by
    rw [Nat.count_succ, q7count_eq inst n (by omega), q7bitsAt_succ, Nat.zero_add]
    have hn : n < q7NN := by omega
    by_cases hp : Nat.Prime n
    · have h1 : q7S.testBit n = true := (q7S_spec n hn).2 (Nat.prime_def.1 hp)
      rw [if_pos hp, h1]
      rfl
    · have h1 : q7S.testBit n = false := by
        cases h' : q7S.testBit n
        · rfl
        · exact absurd (Nat.prime_def.2 ((q7S_spec n hn).1 h')) hp
      rw [if_neg hp, h1]
      rfl

theorem q7pc_eq (p : ℕ) (hp : p < q7NN) : Nat.primeCounting p = q7bitsAt q7S 0 (p + 1) := by
  first
    | exact q7count_eq _ (p + 1) hp
    | (rw [Nat.primeCounting, Nat.primeCounting']; exact q7count_eq _ (p + 1) hp)

theorem q7list7 {α : Type} : ∀ (L : List α), L.length = 7 → ∃ a b c d e f g, L = [a, b, c, d, e, f, g]
  | [a, b, c, d, e, f, g], _ => ⟨a, b, c, d, e, f, g, rfl⟩

theorem q7list5 {α : Type} : ∀ (L : List α), L.length = 5 → ∃ a b c d e, L = [a, b, c, d, e]
  | [a, b, c, d, e], _ => ⟨a, b, c, d, e, rfl⟩

theorem q7pal7 (p : ℕ) (hlen : (Nat.digits 10 p).length = 7) (hpal : (Nat.digits 10 p).Palindrome) :
    ∃ a b c d, a < 10 ∧ b < 10 ∧ c < 10 ∧ d < 10 ∧
      p = a + 10 * b + 100 * c + 1000 * d + 10000 * c + 100000 * b + 1000000 * a := by
  obtain ⟨a, b, c, d, e, f, g, hL⟩ := q7list7 _ hlen
  have hr := hpal.reverse_eq
  rw [hL] at hr
  have hr' : [g, f, e, d, c, b, a] = [a, b, c, d, e, f, g] := hr
  simp only [List.cons.injEq] at hr'
  have hv := Nat.ofDigits_digits 10 p
  rw [hL] at hv
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at hv
  try simp only [Nat.cast_id] at hv
  have hlt : ∀ x, x ∈ Nat.digits 10 p → x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  rw [hL] at hlt
  have ha := hlt a (.head _)
  have hb := hlt b (.tail _ (.head _))
  have hc := hlt c (.tail _ (.tail _ (.head _)))
  have hd := hlt d (.tail _ (.tail _ (.tail _ (.head _))))
  refine ⟨a, b, c, d, ha, hb, hc, hd, ?_⟩
  omega

theorem q7pal5 (q : ℕ) (hlen : (Nat.digits 10 q).length = 5) (hpal : (Nat.digits 10 q).Palindrome) :
    ∃ a b c, a < 10 ∧ b < 10 ∧ c < 10 ∧
      q = a + 10 * b + 100 * c + 1000 * b + 10000 * a := by
  obtain ⟨a, b, c, d, e, hL⟩ := q7list5 _ hlen
  have hr := hpal.reverse_eq
  rw [hL] at hr
  have hr' : [e, d, c, b, a] = [a, b, c, d, e] := hr
  simp only [List.cons.injEq] at hr'
  have hv := Nat.ofDigits_digits 10 q
  rw [hL] at hv
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil] at hv
  try simp only [Nat.cast_id] at hv
  have hlt : ∀ x, x ∈ Nat.digits 10 q → x < 10 := fun x hx => Nat.digits_lt_base (by decide) hx
  rw [hL] at hlt
  have ha := hlt a (.head _)
  have hb := hlt b (.tail _ (.head _))
  have hc := hlt c (.tail _ (.tail _ (.head _)))
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  omega

theorem q7h1_core (p : ℕ) (hprime : Nat.Prime p) (hpal : (Nat.digits 10 p).Palindrome)
    (hqpal : (Nat.digits 10 (Nat.primeCounting p)).Palindrome)
    (hlen : (Nat.digits 10 p).length = 7) (hqlen : (Nat.digits 10 (Nat.primeCounting p)).length = 5) :
    False := by
  have hq5 : Nat.primeCounting p < 10 ^ 5 := by
    have := Nat.lt_base_pow_length_digits (b := 10) (m := Nat.primeCounting p) (by decide)
    rw [hqlen] at this
    exact this
  have hq5' : Nat.primeCounting p < 100000 := hq5
  have hp6 : 10 ^ 7 ≤ 10 * p := by
    have := Nat.base_pow_length_digits_le 10 p (by decide) (by
      intro h0; rw [h0] at hprime; exact absurd (Nat.prime_def.1 hprime).1 (by decide))
    rw [hlen] at this
    exact this
  have hp6' : 10000000 ≤ 10 * p := hp6
  have hNN : q7NN = 1299710 := rfl
  have hple : p ≤ 1299709 := by
    refine Nat.le_of_not_gt fun hgt => ?_
    have hm := Nat.monotone_primeCounting (show 1299709 ≤ p by omega)
    rw [q7pc_eq 1299709 (by rw [hNN]; decide), q7top_spec] at hm
    omega
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hp⟩ := q7pal7 p hlen hpal
  have ha1 : a = 1 := by omega
  subst ha1
  have hb2 : b < 3 := by omega
  have hS : q7S.testBit (1000001 + 100010 * b + 10100 * c + 1000 * d) = true := by
    rw [show 1000001 + 100010 * b + 10100 * c + 1000 * d = p by omega]
    exact (q7S_spec p (by rw [hNN]; omega)).2 (Nat.prime_def.1 hprime)
  have hn := q7cand_spec b c d hc hd (by omega) hS
  rw [show 1000001 + 100010 * b + 10100 * c + 1000 * d = p by omega, ← q7pc_eq p (by rw [hNN]; omega)] at hn
  obtain ⟨e0, e1, e2, h0, h1, h2, hq⟩ := q7pal5 _ hqlen hqpal
  exact q7np5_spec _ hn e0 e1 e2 h0 h1 h2 hq

end A2385H1B

theorem OMA.solution : OMA.R_oeis_a002385_R2_H2_R1.H1 := by
  intro p _ hp hq hlen hqlen
  exact A2385H1B.q7h1_core p hp.1 hp.2 hq.2 hlen hqlen
