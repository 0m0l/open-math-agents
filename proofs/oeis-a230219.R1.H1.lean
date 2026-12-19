import OMAReductions.R_oeis_a230219_R1

-- Kernel prime-sieve toolkit (namespace KT) copied from proofs/OeisA130911.conjecture.R1.H1.lean, lines 24-433.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2eb954c80231d4ee48cd75196ea6c7e1e14c469a/proofs/OeisA130911.conjecture.R1.H1.lean#L24-L433 (via LTS Wiki)
namespace KT

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

/- ## Fast verified popcount: about `3 * w` big-`Nat` operations for any size.
For each residue `r < w`, `(x >>> r) &&& R` keeps one bit per `w`-bit field (`R` has a 1 at the
bottom of each field), and a number whose base-`2 ^ w` digits are 0/1 is congruent to its digit
sum modulo `2 ^ w - 1`. So one `%` counts the set bits at positions `≡ r mod w`. -/

end KT

/-! Segmented version of the KT sieve: each segment `[a, a + S)` is sieved with small
numbers (`S` bits), so that every segment is a separate kernel check. -/
namespace SegPi

open KT

def first (a p : ℕ) : ℕ := max (p * p) ((a + p - 1) / p * p)

theorem first_spec (a p : ℕ) (hp : 0 < p) :
    p ∣ first a p ∧ a ≤ first a p ∧ p * p ≤ first a p ∧
      ∀ m, p ∣ m → a ≤ m → p * p ≤ m → first a p ≤ m := by
  have hd := Nat.div_add_mod (a + p - 1) p
  have hr := Nat.mod_lt (a + p - 1) hp
  set c := (a + p - 1) / p
  set r := (a + p - 1) % p
  have hcp : c * p = p * c := Nat.mul_comm _ _
  refine ⟨?_, ?_, le_max_left _ _, ?_⟩
  · rcases le_total (p * p) (c * p) with h | h
    · rw [first, max_eq_right h]; exact Dvd.intro_left _ rfl
    · rw [first, max_eq_left h]; exact Dvd.intro _ rfl
  · have : a ≤ c * p := by rw [hcp]; omega
    exact le_trans this (le_max_right (p * p) (c * p))
  · intro m hm ham hpm
    obtain ⟨k, rfl⟩ := hm
    apply max_le hpm
    have : c ≤ k := by
      by_contra hck
      push_neg at hck
      have : p * (k + 1) ≤ p * c := Nat.mul_le_mul_left p hck
      rw [Nat.mul_succ] at this
      omega
    rw [hcp]; exact Nat.mul_le_mul_left p this

def smask (a S p : ℕ) : ℕ := if S ≤ first a p - a then 0 else dbl p (pj S p) <<< (first a p - a)

theorem smask_testBit (a S p i : ℕ) (hp : 0 < p) (hS : S ≤ p * 2 ^ pj S p) (hi : i < S) :
    (smask a S p).testBit i = decide (p ∣ a + i ∧ p * p ≤ a + i) := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := first_spec a p hp
  unfold smask
  split_ifs with hbig
  · rw [Nat.zero_testBit]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega
  rw [Nat.testBit_shiftLeft, dbl_testBit p hp]
  by_cases hs : first a p - a ≤ i
  · have e : a + i = first a p + (i - (first a p - a)) := by omega
    have hiff : p ∣ a + i ↔ p ∣ i - (first a p - a) := by
      rw [e]; exact (Nat.dvd_add_right hf1)
    simp only [ge_iff_le, hs, decide_true, Bool.true_and]
    rw [decide_eq_decide]
    constructor
    · rintro ⟨h1, -⟩; exact ⟨hiff.2 h1, by omega⟩
    · rintro ⟨h1, -⟩; exact ⟨hiff.1 h1, by omega⟩
  · have hs' : ¬ (i ≥ first a p - a) := by omega
    simp only [hs', decide_false, Bool.false_and]
    symm; rw [decide_eq_false_iff_not]
    rintro ⟨h1, h2⟩
    have := hf4 (a + i) h1 (by omega) h2
    omega

def cmS (a S : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => smask a S p ||| cmS a S L

def segOK (S : ℕ) (L : List ℕ) : Bool :=
  L.all (fun p => decide (2 ≤ p) && decide (S ≤ p * 2 ^ pj S p))

theorem cmS_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S) :
    (cmS a S L).testBit i = decide (∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  induction L with
  | nil => simp [cmS]
  | cons p L ih =>
    simp only [segOK, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨h2, hS⟩, hL⟩ := hL
    rw [cmS, Nat.testBit_or, smask_testBit a S p i (by omega) hS hi, ih hL]
    simp only [List.mem_cons, exists_eq_or_imp, Bool.decide_or]

def low (a : ℕ) : ℕ := if a = 0 then 2 ^ 2 - 1 else 0

def segBits (a S : ℕ) (L : List ℕ) : ℕ := (2 ^ S - 1) ^^^ ((cmS a S L ||| low a) &&& (2 ^ S - 1))

theorem segBits_testBit (a S i : ℕ) (L : List ℕ) (hL : segOK S L = true) (hi : i < S)
    (ha : a = 0 ∨ 2 ≤ a) :
    (segBits a S L).testBit i = decide (2 ≤ a + i ∧ ¬ ∃ p ∈ L, p ∣ a + i ∧ p * p ≤ a + i) := by
  rw [segBits, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    cmS_testBit a S i L hL hi]
  have hlow : (low a).testBit i = decide (a = 0 ∧ i < 2) := by
    unfold low
    split_ifs with h
    · rw [Nat.testBit_two_pow_sub_one]; simp [h]
    · simp [h]
  rw [hlow]
  have h2 : (2 ≤ a + i) ↔ ¬ (a = 0 ∧ i < 2) := by omega
  simp only [hi, decide_true, Bool.and_true, Bool.true_xor]
  have key : ∀ (X Y : Prop) [Decidable X] [Decidable Y], (2 ≤ a + i ↔ ¬Y) →
      (!(decide X || decide Y)) = decide (2 ≤ a + i ∧ ¬X) := by
    intro X Y _ _ h
    by_cases hX : X <;> by_cases hY : Y <;> simp [hX, hY, h]
  exact key _ _ h2

theorem prime_iff (L : List ℕ) (B n : ℕ) (hL2 : ∀ p ∈ L, 2 ≤ p)
    (hLc : ∀ p, p.Prime → p ≤ B → p ∈ L) (hn : n < (B + 1) ^ 2) :
    n.Prime ↔ (2 ≤ n ∧ ¬ ∃ p ∈ L, p ∣ n ∧ p * p ≤ n) := by
  constructor
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro ⟨p, hpL, hpd, hpp⟩
    have := hL2 p hpL
    rcases hp.eq_one_or_self_of_dvd p hpd with h | h
    · omega
    · subst h; nlinarith
  · rintro ⟨h2, hno⟩
    by_contra hnp
    have hq := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < n by omega) hnp
    have hqB : n.minFac ≤ B := by
      by_contra h
      push_neg at h
      have : (B + 1) ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h 2
      omega
    exact hno ⟨n.minFac, hLc _ hq hqB, Nat.minFac_dvd n, by nlinarith⟩

/-- The list `L` is complete for the primes up to `B`, certified by one small segment. -/
def listOK (S0 B : ℕ) (L : List ℕ) : Bool :=
  segOK S0 L && decide (B < S0) &&
    ((List.range (B + 1)).filter (fun d => (segBits 0 S0 L).testBit d) == L)

theorem listOK_spec (S0 B : ℕ) (L : List ℕ) (h : listOK S0 B L = true) :
    (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L := by
  simp only [listOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hok, hB⟩, heq⟩ := h
  have hL2 : ∀ p ∈ L, 2 ≤ p := by
    intro p hp
    simp only [segOK, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact (hok p hp).1
  refine ⟨hL2, fun p hp hpB => ?_⟩
  rw [← heq, List.mem_filter, List.mem_range]
  refine ⟨by omega, ?_⟩
  rw [segBits_testBit 0 S0 p L hok (by omega) (Or.inl rfl)]
  simp only [zero_add, decide_eq_true_eq]
  refine ⟨hp.two_le, ?_⟩
  rintro ⟨q, hqL, hqd, hqq⟩
  have := hL2 q hqL
  rcases hp.eq_one_or_self_of_dvd q hqd with h | h
  · omega
  · subst h; nlinarith [hp.two_le]

end SegPi


namespace GB

open SegPi

def emask : ℕ → ℕ
  | 0 => 0
  | h + 1 => 1 + 4 * emask h

theorem emask_eq (h : ℕ) : emask h * 3 + 1 = 4 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [emask, pow_succ]; omega

theorem emask_eq' (h : ℕ) : emask h = (4 ^ h - 1) / 3 := by
  have := emask_eq h; omega

theorem emask_testBit (h : ℕ) : ∀ j, (emask h).testBit j = decide (j % 2 = 0 ∧ j < 2 * h) := by
  induction h with
  | zero => intro j; simp [emask]
  | succ h ih =>
    intro j
    rw [emask]
    rcases j with _ | _ | j
    · have : (1 + 4 * emask h) % 2 = 1 := by omega
      simp [Nat.testBit_zero, this]
    · have : (1 + 4 * emask h) / 2 % 2 = 0 := by omega
      simp [Nat.testBit_succ, Nat.testBit_zero, this]
    · have e : (1 + 4 * emask h) / 2 / 2 = emask h := by omega
      rw [Nat.testBit_succ, Nat.testBit_succ, e, ih j]
      simp only [decide_eq_decide]
      omega

end GB


namespace A230

open SegPi KT

/-- Start of the marked progression for the divisor `l` of `3 i + 8`. -/
def sfirst (l : ℕ) : ℕ :=
  let inv3 := if l % 3 = 1 then (2 * l + 1) / 3 else (l + 1) / 3
  let r := (l - 8 % l) % l * inv3 % l
  let t0 := (l * l + 2 - 8) / 3
  t0 + (r + l - t0 % l) % l

def pOK (l : ℕ) : Bool :=
  decide (2 ≤ l) && (decide (l % 3 = 0) ||
    (decide (l ∣ 3 * sfirst l + 8) && decide (l * l ≤ 3 * sfirst l + 8) &&
      decide (3 * sfirst l + 8 < l * l + 3 * l)))

def pmask (W l : ℕ) : ℕ :=
  if l % 3 = 0 then 0 else if W ≤ sfirst l then 0 else dbl l (pj W l) <<< sfirst l

theorem pmask_testBit (W l i : ℕ) (hl : pOK l = true) (hW : W ≤ l * 2 ^ pj W l) (hi : i < W)
    (h : l ∣ 3 * i + 8 ∧ l * l ≤ 3 * i + 8) : (pmask W l).testBit i = true := by
  simp only [pOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hl
  obtain ⟨h2, hl⟩ := hl
  have hl3 : l % 3 ≠ 0 := by
    intro h3
    have : 3 ∣ 3 * i + 8 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h3) h.1
    omega
  rcases hl with hl | ⟨⟨hd, hsq⟩, hmin⟩
  · exact absurd hl hl3
  set s := sfirst l
  have hcop : Nat.Coprime l 3 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  have key : ∀ x y, x ≤ y → l ∣ 3 * x + 8 → l ∣ 3 * y + 8 → l ∣ y - x := by
    intro x y hxy hx hy
    have : l ∣ 3 * (y - x) := by
      have e : 3 * y + 8 = (3 * x + 8) + 3 * (y - x) := by omega
      rw [e] at hy
      exact (Nat.dvd_add_right hx).1 hy
    exact hcop.dvd_of_dvd_mul_left this
  have hsi : s ≤ i := by
    by_contra hlt
    push_neg at hlt
    have h1 := key i s hlt.le h.1 hd
    have h2 : l ≤ s - i := Nat.le_of_dvd (by omega) h1
    have : 3 * i + 8 < l * l := by
      have : 3 * l ≤ 3 * (s - i) := by omega
      omega
    omega
  have hWs : ¬ W ≤ s := by omega
  unfold pmask
  rw [if_neg hl3, if_neg hWs, Nat.testBit_shiftLeft, dbl_testBit l (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hsi, key s i hsi hd h.1, by omega⟩

def cmP (W : ℕ) : List ℕ → ℕ
  | [] => 0
  | l :: L => pmask W l ||| cmP W L

def pOKs (W : ℕ) (L : List ℕ) : Bool := L.all (fun l => pOK l && decide (W ≤ l * 2 ^ pj W l))

theorem cmP_testBit (W i : ℕ) (L : List ℕ) (hL : pOKs W L = true) (hi : i < W)
    (h : ∃ l ∈ L, l ∣ 3 * i + 8 ∧ l * l ≤ 3 * i + 8) : (cmP W L).testBit i = true := by
  induction L with
  | nil => simp at h
  | cons l L ih =>
    simp only [pOKs, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hL
    obtain ⟨⟨h1, h2⟩, h3⟩ := hL
    rw [cmP, Nat.testBit_or]
    simp only [List.mem_cons, exists_eq_or_imp] at h
    rcases h with h | h
    · rw [pmask_testBit W l i h1 h2 hi h]; rfl
    · rw [ih h3 h]; simp

/-- Bits `i < W` with `3 i + 8` prime. -/
def qmask (W : ℕ) (L : List ℕ) : ℕ := (2 ^ W - 1) ^^^ (cmP W L &&& (2 ^ W - 1))

theorem qmask_prime (W B i : ℕ) (L : List ℕ) (hL : pOKs W L = true)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hB : 3 * W + 8 ≤ (B + 1) ^ 2) (hi : i < W) (hq : (qmask W L).testBit i = true) :
    (3 * i + 8).Prime := by
  rw [prime_iff L B _ hlist.1 hlist.2 (lt_of_lt_of_le (by omega) hB)]
  refine ⟨by omega, ?_⟩
  intro hex
  have := cmP_testBit W i L hL hi hex
  simp only [qmask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, hi,
    decide_true, this, Bool.and_true, Bool.true_xor, Bool.not_true] at hq
  exact Bool.false_ne_true hq

def amask (W : ℕ) (L : List ℕ) : ℕ :=
  segBits 0 (W + 32) L &&& (segBits 0 (W + 32) L >>> 6) &&& qmask W L

theorem amask_spec (W B i : ℕ) (L : List ℕ) (hL : pOKs W L = true)
    (hok : segOK (W + 32) L = true)
    (hlist : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ B → p ∈ L)
    (hB : 3 * W + 8 ≤ (B + 1) ^ 2) (hW : 12 ≤ W) (hi : i < W)
    (ha : (amask W L).testBit i = true) :
    i.Prime ∧ (i + 6).Prime ∧ (3 * i + 8).Prime := by
  simp only [amask, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at ha
  obtain ⟨⟨h1, h2⟩, h3⟩ := ha
  have pr : ∀ x, x < W + 32 → (segBits 0 (W + 32) L).testBit x = true → x.Prime := by
    intro x hx hb
    rw [segBits_testBit 0 (W + 32) x L hok hx (Or.inl rfl), decide_eq_true_eq, zero_add] at hb
    exact (prime_iff L B x hlist.1 hlist.2 (lt_of_lt_of_le (by omega) hB)).2 hb
  have h2' : (segBits 0 (W + 32) L).testBit (i + 6) = true := by
    rw [Nat.add_comm i 6]; exact h2
  exact ⟨pr i (by omega) h1, pr (i + 6) (by omega) h2', qmask_prime W B i L hL hlist hB hi h3⟩

/-- Shifted unions. -/
def orL (M : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: Bs => (M <<< b) ||| orL M Bs

theorem orL_testBit (M i : ℕ) (Bs : List ℕ) (h : (orL M Bs).testBit i = true) :
    ∃ b ∈ Bs, b ≤ i ∧ M.testBit (i - b) = true := by
  induction Bs with
  | nil => simp [orL] at h
  | cons b Bs ih =>
    rw [orL, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨b, by simp, h.1, h.2⟩
    · obtain ⟨c, hc, h1, h2⟩ := ih h
      exact ⟨c, by simp [hc], h1, h2⟩

end A230

namespace A230F

open SegPi A230

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503]

def Bs : List ℕ := [5, 7, 11, 13, 17, 31, 41, 47, 53, 61, 73, 83, 101, 103, 131, 151, 157, 167, 193, 223, 251, 263, 271, 277, 307, 311, 347, 367, 433, 563, 571, 593, 601, 613, 641, 647, 677, 733, 823, 857, 977, 1097, 1117, 1217, 1223, 1231, 1291, 1301, 1361, 1427, 1447, 1481, 1483, 1543, 1621, 1693, 1741, 1861, 1901, 1973, 1993, 2063, 2083, 2237, 2287, 2371, 2393, 2441, 2677, 2687, 2693, 2713, 2897, 3083, 3163, 3181, 3253, 3307, 3461, 3527, 3533, 3541, 3617, 3797, 3847, 3923, 4001, 4021, 4051, 4073, 4211, 4441, 4561, 4591, 4597, 4723, 4787, 4793, 4871, 4903, 4987, 5003, 5107, 5393, 5407, 5431, 5437, 5471, 5641, 5821, 6037, 6047, 6263, 6317, 6563, 6703, 6823, 6971, 6977, 6991, 7103, 7187, 7213, 7577, 7643, 7717, 7817, 7867, 7873, 7927, 8081, 8117, 8363, 8461, 8641, 8663, 8747, 8831, 8861, 8887, 8923, 9001, 9181, 9203, 9337, 9391, 9433, 9467, 9533, 9733, 10163, 10267, 10337, 10457, 10903, 10987, 11113, 11171, 11273, 11311, 11437, 11483, 11497, 11777, 11833, 11981, 12043, 12157, 12197, 12451, 12547, 12613, 12653, 12953, 13037, 13103, 13121, 13171, 13411, 13451, 13613, 13681, 13691, 13723, 13873, 13907, 14143, 14153, 14243, 14551, 14627, 14717, 14731, 14747, 14753, 14923, 15187, 15193, 15271, 15601, 15727, 15733, 15767, 15791, 15803, 15817, 15901, 16057, 16063, 16091, 16097, 16223, 16267, 16481, 16693, 16741, 16981, 16987, 17021, 17041, 17093, 17321, 17483, 17573, 17707, 17903, 17923, 17981, 18121, 18143, 18743, 18787, 18913, 19081, 19267, 19381, 19421, 19457, 19477, 19501, 19681, 19813, 19913, 19991, 20023, 20177, 20341, 20543, 20873, 21017, 21101, 21221, 21277, 21481, 21523, 21557, 21767, 21991, 22123, 22147, 22153, 22271, 22391, 22447, 22567, 22721, 22853, 22901, 22937, 23623, 23663, 23747, 23911, 24023, 24071, 24373, 24527, 24671, 24841, 24917, 25183, 25457, 25583, 25633, 25913, 25997, 26113, 26177, 26261, 26393, 26417, 26431, 26627, 26681, 26711, 26723, 26947, 27011, 27277, 27431]

theorem lok : listOK 2528 2509 L = true := by decide +kernel

theorem hl : (∀ p ∈ L, 2 ≤ p) ∧ ∀ p, p.Prime → p ≤ 2509 → p ∈ L := listOK_spec _ _ _ lok

theorem hpok : pOKs 2097152 L = true := by decide +kernel

theorem hok : segOK (2097152 + 32) L = true := by decide +kernel

theorem hok2 : segOK 4194368 L = true := by decide +kernel

def Am : ℕ := amask 2097152 L

def Pb : ℕ := segBits 0 4194368 L

def Sm : ℕ := orL Am Bs &&& (Pb >>> 9)

def Tm : ℕ := orL Sm Bs

theorem hBs : Bs.all (fun b => decide (b < 2097152) && Am.testBit b) = true := by decide +kernel

theorem hchk : ((((4 ^ (1048576 - 7) - 1) / 3) <<< 15) &&& (Tm ^^^ (2 ^ 2097152 - 1)) == 0) = true := by decide +kernel

end A230F

open OMA.S_oeis_a230219 A230 in
theorem A230.extract (Am Pb : ℕ) (Bs : List ℕ)
    (hA : ∀ i, i < 2097152 → Am.testBit i = true → InA230217 i)
    (hP : ∀ x, x < 4194368 → Pb.testBit x = true → x.Prime) (n : ℕ) (hn : n < 1048576)
    (hT : (orL (orL Am Bs &&& (Pb >>> 9)) Bs).testBit (2 * n + 1) = true) :
    ∃ a b c, a < 2097152 ∧ InA230217 a ∧ b ∈ Bs ∧ c ∈ Bs ∧ (a + b + 9).Prime ∧
      a + b + c = 2 * n + 1 := by
  have hy := orL_testBit (orL Am Bs &&& (Pb >>> 9)) (2 * n + 1) Bs hT
  obtain ⟨c, hc, hc1, hS⟩ := hy
  rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hS
  obtain ⟨hO, hP0⟩ := hS
  have hz := orL_testBit Am (2 * n + 1 - c) Bs hO
  obtain ⟨b, hb, hb1, ha⟩ := hz
  have hpr : (2 * n + 1 - c + 9).Prime := by
    rw [Nat.add_comm]; exact hP _ (by omega) hP0
  refine ⟨2 * n + 1 - c - b, b, c, by omega, hA _ (by omega) ha, hb, hc, ?_, by omega⟩
  rw [show 2 * n + 1 - c - b + b = 2 * n + 1 - c by omega]; exact hpr

open Finset OMA.S_oeis_a230219 A230 in
open scoped Pointwise in
theorem A230.memAdd (A : Finset ℕ) (P : ℕ → Prop) {inst : DecidablePred P} (a b c m : ℕ)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hp : P (a + b)) (he : a + b + c = m) :
    m ∈ (@Finset.filter ℕ P inst (A + A)) + A :=
  Finset.mem_add.2 ⟨a + b, Finset.mem_filter.2 ⟨Finset.mem_add.2 ⟨a, ha, b, hb, rfl⟩, hp⟩, c, hc, he⟩

open Finset OMA.S_oeis_a230219 A230 SegPi in
open scoped Classical Pointwise in
theorem A230.cover (W : ℕ) (hW : W = 2097152) (Am Pb : ℕ) (Bs : List ℕ)
    (hA : ∀ i, i < 2097152 → Am.testBit i = true → InA230217 i)
    (hB : ∀ b ∈ Bs, b < 2097152 ∧ Am.testBit b = true)
    (hP : ∀ x, x < 4194368 → Pb.testBit x = true → x.Prime)
    (hT : ∀ n, 6 < n → n < 1048576 → (orL (orL Am Bs &&& (Pb >>> 9)) Bs).testBit (2 * n + 1) = true) :
    OMA.R_oeis_a230219_R1.H1 := by
  refine ⟨(Finset.range W).filter (fun p => InA230217 p), ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨by rw [hW] at hp; norm_num; exact hp.1, hp.2⟩
  · intro n h6 hn
    have hn' : n < 1048576 := by norm_num at hn; exact hn
    have hmem : ∀ x, x < 2097152 → InA230217 x →
        x ∈ (Finset.range W).filter (fun p => InA230217 p) := by
      intro x h1 h2
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, h2⟩
    exact Exists.elim (A230.extract Am Pb Bs hA hP n hn' (hT n h6 hn')) fun a hx =>
      Exists.elim hx fun b hx => Exists.elim hx fun c hx =>
        A230.memAdd _ _ a b c _ (hmem a hx.1 hx.2.1)
          (hmem b (hB b hx.2.2.1).1 (hA b (hB b hx.2.2.1).1 (hB b hx.2.2.1).2))
          (hmem c (hB c hx.2.2.2.1).1 (hA c (hB c hx.2.2.2.1).1 (hB c hx.2.2.2.1).2))
          hx.2.2.2.2.1 hx.2.2.2.2.2

open A230F A230 SegPi in
theorem OMA.solution : OMA.R_oeis_a230219_R1.H1 := by
  apply A230.cover 2097152 rfl Am Pb Bs
  · intro i hi hb
    exact amask_spec 2097152 2509 i L hpok hok hl (by norm_num) (by norm_num) hi hb
  · intro b hb
    have := List.all_eq_true.1 hBs b hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact this
  · intro x hx hb
    unfold Pb at hb
    rw [segBits_testBit 0 4194368 x L hok2 hx (Or.inl rfl), decide_eq_true_eq, zero_add] at hb
    exact (prime_iff L 2509 x hl.1 hl.2 (by omega)).2 hb
  · intro n h6 hn
    have := congrArg (fun z => z.testBit (2 * n + 1)) (beq_iff_eq.1 hchk)
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_shiftLeft, Nat.zero_testBit] at this
    rw [← GB.emask_eq', GB.emask_testBit] at this
    have e1 : 2 * n + 1 ≥ 15 := by omega
    have e2 : ((2 * n + 1 - 15) % 2 = 0 ∧ 2 * n + 1 - 15 < 2 * (1048576 - 7)) := by omega
    have e3 : 2 * n + 1 < 2097152 := by omega
    simp only [e1, e2, e3, decide_true, Bool.true_and, Bool.true_xor] at this
    have h' : Tm.testBit (2 * n + 1) = true := by simpa using this
    unfold Tm Sm at h'
    exact h'
