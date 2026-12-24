import OMAReductions.R_OeisA38107_conjecture_R1_H2_R1

-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/276993
/-!
# Distinct scaled prefix sums for A038107
For @Falcury's reduction. The first 28 starting indices admit a finite
list of integer crossings. Each is strictly bracketed by consecutive
prefixes, using exact prime counts and interval arithmetic. For every
later start, even the sum of the entire scaled tail is less than one.
Chebyshev's classical weights are used beyond 10240.

The doubling sieve uses the pulse idea of @irreg, Neal Patel and Dmitry Golubev
as in the A359504 submissions. The segmented counts, the residue-class popcount,
and the prefix interval certificate are specific to this proof.
-/
set_option maxHeartbeats 12000000 in
section
set_option maxRecDepth 35000 in
section

namespace PrimeWin
open OeisA38107 Finset
def dbl (s m : ℕ) := m ||| (m <<< s)
def mask (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => dbl (d * 2^t) (mask d t)
def pulse (w d j : ℕ) : ℕ :=
  if w ≤ j then 0 else if w-j ≤ d then 1 <<< j else mask d ((w/d).log2 + 1) <<< j
def join {α : Type} (ds : List α) (f : α → ℕ) : ℕ :=
  ds.foldl (fun z d => if f d = 0 then z else z ||| f d) 0
def clear (B M : ℕ) : ℕ := B ^^^ (B &&& M)

def wheel : ℕ := 99029007164861804075467152545817733490901658221144924830052805546998766658416222832141441073883538492653516385977292093222882134415149891584000000000000000000000000

def bank (r : ℕ) : List ℕ :=
  (List.range r).filter fun d => 3 ≤ d && d%2 == 1 && (d ≤ 103 || d.gcd wheel == 1)

def pos (n : ℕ) : ℕ := n*n / 2

def strike (b w d : ℕ) : ℕ := pulse w d ((d/2+d-b%d)%d)

def sieve (l r : ℕ) : ℕ :=
  let w := pos r - pos l
  clear ((1 <<< w)-1) (join (bank r) (strike (pos l) w))

def piece (l n B : ℕ) : ℕ :=
  (B >>> (pos n-pos l)) &&& ((1 <<< (pos (n+1)-pos n))-1)

def stripe (B j : ℕ) : ℕ := ((B >>> j) &&& mask 16 10) % 65535

def pop (B : ℕ) : ℕ := ((List.range 16).map (stripe B)).sum

def unit : ℕ := 1000000000000

def bump (l B : ℕ) (s : ℕ × ℕ) (n : ℕ) : ℕ × ℕ :=
  (s.1 + pop (piece l n B), s.2 + (4 * unit) / s.1)

def run (l r a s : ℕ) : ℕ × ℕ :=
  (List.range' l (r-l)).foldl (bump l (sieve l r)) (a,s)

def check (l r a s b t : ℕ) : Bool :=
  (4 ≤ l && l ≤ r && r ≤ l*l && r ≤ 10240) && run l r a s == (b,t)

theorem testBit_mask {d : ℕ} (hd : 0 < d) (t i : ℕ) :
    (mask d t).testBit i = true ↔ d ∣ i ∧ i < d * 2 ^ t := by
  induction t generalizing i with
  | zero =>
    rw [mask, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero, mul_one]
    constructor
    · rintro rfl
      exact ⟨dvd_zero d, hd⟩
    · rintro ⟨hdvd, hlt⟩
      exact Nat.eq_zero_of_dvd_of_lt hdvd hlt
  | succ t ih =>
    rw [mask, dbl, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_iff, ih, ih]
    have hs : d ∣ d * 2 ^ t := dvd_mul_right d _
    have hpow : d * 2 ^ (t + 1) = d * 2 ^ t + d * 2 ^ t := by ring
    rw [hpow]
    constructor
    · rintro (⟨hdvd, hlt⟩ | ⟨hle, hdvd, hlt⟩)
      · exact ⟨hdvd, by omega⟩
      · refine ⟨?_, by omega⟩
        have h := Nat.dvd_add hdvd hs
        rwa [Nat.sub_add_cancel hle] at h
    · rintro ⟨hdvd, hlt⟩
      by_cases hle : d * 2 ^ t ≤ i
      · right
        exact ⟨hle, Nat.dvd_sub hdvd hs, by omega⟩
      · left
        exact ⟨hdvd, by omega⟩

theorem testBit_clear (B M i : ℕ) :
    (clear B M).testBit i = (B.testBit i && !M.testBit i) := by
  rw [clear, Nat.testBit_xor, Nat.testBit_land]
  cases B.testBit i <;> cases M.testBit i <;> rfl

/-! ## A windowed sieve of Eratosthenes on bitmasks -/

/-- The number of doublings after which `d * 2 ^ t` exceeds `S`. -/
def tB (S d : ℕ) : ℕ := Nat.log2 (S / d) + 1

theorem lt_mul_two_pow_tB {S d : ℕ} (hd : 0 < d) : S < d * 2 ^ tB S d := by
  have h1 : S / d < 2 ^ tB S d := Nat.lt_log2_self
  have h2 : S < d * (S / d + 1) := Nat.lt_mul_div_succ S hd
  calc S < d * (S / d + 1) := h2
    _ ≤ d * 2 ^ tB S d := Nat.mul_le_mul_left d h1

theorem pulse_bit {w d j i : ℕ} (hi : i<w) (hd : 0<d) :
    (pulse w d j).testBit i = true ↔ j ≤ i ∧ d ∣ i-j := by
  unfold pulse
  split_ifs with hj hp
  · simp; omega
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨h,hz⟩; exact ⟨h,hz ▸ dvd_zero _⟩
    · rintro ⟨h,hh⟩; exact ⟨h,Nat.eq_zero_of_dvd_of_lt hh (by omega)⟩
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_mask hd]
    have := lt_mul_two_pow_tB (S:=w) hd
    unfold tB at *
    simp [show i-j < d*2^((w/d).log2 + 1) by omega]

theorem join_bit {α : Type} (ds : List α) (f : α → ℕ) (i : ℕ) :
    (join ds f).testBit i = true ↔ ∃ d ∈ ds, (f d).testBit i = true := by
  have aux (l : List α) (z : ℕ) :
      (l.foldl (fun a d => if f d = 0 then a else a ||| f d) z).testBit i = true ↔
        z.testBit i = true ∨ ∃ d ∈ l, (f d).testBit i = true := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      rw [List.foldl_cons, ih]
      by_cases h : f a = 0
      · simp [h]
      · simp [h, or_assoc]
  simpa [join] using aux ds 0

theorem all_set {i w : ℕ} (hi : i < w) : Nat.testBit (2^w-1) i = true := by
  simp [Nat.testBit_two_pow_sub_one, hi]

lemma bank_spec {d r : ℕ} (h : d ∈ bank r) :
    3 ≤ d ∧ d < r ∧ d%2 = 1 := by
  simp only [bank,List.mem_filter,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq] at h
  exact ⟨h.2.1.1,h.1,h.2.1.2⟩

lemma wheel_eq : wheel = Nat.factorial 103 := by decide +kernel

lemma bank_covers {d r : ℕ} (hd : d.Prime) (h2 : d ≠ 2) (hr : d < r) :
    d ∈ bank r := by
  simp only [bank,List.mem_filter,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨hr,⟨by have := hd.two_le; omega, Nat.odd_iff.mp (hd.odd_of_ne_two h2)⟩,?_⟩
  by_cases h : d ≤ 103
  · exact Or.inl h
  · exact Or.inr (show d.Coprime wheel from hd.coprime_iff_not_dvd.mpr (by
      rw [wheel_eq,hd.dvd_factorial]; exact h))

lemma strike_bit {b w d i : ℕ} (hi : i<w) (hd : 3 ≤ d) (ho : d%2 = 1) :
    (strike b w d).testBit i = true ↔ d ∣ 2*(b+i)+1 := by
  let j := (d/2+d-b%d)%d
  have dp : 0 < d := by omega
  have jl : j < d := Nat.mod_lt _ dp
  have hc : d.gcd 2 = 1 := Nat.gcd_comm _ _ |>.trans
    (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ho))
  have hm : b+j ≡ d/2+d [MOD d] := by
    have := Nat.mod_lt b dp
    exact ((Nat.mod_modEq b d).symm.add (Nat.mod_modEq (d/2+d-b%d) d)).trans
      (by rw [show b%d+(d/2+d-b%d) = d/2+d by omega])
  have hj : d ∣ 2*(b+j)+1 := by
    apply ((hm.mul_left 2).add_right 1 |>.dvd_iff (dvd_refl d)).mpr
    exact ⟨3,by omega⟩
  rw [strike,pulse_bit hi dp]
  constructor
  · rintro ⟨hl,h⟩
    have he := ((Nat.modEq_iff_dvd' hl).mpr h).add_left b
    exact (((he.mul_left 2).add_right 1).dvd_iff (dvd_refl d)).mp hj
  · intro h
    have he : 2*(b+j)+1 ≡ 2*(b+i)+1 [MOD d] :=
      (Nat.mod_eq_zero_of_dvd hj).trans (Nat.mod_eq_zero_of_dvd h).symm
    have ha := Nat.ModEq.add_left_cancel' b
      (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) he))
    have hl : j ≤ i := by
      unfold Nat.ModEq at ha
      rw [Nat.mod_eq_of_lt jl] at ha
      exact ha ▸ Nat.mod_le i d
    exact ⟨hl,(Nat.modEq_iff_dvd' hl).mp ha⟩

lemma sieve_bit {l r i : ℕ} (hl : 4 ≤ l) (hr : r ≤ l*l)
    (hi : i < pos r - pos l) :
    (sieve l r).testBit i = true ↔ (2*(pos l+i)+1).Prime := by
  let x := 2*(pos l+i)+1
  have hxl : l*l ≤ x := by unfold x pos; omega
  have hxr : x < r*r := by unfold x pos at *; omega
  have hx : 2 ≤ x := by nlinarith
  simp only [sieve, testBit_clear, Nat.shiftLeft_eq, one_mul, all_set hi,
    Bool.true_and, Bool.not_eq_true', Bool.eq_false_iff]
  rw [ne_eq, join_bit]
  constructor
  · intro h
    by_contra hn
    change ¬x.Prime at hn
    have p := Nat.minFac_prime (show x ≠ 1 by omega)
    have pr : x.minFac < r := by
      by_contra! h'
      nlinarith [Nat.minFac_sq_le_self (by omega : 0 < x) hn]
    have hd := Nat.minFac_dvd x
    have h2 : x.minFac ≠ 2 := by
      intro hh
      rw [hh] at hd
      dsimp [x] at hd
      omega
    exact h ⟨x.minFac,bank_covers p h2 pr,
      (strike_bit hi (by have := p.two_le; omega) (Nat.odd_iff.mp (p.odd_of_ne_two h2))).mpr hd⟩
  · rintro hp ⟨d,hd,h⟩
    obtain ⟨hd3,hdr,hdo⟩ := bank_spec hd
    have hdiv : d ∣ x := (strike_bit hi hd3 hdo).mp h
    have one := (Nat.prime_def_lt.mp (show x.Prime from hp)).2 d (by omega) hdiv
    omega

/- Count set bits in a block of at most 16384 bits. Each of the 16
residue classes is a base-65536 numeral with digits 0 and 1. Reduction
modulo 65535 sums its digits without loss. -/
def digit (B i : ℕ) : ℕ := if B.testBit i then 1 else 0

theorem stripe_digit (B j t : ℕ) (ht : t < 1024) :
    ((B >>> j) &&& mask 16 10) / 2^(16*t) % 2^16 = digit B (j+16*t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
    Nat.testBit_land, Nat.testBit_shiftRight]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    testBit_mask (by decide : 0 < 16)]
  unfold digit
  split_ifs with h
  · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro ⟨hi,_,hd,_⟩
      omega
    · rintro rfl
      simp only [Nat.add_zero]
      exact ⟨by decide,h,by omega,by norm_num;omega⟩
  · simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
    rintro ⟨hi,hb,hd,_⟩
    have hz : i = 0 := by omega
    simp [hz,h] at hb

theorem stripe_sum (B j : ℕ) :
    stripe B j = ∑ t ∈ range 1024, digit B (j+16*t) := by
  let x := (B >>> j) &&& mask 16 10
  have lim : x % 2^(16*1024) = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 16*1024
    · simp [hi]
    · have hbit : (mask 16 10).testBit i ≠ true := by
        intro h
        exact hi ((testBit_mask (by decide : 0 < 16) _ _).mp h).2
      simp [x,Bool.eq_false_iff.mpr hbit]
  have hmod (k : ℕ) (hk : k ≤ 1024) :
      x % 2^(16*k) ≡ ∑ t ∈ range k, digit B (j+16*t) [MOD 65535] := by
    induction k with
    | zero => simp [Nat.mod_one, Nat.ModEq]
    | succ k ih =>
      rw [Nat.mul_succ, pow_add, Nat.mod_mul, sum_range_succ]
      have hh : x / 2^(16*k) % 2^16 = digit B (j+16*k) :=
        stripe_digit B j k hk
      rw [hh, pow_mul]
      refine (show x % (2^16)^k ≡ ∑ t ∈ range k, digit B (j+16*t) [MOD 65535] from
        by rw [← pow_mul]; exact ih (by omega)).add ?_
      have hp := (show 2^16 ≡ 1 [MOD 65535] by decide).pow k
      simpa using hp.mul_right (digit B (j+16*k))
  have hs := hmod 1024 le_rfl
  rw [lim] at hs
  have hb : ∑ t ∈ range 1024, digit B (j+16*t) < 65535 := by
    calc
      _ ≤ ∑ _t ∈ range 1024, (1 : ℕ) := by
        apply sum_le_sum
        intro t _
        unfold digit
        split <;> decide
      _ < _ := by rw [sum_const, card_range, smul_eq_mul];decide
  exact Eq.trans (show x % 65535 = _ from hs) (Nat.mod_eq_of_lt hb)

theorem pop_eq (B : ℕ) :
    pop B = ((range 16384).filter fun i => B.testBit i).card := by
  rw [pop, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, card_filter]
  rw [show (fun i => if B.testBit i then (1:ℕ) else 0) = digit B from rfl]
  simp_rw [stripe_sum]
  rw [sum_comm]
  have aux (k : ℕ) :
      (∑ t ∈ range k, ∑ j ∈ range 16, digit B (j+16*t)) =
        ∑ i ∈ range (16*k), digit B i := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
      apply congrArg (fun z => (∑ i ∈ range (16*k), digit B i) + z)
      apply sum_congr rfl
      intro i _
      rw [add_comm]
  exact aux 1024

lemma pos_mono : Monotone pos := by
  intro a b h
  exact Nat.div_le_div_right (Nat.mul_le_mul h h)

lemma piece_bit {l r n : ℕ} (hl : 4 ≤ l) (hr : r ≤ l*l) (hn : l ≤ n) (hnr : n < r)
    (i : ℕ) :
    (piece l n (sieve l r)).testBit i = true ↔
      i < pos (n+1) - pos n ∧ (2*(pos n+i)+1).Prime := by
  rw [piece, Nat.testBit_land, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, and_comm, Nat.testBit_shiftRight]
  refine and_congr_right fun hi => ?_
  have h₁ := pos_mono hn
  have h₂ := pos_mono (show n+1 ≤ r by omega)
  rw [sieve_bit hl hr (by omega), show pos l + (pos n-pos l+i) = pos n+i by omega]

theorem pop_correct {l r n : ℕ} (hl : 4 ≤ l) (hr : r ≤ l*l)
    (hb : r ≤ 10240) (hn : l ≤ n) (hnr : n < r) :
    a n + pop (piece l n (sieve l r)) = a (n+1) := by
  have sub : Nat.primesBelow (n^2) ⊆ Nat.primesBelow ((n+1)^2) :=
    Nat.primesBelow_mono (Nat.pow_le_pow_left (by omega) 2)
  have hsize : pos (n+1) - pos n ≤ 16384 := by
    simp only [pos, add_mul, mul_add, one_mul, mul_one]
    omega
  have hlo : 4*4 ≤ n*n := Nat.mul_le_mul (by omega) (by omega)
  have hu : (n+1)^2 = (n+1)*(n+1) := sq _
  have hh : pop (piece l n (sieve l r)) =
      (Nat.primesBelow ((n+1)^2) \ Nat.primesBelow (n^2)).card := by
    rw [pop_eq]
    apply card_bij (fun i _ => 2*(pos n+i)+1)
    · intro i hi
      obtain ⟨h,hp⟩ := (piece_bit hl hr hn hnr i).mp (mem_filter.mp hi).2
      simp only [mem_sdiff,Nat.mem_primesBelow]
      unfold pos at *
      rw [hu,sq n]
      exact ⟨⟨by omega,hp⟩,fun t => by have := t.1;omega⟩
    · intro i hi j hj h
      omega
    · intro p hp
      simp only [mem_sdiff,Nat.mem_primesBelow,hu,sq n] at hp
      obtain ⟨⟨hp1,hp2⟩,hp3⟩ := hp
      have hp4 : n*n ≤ p := by by_contra! h;exact hp3 ⟨h,hp2⟩
      have odd := Nat.odd_iff.mp (hp2.odd_of_ne_two (by omega))
      have hbot : pos n ≤ p/2 := by unfold pos;omega
      have htop : p/2 < pos (n+1) := by unfold pos;omega
      have he : 2*(pos n+(p/2-pos n))+1 = p := by omega
      refine ⟨p/2-pos n,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,he⟩
      rw [piece_bit hl hr hn hnr,he]
      exact ⟨by omega,hp2⟩
  rw [hh,card_sdiff_of_subset sub]
  exact Nat.add_sub_of_le (card_le_card sub)

/-- A scaled prefix, normalized to start at zero at index four. -/
noncomputable def val (n : ℕ) : ℝ :=
  (unit:ℝ) * (4 * ((∑ i ∈ range n, (1:ℝ) / a i) - ∑ i ∈ range 4, (1:ℝ) / a i))

def At (n c s : ℕ) : Prop := a n = c ∧ (s:ℝ) ≤ val n ∧ val n ≤ (s:ℝ)+n

lemma start : At 4 6 0 := by
  exact ⟨a_4,by simp [val],by simp [val]⟩

lemma a_pos {n : ℕ} (h : 4 ≤ n) : 0 < a n := by
  have h₀ : a 4 ≤ a n := card_le_card (Nat.primesBelow_mono (Nat.pow_le_pow_left h 2))
  rw [a_4] at h₀
  omega

lemma val_add (n : ℕ) : val (n+1) = val n + 4 * (unit:ℝ) / a n := by
  unfold val
  rw [sum_range_succ]
  ring

lemma unit_pos : (0:ℝ) < unit := by norm_num [unit]

lemma val_lt {m n : ℕ} (hm : 4 ≤ m) (h : m < n) : val m < val n := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [val_add]
    have h₁ : 0 < (a m:ℝ) := by exact_mod_cast a_pos hm
    have := unit_pos
    exact lt_add_of_pos_right _ (by positivity)
  | succ n hn ih =>
    have h₁ : 0 < (a n:ℝ) := by exact_mod_cast a_pos (hm.trans (by omega))
    have := unit_pos
    rw [val_add]
    exact ih.trans (lt_add_of_pos_right _ (by positivity))

lemma val_le {m n : ℕ} (hm : 4 ≤ m) (h : m ≤ n) : val m ≤ val n := by
  rcases h.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact (val_lt hm lt).le

lemma next_at {l r n c s : ℕ} (hl : 4 ≤ l) (hr : r ≤ l*l) (hb : r ≤ 10240)
    (hn : l ≤ n) (hnr : n < r) (h : At n c s) :
    At (n+1) (bump l (sieve l r) (c,s) n).1 (bump l (sieve l r) (c,s) n).2 := by
  rcases h with ⟨rfl,h₁,h₂⟩
  have ha := a_pos (hl.trans hn)
  have hp : (0:ℝ) < a n := by exact_mod_cast ha
  have low : (↑(4*unit/a n) : ℝ) ≤ 4*(unit:ℝ) / a n := by
    rw [le_div_iff₀ hp]
    exact_mod_cast Nat.div_mul_le_self (4*unit) (a n)
  have up : 4*(unit:ℝ) / a n < (↑(4*unit/a n) : ℝ) + 1 := by
    rw [div_lt_iff₀ hp, mul_comm _ (a n : ℝ)]
    exact_mod_cast Nat.lt_mul_div_succ (4*unit) ha
  refine ⟨(pop_correct hl hr hb hn hnr).symm,?_⟩
  simp only [bump, Nat.cast_add, Nat.cast_one, val_add]
  constructor <;> linarith

theorem advance {l r c s d t : ℕ} (h : At l c s) (hk : check l r c s d t = true) :
    At r d t := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
  obtain ⟨⟨⟨⟨hl,hlr⟩,hr⟩,hb⟩,he⟩ := hk
  have aux (k : ℕ) (hk : l+k ≤ r) :
      let u := (List.range' l k).foldl (bump l (sieve l r)) (c,s)
      At (l+k) u.1 u.2 := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      simp only [List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil,
        ← Nat.add_assoc]
      exact next_at hl hr hb (by omega) (by omega) (ih (by omega))
  have hh : At (l+(r-l)) (run l r c s).1 (run l r c s).2 := aux (r-l) (by omega)
  rw [he, Nat.add_sub_of_le hlr] at hh
  exact hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a102237.R1.H2.lean
-- Adapted from the elementary Chebyshev lower bound credited there to @TheLittleOne1234.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA110835.conjecture.R2.H1.lean
open Real Finset ArithmeticFunction

namespace Nagura

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (_hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega

theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

theorem log2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
theorem log3_ge : 19 / 12 * Real.log 2 ≤ Real.log 3 := by
  have h : Real.log ((2 : ℝ) ^ 19) ≤ Real.log ((3 : ℝ) ^ 12) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log5_ge : 65 / 28 * Real.log 2 ≤ Real.log 5 := by
  have h : Real.log ((2 : ℝ) ^ 65) ≤ Real.log ((5 : ℝ) ^ 28) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem A_ge : (0.92 : ℝ) ≤ A := by
  unfold A; nlinarith [log2_gt, log3_ge, log5_ge]

end Nagura

/- The earlier tail arguments in A038107 R2.H1 and R1.H1.R1.H1 use
a telescoping logarithmic majorant. The stronger constant here is needed
for the last starting point, 32.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA38107.conjecture.R2.H1.lean
-/
lemma estimate {m : ℕ} (hm : 10240 ≤ m) :
    (0.92:ℝ) * m * (m-1) ≤ (a m:ℝ) * (2*Real.log m) := by
  let n := m^2 - 1
  have hmR : (10240:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hmn : 3 ≤ m^2 := (by decide : 3 ≤ 10240^2).trans (Nat.pow_le_pow_left hm _)
  have hn : 1 ≤ n := by unfold n; omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hne : (n:ℝ) = (m:ℝ)^2-1 := by
    unfold n
    rw [Nat.cast_sub (by omega : 1 ≤ m^2)]
    norm_num
  have hl : Real.log n ≤ 2*Real.log m := by
    calc
      _ ≤ Real.log ((m:ℝ)^2) := Real.log_le_log (by linarith) (by linarith)
      _ = _ := by rw [Real.log_pow];norm_num
  have hb : Real.log m ≤ (m:ℝ)/16 + 2 := by
    have ht := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/16 by positivity)
    rw [Real.log_div hm0.ne' (by norm_num), show (16:ℝ) = 2^4 by norm_num,Real.log_pow] at ht
    norm_num at ht
    linarith [Real.log_two_lt_d9]
  have he := Nagura.S_ge n
  rw [← Nagura.psi_nat] at he
  have hp : Nat.primeCounting n = a m := by
    rw [show n = m^2-1 by rfl, Nat.primeCounting_sub_one]
    exact (Nat.primesBelow_card_eq_primeCounting' _).symm
  have hc := Chebyshev.psi_le_primeCounting_mul_log n
  rw [hp] at hc
  have ha := mul_le_mul_of_nonneg_right Nagura.A_ge (Nat.cast_nonneg (α:=ℝ) n)
  calc
    _ ≤ Nagura.A * n - 5/2 * Real.log n - 3 := by
      linarith only [hne,hl,ha,hb,hmR]
    _ ≤ _ := (he.trans hc).trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))

noncomputable def rest (n : ℕ) : ℝ :=
  (unit:ℝ) * 8 / 0.92 * ((Real.log n + 1) / ((n:ℝ)-1))

lemma rest_step {m : ℕ} (hm : 10240 ≤ m) :
    val (m+1) + rest (m+1) ≤ val m + rest m := by
  have hmR : (10240:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hd : 0 < (m:ℝ)-1 := by linarith
  have ha : (0:ℝ) < a m := by exact_mod_cast a_pos (by omega : 4 ≤ m)
  have hu := unit_pos
  have hl : Real.log ((m:ℝ)+1) - Real.log m ≤ 1/(m:ℝ) := by
    rw [← Real.log_div (by positivity) hm0.ne']
    have hh := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/m by positivity)
    rw [show ((m:ℝ)+1)/m - 1 = 1/m by field_simp; ring] at hh
    exact hh
  have hterm : ((m:ℝ)-1)*(Real.log ((m:ℝ)+1)-Real.log m) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hl hd.le).trans ?_
    rw [mul_one_div]
    exact (div_le_one hm0).mpr (by linarith)
  rw [val_add,add_assoc]
  apply add_le_add_right
  apply le_trans (b := (4 * (unit:ℝ) * (2*Real.log m) / (0.92*m*(m-1))) + rest (m+1))
  · apply add_le_add_left
    apply (div_le_div_iff₀ ha (by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (estimate hm) (show 0 ≤ 4*(unit:ℝ) by positivity)]
  · unfold rest
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    linarith only [hterm]

lemma rest_start : rest 10240 ≤ 8722000000 := by
  have he : Real.log (10240:ℝ) ≤ 9.27 := by
    rw [show (10240:ℝ) = 2^13*(5/4) by norm_num,Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9,Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)]
  unfold rest unit
  norm_num
  linarith

lemma total (top : At 10240 6025009 4506764105231) (n : ℕ) (hn : 4 ≤ n) :
    val n ≤ 4515486115471 := by
  have hi : val 10240 ≤ 4506764115471 := by
    have h := top.2.2
    norm_num at h
    linarith
  rcases le_total n 10240 with h | h
  · linarith [val_le hn h]
  have bound : val n + rest n ≤ val 10240 + rest 10240 := by
    induction n,h using Nat.le_induction with
    | base => exact le_rfl
    | succ n h ih => exact (rest_step h).trans (ih (by omega))
  have hp : (0:ℝ) ≤ rest n := by
    have hn' : (10240:ℝ) ≤ n := by exact_mod_cast h
    have hl := Real.log_nonneg (by linarith : (1:ℝ) ≤ n)
    have hd : (0:ℝ) < (n:ℝ)-1 := by linarith
    unfold rest
    positivity
  linarith [rest_start]

/-- The indicated translate of the prefix at m is missed by every prefix. -/
def Miss (m z : ℕ) : Prop :=
  ∀ n : ℕ, 4 ≤ n → val n ≠ val m + (z:ℝ)*unit

def Safe (m z : ℕ) : Prop := ∀ t : ℕ, z ≤ t → Miss m t

lemma cross {m z k c s d t e u : ℕ} (ha : At m c s) (hb : At k d t)
    (hc : At (k+1) e u) (hk : 4 ≤ k)
    (h : t+k < s+z*unit ∧ s+m+z*unit < u) : Miss m z := by
  have h₁ : (t:ℝ) + k < s + (z:ℝ)*unit := by exact_mod_cast h.1
  have h₂ : (s:ℝ) + m + (z:ℝ)*unit < u := by exact_mod_cast h.2
  intro n hn hit
  rcases le_or_gt n k with hnk | hnk
  · exact (lt_irrefl (val n)) (by linarith only [hb.2.2,ha.2.1,h₁,val_le hn hnk,hit])
  · exact (lt_irrefl (val n)) (by
      linarith only [hc.2.1,ha.2.2,h₂,val_le (show 4 ≤ k+1 by omega) hnk,hit])

lemma safe_tail {m c s z : ℕ} (top : At 10240 6025009 4506764105231)
    (ha : At m c s) (h : 4515486115471 < s+z*unit) : Safe m z := by
  intro t ht n hn he
  have hb : (4515486115471:ℝ) < (s:ℝ) + (t:ℝ)*unit := by
    exact_mod_cast h.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right unit ht) s)
  linarith only [ha.2.1,hb,total top n hn,he]

lemma safe_cons {m z : ℕ} (hit : Miss m z) (more : Safe m (z+1)) : Safe m z := by
  intro t ht
  rcases ht.eq_or_lt with rfl | h
  · exact hit
  · exact more _ h

lemma safe_large (top : At 10240 6025009 4506764105231)
    (base : At 32 172 3515511420361) (m : ℕ) (hm : 32 ≤ m) : Safe m 1 := by
  intro t ht n hn he
  have hl : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₁ := base.2.1
  have h₂ := val_le (by decide : 4 ≤ 32) hm
  have h₃ := total top n hn
  norm_num [unit] at he h₁
  linarith only [h₁,h₂,h₃,he,hl]

theorem finish (ok : ∀ m : ℕ, 4 ≤ m → Safe m 1) :
    OMA.R_OeisA38107_conjecture_R1_H2_R1.H1 := by
  let P (n : ℕ) : AddCircle (1:ℝ) := ↑(4 * ∑ i ∈ range n, (1:ℝ) / a i)
  have sep (m n : ℕ) (hm : 4 ≤ m) (h : m < n) (hit : P n = P m) : False := by
    unfold P at hit
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at hit
    obtain ⟨z,hz⟩ := hit
    rw [zsmul_eq_mul, mul_one] at hz
    have he : val n = val m + (z:ℝ)*unit := by
      unfold val
      linear_combination -(unit:ℝ) * hz
    have hz' : 0 < (z:ℝ) * unit := by linarith only [val_lt hm h,he]
    have hz0 : (0:ℤ) < z := by
      exact_mod_cast pos_of_mul_pos_left hz' unit_pos.le
    apply ok m hm z.toNat (by omega) n (by omega)
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0.le]
    exact he
  intro m hm n hn e
  change 4 ≤ m at hm
  change 4 ≤ n at hn
  rcases lt_trichotomy m n with h | h | h
  · exact (sep m n hm h e.symm).elim
  · exact h
  · exact (sep n m hn h e).elim

/-- Each checkpoint carries its kernel certificate. Using PLift lets Lean
check one segment at a time and limits the memory used by the sieve. -/
def node5 : PLift (At 5 9 666666666666) := ⟨advance start (by decide +kernel)⟩
def node6 : PLift (At 6 11 1111111111110) := ⟨advance node5.down (by decide +kernel)⟩
def node7 : PLift (At 7 15 1474747474746) := ⟨advance node6.down (by decide +kernel)⟩
def node8 : PLift (At 8 18 1741414141412) := ⟨advance node7.down (by decide +kernel)⟩
def node9 : PLift (At 9 22 1963636363634) := ⟨advance node8.down (by decide +kernel)⟩
def node10 : PLift (At 10 25 2145454545452) := ⟨advance node9.down (by decide +kernel)⟩
def node11 : PLift (At 11 30 2305454545452) := ⟨advance node10.down (by decide +kernel)⟩
def node12 : PLift (At 12 34 2438787878785) := ⟨advance node11.down (by decide +kernel)⟩
def node13 : PLift (At 13 39 2556434937608) := ⟨advance node12.down (by decide +kernel)⟩
def node14 : PLift (At 14 44 2658999040172) := ⟨advance node13.down (by decide +kernel)⟩
def node15 : PLift (At 15 48 2749908131081) := ⟨advance node14.down (by decide +kernel)⟩
def node16 : PLift (At 16 54 2833241464414) := ⟨advance node15.down (by decide +kernel)⟩
def node17 : PLift (At 17 61 2907315538488) := ⟨advance node16.down (by decide +kernel)⟩
def node18 : PLift (At 18 66 2972889308979) := ⟨advance node17.down (by decide +kernel)⟩
def node19 : PLift (At 19 72 3033495369585) := ⟨advance node18.down (by decide +kernel)⟩
def node20 : PLift (At 20 78 3089050925140) := ⟨advance node19.down (by decide +kernel)⟩
def node21 : PLift (At 21 85 3140332976422) := ⟨advance node20.down (by decide +kernel)⟩
def node22 : PLift (At 22 92 3187391799951) := ⟨advance node21.down (by decide +kernel)⟩
def node23 : PLift (At 23 99 3230870060820) := ⟨advance node22.down (by decide +kernel)⟩
def node24 : PLift (At 24 105 3271274101224) := ⟨advance node23.down (by decide +kernel)⟩
def node25 : PLift (At 25 114 3309369339319) := ⟨advance node24.down (by decide +kernel)⟩
def node26 : PLift (At 26 122 3344457058617) := ⟨advance node25.down (by decide +kernel)⟩
def node27 : PLift (At 27 129 3377243943862) := ⟨advance node26.down (by decide +kernel)⟩
def node28 : PLift (At 28 137 3408251695799) := ⟨advance node27.down (by decide +kernel)⟩
def node29 : PLift (At 29 146 3437448776090) := ⟨advance node28.down (by decide +kernel)⟩
def node30 : PLift (At 30 154 3464846036363) := ⟨advance node29.down (by decide +kernel)⟩
def node31 : PLift (At 31 162 3490820062337) := ⟨advance node30.down (by decide +kernel)⟩
def node32 : PLift (At 32 172 3515511420361) := ⟨advance node31.down (by decide +kernel)⟩
def node33 : PLift (At 33 181 3538767234314) := ⟨advance node32.down (by decide +kernel)⟩
def node34 : PLift (At 34 191 3560866681827) := ⟨advance node33.down (by decide +kernel)⟩
def node39 : PLift (At 39 240 3656665409081) := ⟨advance node34.down (by decide +kernel)⟩
def node40 : PLift (At 40 251 3673332075747) := ⟨advance node39.down (by decide +kernel)⟩
def node44 : PLift (At 44 295 3733210271965) := ⟨advance node40.down (by decide +kernel)⟩
def node45 : PLift (At 45 306 3746769593998) := ⟨advance node44.down (by decide +kernel)⟩
def node46 : PLift (At 46 319 3759841489422) := ⟨advance node45.down (by decide +kernel)⟩
def node52 : PLift (At 52 393 3828920310452) := ⟨advance node46.down (by decide +kernel)⟩
def node53 : PLift (At 53 409 3839098427500) := ⟨advance node52.down (by decide +kernel)⟩
def node60 : PLift (At 60 503 3901990026308) := ⟨advance node53.down (by decide +kernel)⟩
def node61 : PLift (At 61 519 3909942312590) := ⟨advance node60.down (by decide +kernel)⟩
def node68 : PLift (At 68 624 3959768978213) := ⟨advance node61.down (by decide +kernel)⟩
def node69 : PLift (At 69 641 3966179234623) := ⟨advance node68.down (by decide +kernel)⟩
def node70 : PLift (At 70 654 3972419484232) := ⟨advance node69.down (by decide +kernel)⟩
def node71 : PLift (At 71 675 3978535692183) := ⟨advance node70.down (by decide +kernel)⟩
def node74 : PLift (At 74 722 3995932478422) := ⟨advance node71.down (by decide +kernel)⟩
def node75 : PLift (At 75 739 4001472644626) := ⟨advance node74.down (by decide +kernel)⟩
def node81 : PLift (At 81 847 4032076650308) := ⟨advance node75.down (by decide +kernel)⟩
def node82 : PLift (At 82 867 4036799200485) := ⟨advance node81.down (by decide +kernel)⟩
def node94 : PLift (At 94 1100 4086453602551) := ⟨advance node82.down (by decide +kernel)⟩
def node95 : PLift (At 95 1121 4090089966187) := ⟨advance node94.down (by decide +kernel)⟩
def node101 : PLift (At 101 1252 4110541681012) := ⟨advance node95.down (by decide +kernel)⟩
def node102 : PLift (At 102 1274 4113736569190) := ⟨advance node101.down (by decide +kernel)⟩
def node111 : PLift (At 111 1471 4140279889967) := ⟨advance node102.down (by decide +kernel)⟩
def node112 : PLift (At 112 1498 4142999128580) := ⟨advance node111.down (by decide +kernel)⟩
def node113 : PLift (At 113 1523 4145669355549) := ⟨advance node112.down (by decide +kernel)⟩
def node130 : PLift (At 130 1948 4185407045176) := ⟨advance node113.down (by decide +kernel)⟩
def node131 : PLift (At 131 1976 4187460433266) := ⟨advance node130.down (by decide +kernel)⟩
def node155 : PLift (At 155 2672 4229529820551) := ⟨advance node131.down (by decide +kernel)⟩
def node156 : PLift (At 156 2702 4231026826539) := ⟨advance node155.down (by decide +kernel)⟩
def node187 : PLift (At 187 3731 4270346141152) := ⟨advance node156.down (by decide +kernel)⟩
def node188 : PLift (At 188 3765 4271418239785) := ⟨advance node187.down (by decide +kernel)⟩
def node225 : PLift (At 225 5191 4305043631708) := ⟨advance node188.down (by decide +kernel)⟩
def node226 : PLift (At 226 5229 4305814196146) := ⟨advance node225.down (by decide +kernel)⟩
def node230 : PLift (At 230 5397 4308836586840) := ⟨advance node226.down (by decide +kernel)⟩
def node231 : PLift (At 231 5442 4309577739332) := ⟨advance node230.down (by decide +kernel)⟩
def node288 : PLift (At 288 8103 4344023425145) := ⟨advance node231.down (by decide +kernel)⟩
def node289 : PLift (At 289 8152 4344517069474) := ⟨advance node288.down (by decide +kernel)⟩
def node372 : PLift (At 372 12873 4377008957001) := ⟨advance node289.down (by decide +kernel)⟩
def node373 : PLift (At 373 12934 4377319684881) := ⟨advance node372.down (by decide +kernel)⟩
def node504 : PLift (At 504 22363 4408171393942) := ⟨advance node373.down (by decide +kernel)⟩
def node505 : PLift (At 505 22441 4408350260820) := ⟨advance node504.down (by decide +kernel)⟩
def node735 : PLift (At 735 44588 4437438823946) := ⟨advance node505.down (by decide +kernel)⟩
def node736 : PLift (At 736 44699 4437528534181) := ⟨advance node735.down (by decide +kernel)⟩
def node750 : PLift (At 750 46257 4438761547408) := ⟨advance node736.down (by decide +kernel)⟩
def node751 : PLift (At 751 46369 4438848020806) := ⟨advance node750.down (by decide +kernel)⟩
def node1007 : PLift (At 1007 79540 4455710024553) := ⟨advance node751.down (by decide +kernel)⟩
def node1224 : PLift (At 1224 114040 4464828835639) := ⟨advance node1007.down (by decide +kernel)⟩
def node1225 : PLift (At 1225 114204 4464863911051) := ⟨advance node1224.down (by decide +kernel)⟩
def node1481 : PLift (At 1481 162231 4472390535266) := ⟨advance node1225.down (by decide +kernel)⟩
def node1582 : PLift (At 1582 183260 4474734996869) := ⟨advance node1481.down (by decide +kernel)⟩
def node1583 : PLift (At 1583 183477 4474756823781) := ⟨advance node1582.down (by decide +kernel)⟩
def node1826 : PLift (At 1826 239179 4479398480334) := ⟨advance node1583.down (by decide +kernel)⟩
def node2040 : PLift (At 2040 293782 4482629092754) := ⟨advance node1826.down (by decide +kernel)⟩
def node2234 : PLift (At 2234 347926 4485057463342) := ⟨advance node2040.down (by decide +kernel)⟩
def node2412 : PLift (At 2412 401137 4486963954968) := ⟨advance node2234.down (by decide +kernel)⟩
def node2578 : PLift (At 2578 454098 4488520210512) := ⟨advance node2412.down (by decide +kernel)⟩
def node2734 : PLift (At 2734 506667 4489821463858) := ⟨advance node2578.down (by decide +kernel)⟩
def node2866 : PLift (At 2866 553211 4490819079770) := ⟨advance node2734.down (by decide +kernel)⟩
def node2867 : PLift (At 2867 553569 4490826310284) := ⟨advance node2866.down (by decide +kernel)⟩
def node3008 : PLift (At 3008 605448 4491800799941) := ⟨advance node2867.down (by decide +kernel)⟩
def node3142 : PLift (At 3142 656722 4492651067582) := ⟨advance node3008.down (by decide +kernel)⟩
def node3271 : PLift (At 3271 707972 4493408081648) := ⟨advance node3142.down (by decide +kernel)⟩
def node3395 : PLift (At 3395 758882 4494084941746) := ⟨advance node3271.down (by decide +kernel)⟩
def node3515 : PLift (At 3515 809811 4494697376614) := ⟨advance node3395.down (by decide +kernel)⟩
def node3631 : PLift (At 3631 860413 4495253348479) := ⟨advance node3515.down (by decide +kernel)⟩
def node3743 : PLift (At 3743 910688 4495759573758) := ⟨advance node3631.down (by decide +kernel)⟩
def node3852 : PLift (At 3852 960950 4496225757644) := ⟨advance node3743.down (by decide +kernel)⟩
def node3958 : PLift (At 3958 1010959 4496656056169) := ⟨advance node3852.down (by decide +kernel)⟩
def node4061 : PLift (At 4061 1060693 4497054014760) := ⟨advance node3958.down (by decide +kernel)⟩
def node4161 : PLift (At 4161 1110126 4497422715543) := ⟨advance node4061.down (by decide +kernel)⟩
def node4259 : PLift (At 4259 1159607 4497768271577) := ⟨advance node4161.down (by decide +kernel)⟩
def node4355 : PLift (At 4355 1209028 4498092650234) := ⟨advance node4259.down (by decide +kernel)⟩
def node4449 : PLift (At 4449 1258298 4498397563543) := ⟨advance node4355.down (by decide +kernel)⟩
def node4541 : PLift (At 4541 1307416 4498684528229) := ⟨advance node4449.down (by decide +kernel)⟩
def node4631 : PLift (At 4631 1356384 4498954914096) := ⟨advance node4541.down (by decide +kernel)⟩
def node4719 : PLift (At 4719 1405045 4499209934254) := ⟨advance node4631.down (by decide +kernel)⟩
def node4806 : PLift (At 4806 1453997 4499453457761) := ⟨advance node4719.down (by decide +kernel)⟩
def node4891 : PLift (At 4891 1502529 4499683531134) := ⟨advance node4806.down (by decide +kernel)⟩
def node4975 : PLift (At 4975 1551346 4499903650249) := ⟨advance node4891.down (by decide +kernel)⟩
def node5057 : PLift (At 5057 1599456 4500111914388) := ⟨advance node4975.down (by decide +kernel)⟩
def node5138 : PLift (At 5138 1647857 4500311520097) := ⟨advance node5057.down (by decide +kernel)⟩
def node5218 : PLift (At 5218 1696379 4500502947431) := ⟨advance node5138.down (by decide +kernel)⟩
def node5296 : PLift (At 5296 1744249 4500684363526) := ⟨advance node5218.down (by decide +kernel)⟩
def node5373 : PLift (At 5373 1792062 4500858602154) := ⟨advance node5296.down (by decide +kernel)⟩
def node5449 : PLift (At 5449 1839855 4501026051378) := ⟨advance node5373.down (by decide +kernel)⟩
def node5524 : PLift (At 5524 1887761 4501187049117) := ⟨advance node5449.down (by decide +kernel)⟩
def node5598 : PLift (At 5598 1935507 4501341924763) := ⟨advance node5524.down (by decide +kernel)⟩
def node5671 : PLift (At 5671 1983108 4501490996627) := ⟨advance node5598.down (by decide +kernel)⟩
def node5743 : PLift (At 5743 2030637 4501634538971) := ⟨advance node5671.down (by decide +kernel)⟩
def node5814 : PLift (At 5814 2078002 4501772815924) := ⟨advance node5743.down (by decide +kernel)⟩
def node5884 : PLift (At 5884 2125032 4501906083381) := ⟨advance node5814.down (by decide +kernel)⟩
def node5954 : PLift (At 5954 2172674 4502036417013) := ⟨advance node5884.down (by decide +kernel)⟩
def node6023 : PLift (At 6023 2220151 4502162103764) := ⟨advance node5954.down (by decide +kernel)⟩
def node6091 : PLift (At 6091 2267409 4502283352163) := ⟨advance node6023.down (by decide +kernel)⟩
def node6158 : PLift (At 6158 2314456 4502400357337) := ⟨advance node6091.down (by decide +kernel)⟩
def node6225 : PLift (At 6225 2362092 4502514994681) := ⟨advance node6158.down (by decide +kernel)⟩
def node6291 : PLift (At 6291 2409490 4502625671748) := ⟨advance node6225.down (by decide +kernel)⟩
def node6356 : PLift (At 6356 2456508 4502732557340) := ⟨advance node6291.down (by decide +kernel)⟩
def node6420 : PLift (At 6420 2503114 4502835811773) := ⟨advance node6356.down (by decide +kernel)⟩
def node6484 : PLift (At 6484 2550008 4502937153665) := ⟨advance node6420.down (by decide +kernel)⟩
def node6547 : PLift (At 6547 2596843 4503035094609) := ⟨advance node6484.down (by decide +kernel)⟩
def node6610 : PLift (At 6610 2643864 4503131283304) := ⟨advance node6547.down (by decide +kernel)⟩
def node6672 : PLift (At 6672 2690606 4503224279852) := ⟨advance node6610.down (by decide +kernel)⟩
def node6733 : PLift (At 6733 2737189 4503314203624) := ⟨advance node6672.down (by decide +kernel)⟩
def node6794 : PLift (At 6794 2783992 4503402604551) := ⟨advance node6733.down (by decide +kernel)⟩
def node6854 : PLift (At 6854 2830392 4503488114084) := ⟨advance node6794.down (by decide +kernel)⟩
def node6914 : PLift (At 6914 2877021 4503572228811) := ⟨advance node6854.down (by decide +kernel)⟩
def node6973 : PLift (At 6973 2923286 4503653617409) := ⟨advance node6914.down (by decide +kernel)⟩
def node7032 : PLift (At 7032 2969945 4503733723859) := ⟨advance node6973.down (by decide +kernel)⟩
def node7090 : PLift (At 7090 3016192 4503811247591) := ⟨advance node7032.down (by decide +kernel)⟩
def node7148 : PLift (At 7148 3062738 4503887587991) := ⟨advance node7090.down (by decide +kernel)⟩
def node7205 : PLift (At 7205 3108881 4503961486503) := ⟨advance node7148.down (by decide +kernel)⟩
def node7262 : PLift (At 7262 3155228 4504034293496) := ⟨advance node7205.down (by decide +kernel)⟩
def node7318 : PLift (At 7318 3201100 4504104784496) := ⟨advance node7262.down (by decide +kernel)⟩
def node7374 : PLift (At 7374 3247234 4504174270291) := ⟨advance node7318.down (by decide +kernel)⟩
def node7430 : PLift (At 7430 3293730 4504242772629) := ⟨advance node7374.down (by decide +kernel)⟩
def node7485 : PLift (At 7485 3339739 4504309113107) := ⟨advance node7430.down (by decide +kernel)⟩
def node7540 : PLift (At 7540 3386150 4504374541833) := ⟨advance node7485.down (by decide +kernel)⟩
def node7594 : PLift (At 7594 3431911 4504437912184) := ⟨advance node7540.down (by decide +kernel)⟩
def node7648 : PLift (At 7648 3477843 4504500441806) := ⟨advance node7594.down (by decide +kernel)⟩
def node7702 : PLift (At 7702 3524182 4504562146004) := ⟨advance node7648.down (by decide +kernel)⟩
def node7755 : PLift (At 7755 3569877 4504621922501) := ⟨advance node7702.down (by decide +kernel)⟩
def node7808 : PLift (At 7808 3616062 4504680934933) := ⟨advance node7755.down (by decide +kernel)⟩
def node7860 : PLift (At 7860 3661299 4504738106512) := ⟨advance node7808.down (by decide +kernel)⟩
def node7912 : PLift (At 7912 3706996 4504794571813) := ⟨advance node7860.down (by decide +kernel)⟩
def node7964 : PLift (At 7964 3752986 4504850343580) := ⟨advance node7912.down (by decide +kernel)⟩
def node8015 : PLift (At 8015 3798420 4504904380203) := ⟨advance node7964.down (by decide +kernel)⟩
def node8066 : PLift (At 8066 3843931 4504957774015) := ⟨advance node8015.down (by decide +kernel)⟩
def node8117 : PLift (At 8117 3889709 4505010537608) := ⟨advance node8066.down (by decide +kernel)⟩
def node8167 : PLift (At 8167 3935168 4505061663133) := ⟨advance node8117.down (by decide +kernel)⟩
def node8217 : PLift (At 8217 3980643 4505112202232) := ⟨advance node8167.down (by decide +kernel)⟩
def node8267 : PLift (At 8267 4026332 4505162164957) := ⟨advance node8217.down (by decide +kernel)⟩
def node8317 : PLift (At 8317 4072197 4505211562989) := ⟨advance node8267.down (by decide +kernel)⟩
def node8366 : PLift (At 8366 4117501 4505259433721) := ⟨advance node8317.down (by decide +kernel)⟩
def node8415 : PLift (At 8415 4162997 4505306779491) := ⟨advance node8366.down (by decide +kernel)⟩
def node8464 : PLift (At 8464 4208819 4505353609514) := ⟨advance node8415.down (by decide +kernel)⟩
def node8512 : PLift (At 8512 4253908 4505398991117) := ⟨advance node8464.down (by decide +kernel)⟩
def node8560 : PLift (At 8560 4299133 4505443892964) := ⟨advance node8512.down (by decide +kernel)⟩
def node8608 : PLift (At 8608 4344533 4505488323528) := ⟨advance node8560.down (by decide +kernel)⟩
def node8656 : PLift (At 8656 4390264 4505532291107) := ⟨advance node8608.down (by decide +kernel)⟩
def node8703 : PLift (At 8703 4435269 4505574899825) := ⟨advance node8656.down (by decide +kernel)⟩
def node8750 : PLift (At 8750 4480501 4505617076817) := ⟨advance node8703.down (by decide +kernel)⟩
def node8797 : PLift (At 8797 4525858 4505658830403) := ⟨advance node8750.down (by decide +kernel)⟩
def node8844 : PLift (At 8844 4571467 4505700166302) := ⟨advance node8797.down (by decide +kernel)⟩
def node8890 : PLift (At 8890 4616231 4505740224853) := ⟨advance node8844.down (by decide +kernel)⟩
def node8936 : PLift (At 8936 4661268 4505779895217) := ⟨advance node8890.down (by decide +kernel)⟩
def node8982 : PLift (At 8982 4706543 4505819183232) := ⟨advance node8936.down (by decide +kernel)⟩
def node9028 : PLift (At 9028 4752263 4505858093097) := ⟨advance node8982.down (by decide +kernel)⟩
def node9073 : PLift (At 9073 4796878 4505895797024) := ⟨advance node9028.down (by decide +kernel)⟩
def node9118 : PLift (At 9118 4841822 4505933150542) := ⟨advance node9073.down (by decide +kernel)⟩
def node9163 : PLift (At 9163 4886977 4505970158945) := ⟨advance node9118.down (by decide +kernel)⟩
def node9208 : PLift (At 9208 4932133 4506006826554) := ⟨advance node9163.down (by decide +kernel)⟩
def node9252 : PLift (At 9252 4976544 4506042355218) := ⟨advance node9208.down (by decide +kernel)⟩
def node9296 : PLift (At 9296 5021176 4506077567008) := ⟨advance node9252.down (by decide +kernel)⟩
def node9340 : PLift (At 9340 5066089 4506112466157) := ⟨advance node9296.down (by decide +kernel)⟩
def node9384 : PLift (At 9384 5111108 4506147057385) := ⟨advance node9340.down (by decide +kernel)⟩
def node9428 : PLift (At 9428 5156372 4506181344084) := ⟨advance node9384.down (by decide +kernel)⟩
def node9471 : PLift (At 9471 5200645 4506214561493) := ⟨advance node9428.down (by decide +kernel)⟩
def node9514 : PLift (At 9514 5245305 4506247496852) := ⟨advance node9471.down (by decide +kernel)⟩
def node9557 : PLift (At 9557 5290076 4506280152538) := ⟨advance node9514.down (by decide +kernel)⟩
def node9600 : PLift (At 9600 5334963 4506312532424) := ⟨advance node9557.down (by decide +kernel)⟩
def node9643 : PLift (At 9643 5380031 4506344640415) := ⟨advance node9600.down (by decide +kernel)⟩
def node9685 : PLift (At 9685 5424123 4506375742789) := ⟨advance node9643.down (by decide +kernel)⟩
def node9727 : PLift (At 9727 5468615 4506406592047) := ⟨advance node9685.down (by decide +kernel)⟩
def node9769 : PLift (At 9769 5513324 4506437190863) := ⟨advance node9727.down (by decide +kernel)⟩
def node9811 : PLift (At 9811 5558005 4506467542504) := ⟨advance node9769.down (by decide +kernel)⟩
def node9853 : PLift (At 9853 5602996 4506497650437) := ⟨advance node9811.down (by decide +kernel)⟩
def node9895 : PLift (At 9895 5648162 4506527517341) := ⟨advance node9853.down (by decide +kernel)⟩
def node9936 : PLift (At 9936 5692289 4506556443399) := ⟨advance node9895.down (by decide +kernel)⟩
def node9977 : PLift (At 9977 5736439 4506585146048) := ⟨advance node9936.down (by decide +kernel)⟩
def node10018 : PLift (At 10018 5781027 4506613627272) := ⟨advance node9977.down (by decide +kernel)⟩
def node10059 : PLift (At 10059 5825649 4506641889908) := ⟨advance node10018.down (by decide +kernel)⟩
def node10100 : PLift (At 10100 5870519 4506669936118) := ⟨advance node10059.down (by decide +kernel)⟩
def node10141 : PLift (At 10141 5915640 4506697768015) := ⟨advance node10100.down (by decide +kernel)⟩
def node10181 : PLift (At 10181 5959607 4506724717438) := ⟨advance node10141.down (by decide +kernel)⟩
def node10221 : PLift (At 10221 6003983 4506751467899) := ⟨advance node10181.down (by decide +kernel)⟩
def node10240 : PLift (At 10240 6025009 4506764105231) := ⟨advance node10221.down (by decide +kernel)⟩

/- For each of the 28 starts below 32, stop at the first integer above the total.
All preceding integer translates lie strictly between two consecutive prefixes. -/
theorem all_safe : ∀ m : ℕ, 4 ≤ m → Safe m 1 := by
  intro m hm
  by_cases big : 32 ≤ m
  · exact safe_large node10240.down node32.down m big
  interval_cases m
  · refine safe_cons (cross start node5.down node6.down (by decide) (by decide)) ?_
    refine safe_cons (cross start node9.down node10.down (by decide) (by decide)) ?_
    refine safe_cons (cross start node18.down node19.down (by decide) (by decide)) ?_
    refine safe_cons (cross start node74.down node75.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down start (by decide)
  · refine safe_cons (cross node5.down node7.down node8.down (by decide) (by decide)) ?_
    refine safe_cons (cross node5.down node14.down node15.down (by decide) (by decide)) ?_
    refine safe_cons (cross node5.down node39.down node40.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node5.down (by decide)
  · refine safe_cons (cross node6.down node9.down node10.down (by decide) (by decide)) ?_
    refine safe_cons (cross node6.down node20.down node21.down (by decide) (by decide)) ?_
    refine safe_cons (cross node6.down node101.down node102.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node6.down (by decide)
  · refine safe_cons (cross node7.down node12.down node13.down (by decide) (by decide)) ?_
    refine safe_cons (cross node7.down node30.down node31.down (by decide) (by decide)) ?_
    refine safe_cons (cross node7.down node1582.down node1583.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node7.down (by decide)
  · refine safe_cons (cross node8.down node14.down node15.down (by decide) (by decide)) ?_
    refine safe_cons (cross node8.down node44.down node45.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node8.down (by decide)
  · refine safe_cons (cross node9.down node17.down node18.down (by decide) (by decide)) ?_
    refine safe_cons (cross node9.down node68.down node69.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node9.down (by decide)
  · refine safe_cons (cross node10.down node21.down node22.down (by decide) (by decide)) ?_
    refine safe_cons (cross node10.down node112.down node113.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node10.down (by decide)
  · refine safe_cons (cross node11.down node24.down node25.down (by decide) (by decide)) ?_
    refine safe_cons (cross node11.down node225.down node226.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node11.down (by decide)
  · refine safe_cons (cross node12.down node29.down node30.down (by decide) (by decide)) ?_
    refine safe_cons (cross node12.down node750.down node751.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node12.down (by decide)
  · refine safe_cons (cross node13.down node33.down node34.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node13.down (by decide)
  · refine safe_cons (cross node14.down node39.down node40.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node14.down (by decide)
  · refine safe_cons (cross node15.down node45.down node46.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node15.down (by decide)
  · refine safe_cons (cross node16.down node52.down node53.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node16.down (by decide)
  · refine safe_cons (cross node17.down node60.down node61.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node17.down (by decide)
  · refine safe_cons (cross node18.down node70.down node71.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node18.down (by decide)
  · refine safe_cons (cross node19.down node81.down node82.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node19.down (by decide)
  · refine safe_cons (cross node20.down node94.down node95.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node20.down (by decide)
  · refine safe_cons (cross node21.down node111.down node112.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node21.down (by decide)
  · refine safe_cons (cross node22.down node130.down node131.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node22.down (by decide)
  · refine safe_cons (cross node23.down node155.down node156.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node23.down (by decide)
  · refine safe_cons (cross node24.down node187.down node188.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node24.down (by decide)
  · refine safe_cons (cross node25.down node230.down node231.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node25.down (by decide)
  · refine safe_cons (cross node26.down node288.down node289.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node26.down (by decide)
  · refine safe_cons (cross node27.down node372.down node373.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node27.down (by decide)
  · refine safe_cons (cross node28.down node504.down node505.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node28.down (by decide)
  · refine safe_cons (cross node29.down node735.down node736.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node29.down (by decide)
  · refine safe_cons (cross node30.down node1224.down node1225.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node30.down (by decide)
  · refine safe_cons (cross node31.down node2866.down node2867.down (by decide) (by decide)) ?_
    exact safe_tail node10240.down node31.down (by decide)

end PrimeWin

theorem OMA.solution : OMA.R_OeisA38107_conjecture_R1_H2_R1.H1 :=
  PrimeWin.finish PrimeWin.all_safe

end
end
